"""
    old_methods_with(oldtypename::Core.TypeName, external_tables) -> Union{Nothing, Set{Method}}

Find all methods whose signature references `oldtypename`.

When a type is redefined, methods that reference the old type in their signature
need to be re-evaluated. This function traverses the global method table and each of
the `external_tables`, and collects all methods that have `oldtypename` in any of
their signature parameters.

For example, if `OldType` is being redefined and there exists a method
`foo(x::OldType)`, that method will be included in the returned set. So will an
overlay method `Base.Experimental.@overlay table foo(x::OldType)`.

See also `old_types_with`.
"""
function old_methods_with(oldtypename::Core.TypeName, external_tables::Base.IdSet{Core.MethodTable})
    meths = Set{Method}()
    globaltable = @static isdefinedglobal(Core, :methodtable) ? Core.methodtable : Core.GlobalMethods
    for methodtable in Iterators.flatten(((globaltable,), external_tables))
        Base.visit(methodtable) do method
            # Walk the whole signature, `where` binders included: the old type may only
            # appear in a static parameter's bound (`f(::P) where {P<:OldType}`), which
            # `Base.unwrap_unionall` does not expose on every Julia version.
            is_with_oldtypename(method.sig, oldtypename) && push!(meths, method)
        end
    end
    return isempty(meths) ? nothing : meths
end

# Every type reachable as `subtypes(Any)` recursively is the
# canonical binding of some name in some loaded module. Enumerate them in a
# single pass over module bindings, rather than issuing one `subtypes` query per
# type: `subtypes(T)` rescans every loaded module's names on each call, so the
# recursive walk costs one full system-wide name scan per abstract parent
# (O(#abstract-types × #names)), whereas one binding sweep is O(#names).
all_named_types(world::UInt=Base.get_world_counter()) = named_types_and_tables(world).types

"""
    named_types_and_tables(world::UInt) -> (; types, external_tables)

Find the types of `all_named_types`, and the external method tables (`Base.Experimental.@MethodTable`)
bound to any name in any loaded module. One sweep finds both, because the sweep is slow.
"""
function named_types_and_tables(world::UInt)
    types = Base.IdSet{Type}()
    external_tables = Base.IdSet{Core.MethodTable}()
    seen = Base.IdSet{Module}()
    work = Base.loaded_modules_array()
    while !isempty(work)
        m = pop!(work)
        m in seen && continue
        push!(seen, m)
        # `unsorted_names` skips the per-module name sort that `names` does; since
        #  the result is an unordered set, order is irrelevant here.
        # The name list also depends on the world: an older one misses names that a revision created.
        for s in Base.invoke_in_world(world, Base.unsorted_names, m; all=true)::Vector{Symbol}
            # Read bindings at `world` (the revision's pre-deletion snapshot). With Revise's own
            # dispatch pinned to its frozen init world (issue #552), a plain access would miss or
            # stale-read types defined or redefined after Revise initialized.
            (!Base.invoke_in_world(world, Base.isdeprecated, m, s) && Base.invoke_in_world(world, isdefinedglobal, m, s)) || continue
            t = Base.invoke_in_world(world, getglobal, m, s)
            if t isa Type
                dt = Base.unwrap_unionall(t)
                # Keep only the canonical binding (a type's home module/name)
                # so re-exports and imports don't enter the set more than once.
                if dt isa DataType && dt.name.name === s && dt.name.module === m && t !== Any
                    push!(types, t)
                end
            elseif t isa Module && nameof(t) === s && parentmodule(t) === m && t !== m && t !== Base
                push!(work, t)
            elseif t isa Core.MethodTable
                push!(external_tables, t)
            end
        end
    end
    # `Core` binds the global method table, which `old_methods_with` visits on its own.
    @static isdefinedglobal(Core, :methodtable) && delete!(external_tables, Core.methodtable)
    return (; types, external_tables)
end

# TODO Use fixed sized FIFO cache?
const types_cache = IdDict{Type,Union{Nothing,Vector{Any}}}()
const types_cache_lock = ReentrantLock()

function fieldtypes_cached(@nospecialize(type))
    # This function is called from the cache thread during __init__ so we need the lock here
    @lock types_cache_lock begin
        # the equivalent `get!(types_cache, type) do ... end` form is not used because on 1.12 it triggers recompilation
        cache = get(types_cache, type, missing)
        cache !== missing && return cache
        types_cache[type] = ftypes = fieldtypes_array(type)
        return ftypes
    end
end

function fieldtypes_array(@nospecialize(type))
    nflds = Base.Compiler.fieldcount_noerror(type)
    if nflds !== nothing && nflds > 0
        ftypes = Vector{Any}(undef, nflds)
        for i in 1:nflds
            ftypes[i] = fieldtype(type, i)
        end
    else
        ftypes = nothing
    end
    return ftypes
end

#     old_types_with(oldtypename::Core.TypeName, alltypes::Base.IdSet{Type}) -> Union{Nothing, Base.IdSet{Type}}
#
# Find all types whose field types reference `oldtypename`.
#
# When a type is redefined, other types that use it as a field type also need to
# be re-evaluated. This function traverses all known types and collects those that
# have `oldtypename` in any of their field types.
#
# For example, if `Inner` is being redefined and there exists
# `struct Outer; x::Inner; end`, then `Outer` will be included in the returned set.
#
# See also [`old_methods_with`](@ref).
function old_types_with(oldtypename::Core.TypeName, alltypes::Base.IdSet{Type})
    related_types = nothing
    for type in alltypes
        types = fieldtypes_cached(type)
        if types !== nothing
            for ft in types
                if is_with_oldtypename(ft, oldtypename)
                    if related_types === nothing
                        related_types = Base.IdSet{Type}()
                    end
                    push!(related_types, type)
                    break
                end
            end
        end
    end
    return related_types
end

function is_typeeq(@nospecialize(typlike))
    @static if isdefined(Core, :TypeEq)
        return typlike isa Core.TypeEq
    else
        return false
    end
end

function typeeq_parameter(@nospecialize(typlike))
    @static if isdefined(Base, :type_parameter)
        return Base.type_parameter(typlike)
    else
        return getfield(typlike, :T)
    end
end

function is_with_oldtypename(@nospecialize(typlike), oldtypename::Core.TypeName)
    if typlike isa DataType
        typlike.name == oldtypename && return true
        for i = 1:length(typlike.parameters)
            if is_with_oldtypename(typlike.parameters[i], oldtypename)
                return true
            end
        end
    elseif is_typeeq(typlike)
        return is_with_oldtypename(typeeq_parameter(typlike), oldtypename)
    elseif typlike isa UnionAll
        return is_with_oldtypename(typlike.body, oldtypename)
    elseif typlike isa Union
        return is_with_oldtypename(typlike.a, oldtypename) || is_with_oldtypename(typlike.b, oldtypename)
    elseif typlike isa TypeVar
        return is_with_oldtypename(typlike.lb, oldtypename) || is_with_oldtypename(typlike.ub, oldtypename)
    elseif typlike isa Core.TypeofVararg
        return is_with_oldtypename(Base.unwrapva(typlike), oldtypename)
    end
    return false
end

"""
Check the supertype, parameter bounds, and fields for a superseded type name.
"""
function type_depends_on_names(datatype::DataType, type_names::AbstractVector{Core.TypeName})
    parent_type = supertype(datatype)
    field_types = fieldtypes_cached(datatype)
    for type_name in type_names
        is_with_oldtypename(parent_type, type_name) && return true
        any(parameter -> is_with_oldtypename(parameter, type_name), datatype.parameters) && return true
        field_types !== nothing && any(field_type -> is_with_oldtypename(field_type, type_name), field_types) && return true
    end
    return false
end

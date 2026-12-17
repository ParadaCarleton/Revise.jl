"""
    old_methods_with(oldtypename::Core.TypeName, external_tables, world::UInt) -> Union{Nothing, Set{Method}}

Find methods with `oldtypename` in a signature or parameter bound.
Search the global method table and the supplied external tables.
Include external methods active at `world`.
Return `nothing` if the search finds zero matching methods.
"""
function old_methods_with(oldtypename::Core.TypeName, external_tables::AbstractSet{Core.MethodTable}, world::UInt)
    matching_methods = Set{Method}()
    global_table = @static isdefinedglobal(Core, :methodtable) ? Core.methodtable : Core.GlobalMethods
    for method_table in Iterators.flatten(((global_table,), external_tables))
        Base.visit(method_table) do method
            # Walk the whole signature, `where` binders included: the old type may only
            # appear in a static parameter's bound (`f(::P) where {P<:OldType}`), which
            # `Base.unwrap_unionall` does not expose on every Julia version.
            is_with_oldtypename(method.sig, oldtypename) || return
            if method_table !== global_table
                key = MethodInfoKey(method_table, method.sig)
                resolve_signature_method(key, world) === method || return
            end
            push!(matching_methods, method)
        end
    end
    return isempty(matching_methods) ? nothing : matching_methods
end

"""
Check whether a symbol has a compiler-generated counter.
Named generic functions also have a `#` prefix on their type names.
"""
function is_compiler_named(name::Symbol)
    spelling = String(name)
    return startswith(spelling, '#') && last(gensym_base(spelling))
end

"""
Return the name of the compiler-generated function type, or `nothing`.
"""
function closure_typename(method::Method)
    ftype = Base.unwrap_unionall((Base.unwrap_unionall(method.sig)::DataType).parameters[1])
    ftype isa DataType && ftype <: Function && is_compiler_named(ftype.name.name) || return nothing
    return ftype.name
end

"""
Return the type binding and any singleton function binding for a generated function.
"""
function closure_bindings(typename::Core.TypeName, world::UInt)
    mod, name = typename.module, typename.singletonname
    type_binding = GlobalRef(mod, typename.name)
    if name !== typename.name && Base.invoke_in_world(world, isdefinedglobal, mod, name) &&
            typeof(Base.invoke_in_world(world, getglobal, mod, name)) === typename.wrapper
        return (type_binding, GlobalRef(mod, name))
    end
    return (type_binding,)
end

"""
Return whether the lowered code of `method` refers to one of `bindings`.
"""
function refers_to(method::Method, bindings::AbstractSet{GlobalRef})
    any(binding -> binding.mod === method.module, bindings) && isdefined(method, :source) || return false
    return any_global_ref(reference -> reference in bindings, Base.uncompressed_ast(method))
end
"""
Apply `predicate` to global references in lowered code until it returns `true`.
"""
function any_global_ref(predicate::F, @nospecialize(code::Any)) where {F}
    code isa GlobalRef && return predicate(code)
    code isa Expr && return any(argument -> any_global_ref(predicate, argument), code.args)
    code isa CodeInfo && return any(statement -> any_global_ref(predicate, statement), code.code)
    code isa Core.ReturnNode && return isdefined(code, :val) && any_global_ref(predicate, code.val)
    code isa Core.GotoIfNot && return any_global_ref(predicate, code.cond)
    return false
end

"""
Return bindings of closures with stale signatures and the closures that build them.
Include closures created during the revision before a dependent type was rebuilt.

A closure's method has no signature that Revise recorded, so Revise cannot evaluate its
expression by signature. The caller evaluates the methods that build these closures.
"""
function closures_to_rebuild(reeval_list::AbstractSet{<:Union{Method,Type}},
        replaced_names::AbstractVector{Core.TypeName}, world::UInt, evaluated_world::UInt)
    rebuilt = Set{GlobalRef}()
    for reeval in reeval_list
        reeval isa Method || continue
        typename = closure_typename(reeval)
        typename === nothing || union!(rebuilt, closure_bindings(typename, evaluated_world))
    end
    if !isempty(replaced_names) && world < evaluated_world
        global_table = @static isdefinedglobal(Core, :methodtable) ? Core.methodtable : Core.GlobalMethods
        Base.visit(global_table) do method
            method.primary_world > world || return
            any(name -> is_with_oldtypename(method.sig, name), replaced_names) || return
            typename = closure_typename(method)
            typename === nothing && return
            resolve_signature_method(MethodInfoKey(nothing, method.sig), evaluated_world) === method || return
            union!(rebuilt, closure_bindings(typename, evaluated_world))
        end
    end
    isempty(rebuilt) && return rebuilt
    # Index each closure body once. Follow references from a stale closure back to its builders.
    builders = Dict{GlobalRef,Vector{Core.TypeName}}()
    for mod in Set(binding.mod for binding in rebuilt),
            name in Base.invoke_in_world(evaluated_world, Base.unsorted_names, mod; all=true)
        is_compiler_named(name) && Base.invoke_in_world(evaluated_world, isdefinedglobal, mod, name) || continue
        ftype = Base.invoke_in_world(evaluated_world, getglobal, mod, name)
        ftype isa Type && ftype <: Function || continue
        datatype = Base.unwrap_unionall(ftype)
        datatype isa DataType && datatype.name.module === mod && datatype.name.name === name || continue
        GlobalRef(mod, name) in rebuilt && continue
        for match in something(Base._methods_by_ftype(Tuple{ftype,Vararg{Any}}, -1, evaluated_world), ())
            method = (match::Core.MethodMatch).method
            isdefined(method, :source) || continue
            any_global_ref(Base.uncompressed_ast(method)) do reference
                if reference.mod === mod && is_compiler_named(reference.name)
                    push!(get!(() -> Core.TypeName[], builders, reference), datatype.name)
                end
                return false
            end
        end
    end
    pending = collect(rebuilt)
    while !isempty(pending)
        for typename in get(builders, pop!(pending), ())
            for binding in closure_bindings(typename, evaluated_world)
                binding in rebuilt && continue
                push!(rebuilt, binding)
                push!(pending, binding)
            end
        end
    end
    return rebuilt
end

"""
Find canonical type bindings in loaded modules at `world`.
Scan module names once for all types.
"""
all_named_types(world::UInt=Base.get_world_counter()) = named_types_and_tables(world).types

"""
    named_types_and_tables(world::UInt) -> (; types, external_tables)

Find canonical type bindings and directly bound external method tables in loaded modules.
Read both sets of bindings at `world` in one scan.
"""
function named_types_and_tables(world::UInt)
    types = Base.IdSet{Type}()
    external_tables = Base.IdSet{Core.MethodTable}()
    visited_modules = Base.IdSet{Module}()
    pending_modules = Base.loaded_modules_array()
    while !isempty(pending_modules)
        loaded_module = pop!(pending_modules)
        loaded_module in visited_modules && continue
        push!(visited_modules, loaded_module)
        # `unsorted_names` skips the per-module name sort that `names` does; since
        #  the result is an unordered set, order is irrelevant here.
        # The name list also depends on the world: an older one misses names that a revision created.
        for binding_name in Base.invoke_in_world(world, Base.unsorted_names, loaded_module; all=true)::Vector{Symbol}
            # Read bindings at `world` (the revision's pre-deletion snapshot). With Revise's own
            # dispatch pinned to its frozen init world (issue #552), a plain access would miss or
            # stale-read types defined or redefined after Revise initialized.
            Base.invoke_in_world(world, Base.isdeprecated, loaded_module, binding_name) && continue
            Base.invoke_in_world(world, isdefinedglobal, loaded_module, binding_name) || continue
            binding_contents = Base.invoke_in_world(world, getglobal, loaded_module, binding_name)
            if binding_contents isa Type
                datatype = Base.unwrap_unionall(binding_contents)
                # Keep only the canonical binding (a type's home module/name)
                # so re-exports and imports don't enter the set more than once.
                if datatype isa DataType && datatype.name.name === binding_name &&
                        datatype.name.module === loaded_module && binding_contents !== Any
                    push!(types, binding_contents)
                end
            elseif binding_contents isa Module && nameof(binding_contents) === binding_name &&
                    parentmodule(binding_contents) === loaded_module && binding_contents !== loaded_module && binding_contents !== Base
                push!(pending_modules, binding_contents)
            elseif binding_contents isa Core.MethodTable
                push!(external_tables, binding_contents)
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

"""
Find types in `alltypes` with `oldtypename` in a field type.
Return `nothing` if the search finds zero matching types.
"""
function old_types_with(oldtypename::Core.TypeName, alltypes::AbstractSet{<:Type})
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

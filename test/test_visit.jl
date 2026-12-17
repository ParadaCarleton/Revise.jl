module test_visit

using Revise, Test

let binding = GlobalRef(@__MODULE__, :closure_binding_test)
    matches(reference::GlobalRef) = reference === binding
    @test Revise.any_global_ref(matches, Expr(:call, identity, binding))
    @test Revise.any_global_ref(matches, Core.ReturnNode(binding))
    @test !Revise.any_global_ref(matches, Core.ReturnNode())
end

ordinary_builder() = part -> part
let ordinary_method = only(methods(ordinary_builder)), closure_method = only(methods(ordinary_builder())),
        world = Base.get_world_counter()
    @test isnothing(Revise.closure_typename(ordinary_method))
    @test Revise.closure_typename(closure_method) isa Core.TypeName
    @test isempty(Revise.closures_to_rebuild(Base.IdSet{Method}([ordinary_method]), Core.TypeName[], world, world))
end

keyword_builder(; offset=1) = part -> part + offset
let wrapper = only(methods(keyword_builder)), closure_method = only(methods(keyword_builder())),
        world = Base.get_world_counter()
    rebuilt = Revise.closures_to_rebuild(Base.IdSet{Method}([closure_method]), Core.TypeName[], world, world)
    @test Revise.refers_to(wrapper, rebuilt)
end

function record_invalidations_for_type_deletion(@nospecialize(oldtype::Type))
    reeval_list = IdSet{Union{Method,Type}}()
    handled_types = IdSet{Type}()
    world = Base.get_world_counter()
    (; types, external_tables) = Revise.named_types_and_tables(world)
    Revise.record_invalidations_for_type_deletion!(oldtype, reeval_list, handled_types, types, Set(external_tables); world)
    return reeval_list
end

struct TestVisitInner1; x::Int; end
struct TestVisit1; x::TestVisitInner1; end
func_test_visit1(::TestVisit1) = nothing
let oldtype = TestVisitInner1
    reeval_list = record_invalidations_for_type_deletion(oldtype)
    @test TestVisit1 in reeval_list
    for m in methods(TestVisit1)
        @test m in reeval_list
    end
    m = only(methods(func_test_visit1, (TestVisit1,)))
    @test m in reeval_list
end

abstract type TestVisitAbs2 end
struct TestVisitInner2 <: TestVisitAbs2; x::Int; end
struct TestVisit2; x::TestVisitInner2; end
func_test_visit_abs2(::TestVisitAbs2) = nothing
func_test_visit2(::TestVisit2) = nothing
let oldtype = TestVisitInner2
    reeval_list = record_invalidations_for_type_deletion(oldtype)
    @test TestVisit2 in reeval_list
    @test TestVisitAbs2 ∉ reeval_list
    for m in methods(TestVisit2)
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit_abs2, (TestVisitAbs2,)))
        @test m ∉ reeval_list
    end
    let m = only(methods(func_test_visit2, (TestVisit2,)))
        @test m in reeval_list
    end
end
let oldtype = TestVisitAbs2
    reeval_list = record_invalidations_for_type_deletion(oldtype)
    @test TestVisit2 in reeval_list
    for m in methods(TestVisit2)
        @test m in reeval_list
    end
    @test TestVisitInner2 in reeval_list
    for m in methods(TestVisitInner2)
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit_abs2, (TestVisitAbs2,)))
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit2, (TestVisit2,)))
        @test m in reeval_list
    end
end

abstract type TestVisitAbs3 end
struct TestVisitInner3{T} <: TestVisitAbs3; x::T; end
struct TestVisit3{T<:TestVisitInner3}; x::T; end
func_test_visit_abs3(::TestVisitAbs3) = nothing
func_test_visit3(::TestVisit3) = nothing
let oldtype = TestVisitAbs3
    reeval_list = record_invalidations_for_type_deletion(oldtype)
    @test TestVisit3 in reeval_list
    for m in methods(TestVisit3)
        @test m in reeval_list
    end
    @test TestVisitInner3 in reeval_list
    for m in methods(TestVisitInner3)
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit_abs3, (TestVisitAbs3,)))
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit3, (TestVisit3,)))
        @test m in reeval_list
    end
end

abstract type TestVisitAbs4 end
struct TestVisitInner4{T} <: TestVisitAbs4; x::T; end
struct TestVisit4; xs::Vector{<:TestVisitInner4}; end
func_test_visit_abs4(::TestVisitAbs4) = nothing
func_test_visit4(::TestVisit4) = nothing
let oldtype = TestVisitAbs4
    reeval_list = record_invalidations_for_type_deletion(oldtype)
    @test TestVisit4 in reeval_list
    for m in methods(TestVisit4)
        @test m in reeval_list
    end
    @test TestVisitInner4 in reeval_list
    for m in methods(TestVisitInner4)
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit_abs4, (TestVisitAbs4,)))
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit4, (TestVisit4,)))
        @test m in reeval_list
    end
end

struct TestVisitInner5; x::Int; end
struct TestVisitOther5; end
struct TestVisit5; x::Union{TestVisitInner5, TestVisitOther5}; end
func_test_visit_union5(::Union{TestVisitInner5, TestVisitOther5}) = nothing
func_test_visit5(::TestVisit5) = nothing
let oldtype = TestVisitInner5
    reeval_list = record_invalidations_for_type_deletion(oldtype)
    @test TestVisit5 in reeval_list
    for m in methods(TestVisit5)
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit_union5, (TestVisitInner5,)))
        @test m in reeval_list
    end
    let m = only(methods(func_test_visit5, (TestVisit5,)))
        @test m in reeval_list
    end
end

abstract type OverlayHistoryTarget end
function overlay_history end
Base.Experimental.@MethodTable(overlay_history_table)
Base.Experimental.@overlay overlay_history_table overlay_history(::OverlayHistoryTarget) = :initial

let
    definition_world = Base.get_world_counter()
    signature = Tuple{typeof(overlay_history),OverlayHistoryTarget}
    overlay_method = only(Base._methods_by_ftype(signature, overlay_history_table, -1, definition_world)).method
    external_tables = Set((overlay_history_table,))
    Base.delete_method(overlay_method)

    previous_methods = Revise.old_methods_with(OverlayHistoryTarget.name, external_tables, definition_world)
    @test previous_methods !== nothing && overlay_method in previous_methods
    current_methods = Revise.old_methods_with(OverlayHistoryTarget.name, external_tables, Base.get_world_counter())
    @test current_methods === nothing || overlay_method ∉ current_methods
end

end # test_visit

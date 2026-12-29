import Proofs.M4.NativePosition
import Proofs.M4.NativeVectors

/-! The two-stage check reads the same vector that was handed to the
allocator. Publication edits the fresh body to point at that exact list. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering RustM2

variable {base g : graph.Graph} {n : Nat}

theorem native_slot {v : Vec graph.Pattern} {args : List Argument}
    (ready : Ready base g (1+(1+n))) (contract : graph.Contract)
    (raw : List.Forall₂ (Formal g) args v.val) :
    ∃ (i : graph.Instance) (a : graph.Graph) (id : graph.Patterns) (b : graph.Graph)
        (old : graph.Algorithm) (change : graph.Algorithm → graph.Graph),
      graph.Graph.slot g (.Native contract) = .ok (i,a) ∧
      graph.Graph.signature a v = .ok (id,b) ∧ graph.Graph.edit b i = .ok (old,change) ∧
      i.val = g.bodies.val.length ∧ id.val = g.patterns.val.length ∧
      ∃ ps, b.patterns.val[id.val]? = some ps ∧
        List.Forall₂ (Formal a) args v.val ∧ Positioned id 0 v.val ps.val ∧
        Native (change {old with parameters := id}) i contract args [] ∧
        Ready base (change {old with parameters := id}) n := by
  obtain ⟨items,add,eq⟩ := slot g (.Native contract)
    (by have := ready.room.space.bodies;omega)
  let a := reserved g items
  have same : List.Forall₂ (Formal a) args v.val := by
    have unchanged : Formal a = Formal g := rfl
    rwa [unchanged]
  obtain ⟨id,b,ps,save,pos,_,read,frame,incoming,placed⟩ := registered same
    (by change g.patterns.val.length < _;have := ready.room.space.patterns;omega)
  let i := alloc.vec.Vec.len g.bodies
  let old := unused g.next_identity (.Native contract)
  have atSlot : b.bodies.val[i.val]? = some old := by
    rw [frame]
    exact at_end eq
  have run := edit atSlot
  let body := {old with parameters := id}
  obtain ⟨j,h,act,after,_⟩ := ready.sign contract v
  dsimp only [a] at save
  dsimp only [i] at run
  simp only [add,bind_tc_ok,save,run] at act
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective act)
  refine ⟨i,a,id,b,old,put b i,add,save,run,rfl,pos,ps,read,same,placed,?_,after⟩
  refine ⟨body,ps,put_self atSlot body,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,read,
    v.val,?_,placed⟩
  have unchanged : Formal (put b i body) = Formal b := rfl
  rwa [unchanged]

end RustM4.SourceImage.Allocation

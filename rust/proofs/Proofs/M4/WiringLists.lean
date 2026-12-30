import Proofs.M4.WiringEdit
import Proofs.M4.FormalSlots
import Proofs.M4.ParserEntries

/-! List and sequence fields point into the document's interval.
An unpack field points into a preceding list in the same assignment.
Setting a binder's record does not change any of these addresses. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

def EdgeAt (n : Nat) (p : graph.Pattern) : Prop :=
  match p.kind with
  | .Sequence k | .List k | .Unpack k => k.val < n
  | _ => True

def Vector (n : Nat) (xs : Vec graph.Pattern) : Prop := ∀ p ∈ xs.val, EdgeAt n p

def Nested (g : graph.Graph) : Prop :=
  ∀ xs ∈ g.patterns.val, Vector g.patterns.val.length xs

theorem Vector.later {n m xs} (ok : Vector n xs) (le : n ≤ m) : Vector m xs := by
  intro p mem
  have before := ok p mem
  cases eq : p.kind <;> simp only [EdgeAt,eq] at before ⊢ <;>
    exact before.trans_le le

theorem Vector.empty (n : Nat) : Vector n (alloc.vec.Vec.new _) := by
  simp [Vector,alloc.vec.Vec.new]

theorem Vector.add {n xs p ys} (ok : Vector n xs)
    (push : alloc.vec.Vec.push xs p = .ok ys) (more : EdgeAt n p) : Vector n ys := by
  intro x mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with seen|rfl
  · exact ok x seen
  exact more

private theorem fixed {v : Vec graph.Pattern} (id i : Usize) {q : graph.Pattern} {n}
    (read : v.val[i.val]? = some q) (ok : EdgeAt n q) :
    ∃ a, graph.Graph.signature_loop v id i =
      graph.Graph.signature_loop (RustM3.write v i a) id (RustM3.Layout.inc i) ∧ EdgeAt n a := by
  rw [graph.Graph.signature_loop]
  have changeAt : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _
  simp [lift,alloc.vec.Vec.deref_mut,changeAt,read]
  cases kind : q.kind
  case Bind b =>
    cases slot : b.record <;> simp only [slot,bind_ok,ite_true,Bool.false_eq_true,ite_false] <;>
      exact ⟨{q with kind := _},rfl,trivial⟩
  all_goals
    simp [RustM3.write,RustM3.Layout.inc]
    simp only [EdgeAt,kind] at ok
    exact ⟨_,rfl,ok⟩

private theorem positioned (id i : Usize) (v : Vec graph.Pattern) (before rest : List graph.Pattern)
    (shape : v.val = before ++ rest) (pos : i.val = before.length)
    {w n} (run : graph.Graph.signature_loop v id i = .ok w) (ok : Vector n v) :
    Vector n w := by
  induction rest generalizing i v before with
  | nil =>
    have last : v.val[i.val]? = none := by simp [shape,pos]
    have changeAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice i =
        .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _
    rw [graph.Graph.signature_loop] at run
    simp [lift,alloc.vec.Vec.deref_mut,changeAt,last,RustM3.Slots.untouched] at run
    subst w
    exact ok
  | cons q qs ih =>
    have read : v.val[i.val]? = some q := by simp [shape,pos]
    have more := (List.getElem?_eq_some_iff.mp read).choose.trans_le v.property
    obtain ⟨a,get,good⟩ := fixed id i read (ok q (List.mem_of_getElem? read))
    have next := RustM3.Layout.inc_val i more
    have changed : (RustM3.write v i a).val = (before ++ [a]) ++ qs := by
      rw [RustM3.write_val,shape,pos,List.set_append_right _ _ le_rfl]
      simp
    rw [get] at run
    exact ih _ _ _ changed (by simp [next,pos]) run
      (ParserRoom.slot_update (v := v) (i := i) (x := a) (P := EdgeAt n) ok good)

structure Full (g h : graph.Graph) : Prop extends Step g h where
  nested : Nested g → Nested h

theorem Full.trans (one : Full g h) (two : Full h v) : Full g v :=
  ⟨one.toStep.trans two.toStep,two.nested ∘ one.nested⟩

theorem Full.stable (step : Step g h) (same : h.patterns = g.patterns) : Full g h :=
  ⟨step,by unfold Nested;rw [same];exact id⟩

theorem Full.refl (g) : Full g g := .stable (.refl _) rfl

theorem Full.names (g : graph.Graph) (w : graph.Names) : Full g {g with names := w} :=
  .stable (.names _ _) rfl

theorem Full.signature {ps k} (call : graph.Graph.signature g ps = .ok (k,h))
    (ok : Vector g.patterns.val.length ps) : Full g h ∧ k.val < h.patterns.val.length := by
  obtain ⟨step,inside⟩ := Wiring.signature call
  refine ⟨⟨step,?_⟩,inside⟩
  rw [graph.Graph.signature] at call
  obtain ⟨w,assign,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  intro old xs mem
  apply Vector.later _ step.lists
  change xs ∈ v.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with seen|rfl
  · exact old xs seen
  exact positioned _ _ ps [] ps.val rfl rfl assign ok

end RustM4.Configured.Absent.Wiring

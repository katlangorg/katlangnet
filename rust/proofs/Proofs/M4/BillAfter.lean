import Proofs.M4.BillWrite
import Proofs.M4.BillFresh
import Proofs.M4.BillDistinct

/-! Native names can share a body. Registration adds only bodies
with sentinel outputs, which cannot contribute a spliced row. Keep
the member bound for every position with a real output address. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel Ownership

variable {g h v : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

structure Post (g h : graph.Graph) : Prop where
  prior : ∀ {k}, Live h k → Live g k
  keeps : Safe g → Safe h

theorem Post.trans (one : Post g h) (two : Post h v) : Post g v :=
  ⟨fun {_} live => one.prior (two.prior live),two.keeps ∘ one.keeps⟩

theorem Post.fromStep {m} (step : Step g h m free free)
    (prior : ∀ k, Live h k → Live g k ∧ m k ≤ 0) : Post g h := by
  refine ⟨fun {k} live => (prior k live).1,fun ok => ⟨step.blank ok.blank,?_,?_,?_⟩⟩
  · intro j pos
    simpa [free] using (ok.physical j pos).trans (step.bundles j pos)
  · intro j live
    obtain ⟨old,paid⟩ := prior j live
    have := (ok.references j old).trans (step.targets j)
    omega
  intro j
  simpa [free] using (ok.arms j).trans (step.branches j)

theorem Post.same (bs : h.bodies = g.bodies) (ps : h.members = g.members)
    (rs : h.rows = g.rows) : Post g h :=
  .fromStep (.same bs ps rs) fun k live => ⟨by simpa only [Live,bs] using live,Int.le_refl _⟩

theorem Post.refl (g) : Post g g := .same rfl rfl rfl

theorem Post.names (g : graph.Graph) (w : graph.Names) : Post g {g with names := w} :=
  .same rfl rfl rfl

theorem Post.signature {xs id} (call : graph.Graph.signature g xs = .ok (id,h)) :
    Post g h := by
  obtain ⟨_,eq,_⟩ := Host.Shape.signed call
  rw [eq]
  exact .same rfl rfl rfl

theorem previous {j} (read : g.bodies.val[j]? = some a) (b : graph.Algorithm)
    (set : h.bodies.val = g.bodies.val.set j b) (out : b.output = a.output) {k} :
    Live h k → Live g k := by
  rintro ⟨c,hit,pos⟩
  by_cases same : j = k
  · subst k
    have low := (List.getElem?_eq_some_iff.mp read).choose
    have eq : b = c := by simpa [set,low] using hit
    exact ⟨a,read,by rw [←out,eq]; exact pos⟩
  exact ⟨c,by simpa [set,same] using hit,pos⟩

theorem Post.keep (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (br : b.arms = a.arms) (op : b.opens = a.opens) (out : b.output = a.output) :
    Post g (back b) := by
  refine .fromStep (Step.keep call b br op out) ?_
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact fun _ live => ⟨previous read b (RustM3.write_val _ _ _) out live,Int.le_refl _⟩

theorem Post.slot {kind} (call : graph.Graph.slot g kind = .ok (i,h)) :
    Post g h ∧ ¬Live h i.val := by
  have move := (Step.slot call).dropSlot
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨xs,push,call⟩ := returned call
  cases Result.ok_injective call
  have back : ∀ (j : Nat), (∃ x, xs.val[j]? = some x ∧ x.output.val ≠ 0) → Live g j := by
    rintro j ⟨x,hit,used⟩
    rw [Host.pushedAny push] at hit
    by_cases small : j < g.bodies.val.length
    · exact ⟨x,by rwa [List.getElem?_append_left small] at hit,used⟩
    rw [List.getElem?_append_right (Nat.le_of_not_gt small)] at hit
    cases index : j - g.bodies.val.length with
    | zero =>
      rw [index,List.getElem?_cons_zero] at hit
      cases Option.some.inj hit
      exact (used rfl).elim
    | succ k => simp [index] at hit
  refine ⟨.fromStep move fun k live => ⟨back k live,Int.le_refl _⟩,?_⟩
  intro live
  obtain ⟨x,hit,_⟩ := back g.bodies.val.length live
  simp at hit

theorem Post.declared {p m} (call : graph.Graph.declare g p = .ok (m,h))
    (quiet : ¬ Live g p.body.val) : Post g h := by
  refine .fromStep (Step.declared call) ?_
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨ps,_,call⟩ := returned call
  cases Result.ok_injective call
  have keep := Post.keep edit {x with properties := ps} rfl rfl rfl
  intro j live
  have old : Live g j := keep.prior live
  have ne : p.body.val ≠ j := by rintro rfl; exact quiet old
  exact ⟨old,by simp [use,cost,ne]⟩

end RustM4.Configured.Absent.Bill

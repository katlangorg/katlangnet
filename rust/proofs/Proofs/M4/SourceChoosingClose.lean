import Proofs.M4.SourceChoosingBodies

/-! The two passes over many bodies. One surveys the equations of a unit.
The other covers the bodies that select nothing. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {c : signature.Selection} {W : graph.Instance → Nat}

theorem refused_runs (c : signature.Selection) (i : Usize) :
    signature.Selection.refused c i ⦃ _b => True ⦄ := by
  unfold signature.Selection.refused signature.Selection.range
  simp only [deref_val,fetch,bind_ok]
  refine via (fun _ => True) (by repeat' first | split | exact returns rfl trivial) ?_
  rintro ⟨a,b⟩ _
  simp only [uncurry_apply_pair]
  split
  · exact returns rfl trivial
  unfold signature.Selection.impl.interrupted signature.Selection.turn
  simp only [deref_val,fetch,bind_ok]
  split
  · refine via (fun _ => True) (by repeat' first | split | exact returns rfl trivial) ?_
    intro o _
    exact returns rfl trivial
  · exact returns rfl trivial

attribute [scoped step] refused_runs

/-- What a pass over some bodies leaves. -/
structure Passed (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (c : signature.Selection)
    (m : budget.Meter) (n : Nat) (d : signature.Selection) (u : budget.Meter) : Prop where
  good : Good g d
  filed : Filed g t R d.system
  near : Near c d
  later : Later m u
  room : Room d n

theorem close_loop_runs (w : World g s f t R) (q : Lists g) (p : Planted g s t R W) :
    ∀ (xs : List graph.Instance) (j : Usize) (c : signature.Selection) (m : budget.Meter) (n : Nat),
      c.system.order.val.drop j.val = xs → (∀ i ∈ xs, i.val < g.bodies.val.length) → Good g c →
      Filed g t R c.system → Room c n → n + 4 * (xs.map W).sum ≤ Usize.max →
      signature.equations.Selection.close_loop c g s f t m j
        ⦃ b v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y u =>
          Passed g t R c m (n + 4 * (xs.map W).sum)
            ⟨b,⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈⟩,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y⟩ u ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro j c m n rest stored good filed room fit
    rw [signature.equations.Selection.close_loop.eq_def]
    have out : c.system.order.val[j.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      have := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at this
      omega
    simp only [deref_val,fetch,out,bind_ok]
    exact returns rfl ⟨good,filed,.refl c,.refl m,by simpa using room⟩
  | cons i xs ih =>
    intro j c m n rest stored good filed room fit
    rw [signature.equations.Selection.close_loop.eq_def]
    have at_j : c.system.order.val[j.val]? = some i := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less : j.val < c.system.order.val.length := (List.getElem?_eq_some_iff.mp at_j).1
    have next := follows j less c.system.order.property
    simp only [List.map_cons,List.sum_cons] at fit ⊢
    have low := stored i (by simp)
    simp only [deref_val,fetch,at_j,bind_ok,lift]
    step with closed_low low as ⟨b⟩
    refine via (fun p => Passed g t R c m (n + 4 * W i) p.1 p.2) ?_ ?_
    · have stay : Passed g t R c m (n + 4 * W i) c m :=
        ⟨good,filed,.refl c,.refl m,by have := room.gates; omega,by have := room.reads; omega⟩
      split
      · step with level_low w low as ⟨v,_⟩
        step with refused_runs as ⟨no⟩
        split
        · exact returns rfl stay
        · cases clean : m.failure with
          | none =>
            simp only [Option.isNone_none,ite_true]
            step with references_runs w q p low good filed room (by omega) m as ⟨out,good',filed',near,later,room'⟩
            exact ⟨good',filed',near,later,room'⟩
          | some r =>
            simp only [Option.isNone_some,Bool.false_eq_true,ite_false]
            exact returns rfl stay
      · exact returns rfl stay
    rintro ⟨d,u⟩ ⟨good',filed',near,later,room'⟩
    simp only at good' filed' near later room' ⊢
    have order : d.system.order = c.system.order := by rw [near.1]
    refine WP.spec_mono (ih (core.num.Usize.saturating_add j 1#usize) d u (n + 4 * W i)
      (by rw [order,next,←List.tail_drop,rest]; rfl) (fun i h => stored i (by simp [h])) good' filed' room'
      (by omega)) ?_
    rintro ⟨b,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y,u'⟩ ⟨good2,filed2,near2,later2,room2⟩
    exact ⟨good2,filed2,near.trans near2,later.trans later2,by rw [Nat.mul_add,←Nat.add_assoc]; exact room2⟩

/-- The bodies that select nothing are walked once more. -/
theorem close_runs (w : World g s f t R) (q : Lists g) (p : Planted g s t R W) (good : Good g c)
    (filed : Filed g t R c.system) (once : c.system.order.val.Nodup)
    (stored : ∀ i ∈ c.system.order.val, i.val < g.bodies.val.length) {n : Nat} (room : Room c n)
    (fit : n + 536870912 ≤ Usize.max) (m : budget.Meter) :
    signature.equations.Selection.close c g s f t m ⦃ d u => Passed g t R c m (n + 536870912) d u ⦄ := by
  have total := p.total _ once
  unfold signature.equations.Selection.close
  refine via _ (close_loop_runs w q p _ 0#usize c m n (by simp) stored good filed room (by omega)) ?_
  rintro ⟨b,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y,u⟩ ⟨good,filed,near,later,room⟩
  exact returns rfl ⟨good,filed,near,later,by have := room.gates; omega,by have := room.reads; omega⟩

/-- These keys name equations with these owners. -/
def Owned (y : signature.System) (xs : List signature.Key) (os : List graph.Instance) : Prop :=
  List.Forall₂ (fun k i => ∃ e, y.equations.val[k.val]? = some e ∧ e.owner = i) xs os

theorem owner_kept {y z : signature.System}
    (same : z.equations.val.map (fun e => (e.owner,e.own,e.link)) =
      y.equations.val.map fun e => (e.owner,e.own,e.link))
    {k : signature.Key} {i : graph.Instance} (h : ∃ e, y.equations.val[k.val]? = some e ∧ e.owner = i) :
    ∃ e, z.equations.val[k.val]? = some e ∧ e.owner = i := by
  obtain ⟨e,read,own⟩ := h
  have := congrArg (fun l => l[k.val]?) same
  simp only [List.getElem?_map,read,Option.map_some] at this
  obtain ⟨d,read',eq⟩ := Option.map_eq_some_iff.mp this
  exact ⟨d,read',(congrArg Prod.fst eq).trans own⟩

theorem Owned.near {c d : signature.Selection} (h : Near c d) {xs : List signature.Key}
    {os : List graph.Instance} (own : Owned c.system xs os) : Owned d.system xs os :=
  own.imp fun _ _ => owner_kept h.2

/-- The equations of one unit are surveyed in turn. -/
theorem survey_loop_runs (w : World g s f t R) (q : Lists g) (p : Planted g s t R W) {xs : List signature.Key}
    {os : List graph.Instance} : ∀ (it : Iter signature.Key) (c : signature.Selection) (m : budget.Meter) (n : Nat),
      Rest it xs → Owned c.system xs os → Good g c → Filed g t R c.system → Room c n →
      n + 4 * (os.map W).sum ≤ Usize.max →
      signature.equations.Selection.survey_loop it c g s f t m ⦃ d u =>
        Passed g t R c m (n + 4 * (os.map W).sum) d u ⦄ := by
  induction xs generalizing os with
  | nil =>
    intro it c m n rest own good filed room fit
    cases own
    rw [signature.equations.Selection.survey_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨good,filed,.refl c,.refl m,by simpa using room⟩
  | cons k xs ih =>
    intro it c m n rest own good filed room fit
    obtain ⟨it',next,rest'⟩ := more rest
    cases own with
    | @cons _ i _ os head tail =>
    obtain ⟨e,read,rfl⟩ := head
    have low : k.val < c.system.equations.val.length := (List.getElem?_eq_some_iff.mp read).1
    simp only [List.map_cons,List.sum_cons] at fit ⊢
    rw [signature.equations.Selection.survey_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with equation_fit good.system low as ⟨e',read',owner,_⟩
    cases Option.some.inj (read.symm.trans read')
    step with references_runs w q p owner good filed room (by omega) m as ⟨d,u,good',filed',near,later,room'⟩
    refine WP.spec_mono (ih it' d u (n + 4 * W e.owner) rest' (Owned.near near tail) good' filed' room'
      (by omega)) ?_
    rintro ⟨d',u'⟩ ⟨good2,filed2,near2,later2,room2⟩
    exact ⟨good2,filed2,near.trans near2,later.trans later2,by rw [Nat.mul_add,←Nat.add_assoc]; exact room2⟩

theorem survey_runs (w : World g s f t R) (q : Lists g) (p : Planted g s t R W) {keys : Slice signature.Key}
    {os : List graph.Instance} (own : Owned c.system keys.val os) (good : Good g c)
    (filed : Filed g t R c.system) {n : Nat} (room : Room c n) (fit : n + 4 * (os.map W).sum ≤ Usize.max)
    (m : budget.Meter) :
    signature.equations.Selection.survey c g s f t keys m ⦃ d u =>
      Passed g t R c m (n + 4 * (os.map W).sum) d u ⦄ := by
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter keys =
      .ok ⟨keys,0⟩ := rfl
  unfold signature.equations.Selection.survey
  rw [start,bind_ok]
  exact survey_loop_runs w q p _ c m n (rest_start keys) own good filed room fit

attribute [scoped step] close_runs survey_runs

end RustM4.Configured.SourceChoosing

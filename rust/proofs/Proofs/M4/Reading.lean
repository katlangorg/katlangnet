import Proofs.M4.Comparison

/-! A concrete interpretation of the simultaneous round model. Lower
cells and guard classifications are fixed when taking a round. Copy,
clear, equality, install, age and saved-window handling are discharged
on the production definitions. -/

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

structure Law where
  context : Context
  system : System
  opened : Nat → Bool
  lower : Nat → Patterns
  decode : Decode
  domain : State → Reading → Prop

namespace Law

variable (p : Law)

abbrev ks := p.context.members.val
abbrev members := p.ks.map UScalar.val
abbrev step := roundStep p.system p.opened p.members p.lower

structure Current (a : State) (r : Reading) (x : Facts) : Prop where
  internal : p.domain a r
  validKeys : valid r p.ks
  clean : a.bill.failure = none
  cells : Matches p.decode a.graph p.ks (p.ks.map (cell r)) x

def model : Model Facts where
  step := p.step
  same := sameState p.members
  current := Current p
  checkpoint a z x := Matches p.decode a.graph p.ks z.val x
  invalid _ t := valid t p.ks ∧ (∀ k ∈ p.ks, cell t k = none)

structure Good : Prop where
  nonempty : p.ks ≠ []
  unique : p.ks.Nodup
  round : ∀ a r x, p.Current a r x →
    (∃ (b : State) (xs : List Answer),
      Simultaneous p.context (tick r) a p.ks b xs ∧
      b.bill.failure = none ∧ Continues p.decode a.graph b.graph ∧
      Faithful p.decode b.graph ∧ Matches p.decode b.graph p.ks xs (p.step x) ∧
      ∀ t, Updates (tick r) t p.ks xs → p.domain b t) ∨
    (∃ b, Incomplete p.context (tick r) a p.ks b ∧ b.bill.failure ≠ none)

end Law

namespace Law

variable {p : Law}

theorem resettable {a r x} (ok : p.Current a r x) (distinct : p.ks.Nodup) :
    ∃ t, signature.rounds.Reading.reset r p.context.members none = .ok t ∧
      p.model.invalid a t := by
  obtain ⟨t,run,changes⟩ := reset (keys := p.context.members) ok.validKeys distinct none
  refine ⟨t,run,fun k h => by rw [changes.size];exact ok.validKeys k h,?_⟩
  intro k h
  have wh := List.mem_map_of_mem (f := cell t) h
  change cell t k ∈ p.context.members.val.map (cell t) at wh
  rw [changes.written] at wh
  exact (List.mem_replicate.mp wh).2

theorem makeStep {a r x b xs} (ok : p.Current a r x) (distinct : p.ks.Nodup)
    (round : Simultaneous p.context (tick r) a p.ks b xs) (clean : b.bill.failure = none)
    (extendsFact : Continues p.decode a.graph b.graph) (agree : Faithful p.decode b.graph)
    (written : Matches p.decode b.graph p.ks xs (p.step x))
    (preserved : ∀ t, Updates (tick r) t p.ks xs → p.domain b t) :
    Nonempty (Step p.model p.context a r x) := by
  refine ⟨⟨b,xs,round,clean,fun _ _ h => extend h extendsFact,?_⟩⟩
  intro z vector
  subst xs
  have before : valid (tick r) p.context.members.val := ok.validKeys
  have seen : Matches p.decode b.graph p.ks (p.ks.map (cell (tick r))) x :=
    extend ok.cells extendsFact
  refine ⟨written,compared agree before seen written,?_⟩
  obtain ⟨t,run,out⟩ := install (vs := alloc.vec.Vec.deref z) before distinct
    (by simpa using (size round).1.symm)
  have change : Updates (tick r) t p.ks z.val := by simpa using out
  have after : valid t p.context.members.val := fun k h => by rw [out.size];exact before k h
  have final : Matches p.decode b.graph p.ks (p.ks.map (cell t)) (p.step x) := by
    rw [change.written]
    exact written
  refine ⟨t,run,⟨preserved t change,after,clean,final⟩,?_⟩
  intro y w check
  have reverse : sameState p.members y (p.step x) = sameState p.members (p.step x) y := by
    unfold sameState
    apply List.all_congr
    · rfl
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact eq_comm
  change _ = Result.ok (sameState p.members y (p.step x))
  rw [reverse]
  exact compared agree after final check

end Law

end RustM4.Rounds

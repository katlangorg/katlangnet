import Proofs.M4.Synchronous

/-! The reference parameter is a mathematical round, not a time bound.
The simulation interface describes just one simultaneous recomposition
and the representation of a snapshot. It assumes no convergence, chosen
classification or bound on the number of rounds required. -/

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

structure Model (σ : Type) where
  step : σ → σ
  same : σ → σ → Bool
  current : State → Reading → σ → Prop
  checkpoint : State → Values → σ → Prop
  invalid : State → Reading → Prop

variable {σ : Type} {c : Context} {d : Model σ}

/-- A completed step publishes every member together. Equality of
successive readings is checked before any cycle comparison. -/
structure Step (d : Model σ) (c : Context) (a : State) (r : Reading) (x : σ) where
  finish : State
  values : List Answer
  evaluate : Simultaneous c (tick r) a c.members.val finish values
  ready : finish.bill.failure = none
  preserved : ∀ w y, d.checkpoint a w y → d.checkpoint finish w y
  apply : ∀ z : Values, z.val = values →
    d.checkpoint finish z (d.step x) ∧
    signature.rounds.Reading.equal (tick r) finish.graph c.members (alloc.vec.Vec.deref z) = .ok (d.same x (d.step x)) ∧
    ∃ t, signature.rounds.Reading.install (tick r) c.members (alloc.vec.Vec.deref z) = .ok t ∧
      d.current finish t (d.step x) ∧
      ∀ y w, d.checkpoint finish w y →
        signature.rounds.Reading.equal t finish.graph c.members (alloc.vec.Vec.deref w) = .ok (d.same y (d.step x))

def CanStop (c : Context) (a : State) (r : Reading) : Prop :=
  ∃ b t, Incomplete c (tick r) a c.members.val b ∧ b.bill.failure ≠ none ∧
    signature.rounds.Reading.reset (tick r) c.members none = .ok t

structure Linked (c : Context) (d : Model σ) : Prop where
  inhabited : c.members.val ≠ []
  one : ∀ a r x, d.current a r x → Nonempty (Step d c a r x) ∨ CanStop c a r
  clean : ∀ a r x, d.current a r x → a.bill.failure = none
  cycle : ∀ a r x, d.current a r x → ∃ t,
    signature.rounds.Reading.reset r c.members none = .ok t ∧ d.invalid a t
  copy : ∀ a r x, d.current a r x → ∃ w,
    signature.rounds.Reading.snapshot r c.members = .ok w ∧ d.checkpoint a w x

def means (d : Model σ) (b : State) (t : Reading) : RoundOutcome σ → Prop
  | .settled y => d.current b t y ∧ b.bill.failure = none
  | .nonSettling => d.invalid b t ∧ b.bill.failure = none
  | .exhausted => False

def conclusion (d : Model σ) (expect : RoundOutcome σ)
    (call : Result (Reading × graph.Graph × budget.Meter)) : Prop :=
  ∃ (b : State) (t : Reading), call = .ok (t,b.graph,b.bill) ∧ (means d b t expect ∨ b.bill.failure ≠ none)

abbrev onward (c : Context) (a : State) (r : Reading) (w : Values) (age width : Usize) :=
  signature.rounds.Reading.settle_loop r a.graph c.env c.equations c.members a.bill w age width

def advance (c : Context) (a : State) (r : Reading) (w z : Values) (age width : Usize) :=
  let n := core.num.Usize.saturating_add age 1#usize
  if n = width then onward c a r z 0#usize (core.num.Usize.saturating_add width width)
  else onward c a r w n width

def verdict (d : Model σ) (x y : σ) (c : Context) (a : State) (r : Reading)
    (w z : Values) (age width : Usize) : Result (Reading × graph.Graph × budget.Meter) := do
  if d.same x (d.step x) then .ok (r,a.graph,a.bill)
  else if d.same y (d.step x) then
    let t ← signature.rounds.Reading.reset r c.members none
    .ok (t,a.graph,a.bill)
  else advance c a r w z age width

theorem once {a r x y w} (saved : d.checkpoint a w y) (single : Step d c a r x)
    (age width : Usize) :
    ∃ z t, d.checkpoint single.finish z (d.step x) ∧ d.current single.finish t (d.step x) ∧
      onward c a r w age width = verdict d x y c single.finish t w z age width := by
  obtain ⟨z,run,values,len⟩ := batch single.evaluate
  obtain ⟨snapshot,eq,t,install,current,compare⟩ := single.apply z values
  refine ⟨z,t,snapshot,current,?_⟩
  unfold round at run
  rw [onward,signature.rounds.Reading.settle_loop,run,bind_ok]
  simp [len,eq,install,compare y w (single.preserved w y saved),verdict,lift,advance,onward]

theorem incomplete {a r} (stops : CanStop c a r) (existsKey : c.members.val ≠ [])
    (w : Values) (age width : Usize) (expect : RoundOutcome σ) :
    conclusion d expect (onward c a r w age width) := by
  obtain ⟨b,t,broken,failed,reset⟩ := stops
  have call := stopped broken
  unfold round at call
  refine ⟨b,t,?_,.inr failed⟩
  rw [onward,signature.rounds.Reading.settle_loop,call,bind_ok]
  simp [existsKey,reset]

end RustM4.Rounds

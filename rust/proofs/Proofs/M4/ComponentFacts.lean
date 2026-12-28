import Relations.M4.ComponentFacts

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {d : Domain} {a : Assignment} {s : Reading} {decode : Decode}
variable {k : Key} {ks : List Key} {v : Marking} {x : Option signature.Answer} {c : Cells}

theorem Reflects.column (r : Reflects decode k x (c k.val)) :
    undecidedLink c k.val = x.isNone ∧ stillCalculation c k.val = x.any flag ∧
      x.isNone = (c k.val == .meaningless) ∧ x.map flag = bit c k := by
  unfold bit undecidedLink stillCalculation
  generalize eq : c k.val = b at *
  cases r with
  | answer _ test => simp [test]
  | cycle => exact ⟨rfl,rfl,rfl,rfl⟩

theorem Reflects.fact (r : Reflects decode k x (c k.val)) (existsFact : x.isSome) :
    ∃ t, x = some t ∧ decode k t (factOf (c k.val)) := by
  generalize eq : c k.val = b at *
  cases r with
  | answer read => exact ⟨_,rfl,read⟩
  | cycle => cases existsFact

theorem reflected (bound : Rounds.valid s ks) (ready : Present s ks)
    (ok : Resolved h decode a s ks) (fit : Extends a.values.val v) :
    Accounts s (h.bits v) ks := by
  intro k mem
  have wait := ready k mem
  have hit := List.getElem?_eq_getElem (bound k mem)
  have col := (ok k mem wait v fit).column
  simp only [Rounds.cell,hit,Option.join_some] at col
  exact ⟨_,hit,wait,col.1,col.2.1⟩

theorem informed (ok : Resolved h decode a s ks)
    (done : Complete a.values.val → Present s ks) :
    Independent ks h.bits a s := by
  constructor
  · intro v fit k mem b hit
    by_cases wait : s.waiting.val[k.val]? = some true
    · simp [known,wait] at hit
    rw [←(ok k mem wait v fit).column.2.2.2]
    simpa [known,wait,Rounds.cell] using hit
  intro total v fit k mem
  have wait := done total k mem
  rw [←(ok k mem wait v fit).column.2.2.2]
  simp [known,wait,Rounds.cell]

theorem Resolved.subset {xs : List Key} (ok : Resolved h decode a s ks)
    (inside : ∀ k ∈ xs, k ∈ ks) : Resolved h decode a s xs :=
  fun k mem => ok k (inside k mem)

end RustM4.Support

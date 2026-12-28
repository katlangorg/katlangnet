import Proofs.M4.Decisions

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {a b : Assignment} {ks : List Key} {s : Reading} {c : Meaning} {v : Marking}

theorem can_force {x seen : Choice} {bit : Bool}
    (h : advice true x seen = some bit) : x = none ∧ seen = some true ∧ bit = true := by
  rcases x with _|(_|_) <;> rcases seen with _|(_|_) <;> simp [advice] at h
  exact ⟨rfl,rfl,h⟩

theorem originally_true {i : Nat} (width : b.values.val.length = a.values.val.length)
    (closed : Complete b.values.val) (scope : ∀ v, Extends a.values.val v → Within b.values.val v)
    (free : a.values.val[i]? = some none) :
    b.values.val[i]? = some (some true) := by
  obtain ⟨v,fits,yes⟩ := extend_true a free
  have pos := (List.getElem?_eq_some_iff.mp free).choose
  rw [←width] at pos
  have h := List.getElem?_eq_getElem pos
  generalize eq : b.values.val[i]'pos = x at h
  rcases x with _|(_|_)
  · exact False.elim (closed (List.mem_of_getElem? h))
  · exact False.elim (Bool.false_ne_true ((scope v fits i h).symm.trans yes))
  exact h

theorem retained (ok : Independent ks c a s) (width : a.values.val.length = ks.length)
    (same : b.values.val.length = ks.length) (closed : Complete b.values.val)
    (scope : ∀ v, Extends a.values.val v → Within b.values.val v) :
    Certified (KeepsSupport ks c b) a (some b) s ks := by
  simp only [Certified,Option.any_some,Option.isSome_some]
  split
  next bad => exact fun _ => disagrees ok bad
  next live =>
    constructor
    · intro v h j k y hit seen
      obtain ⟨free,note,rfl⟩ := can_force seen
      have pos := (List.getElem?_eq_some_iff.mp hit).choose
      rw [←width] at pos
      have blank : a.values.val[j]? = some none := by
        simp [List.getElem?_eq_getElem pos] at free ⊢
        exact free
      have old := originally_true (same.trans width.symm) closed scope blank
      rw [Nat.zero_add]
      cases atJ : v j with
      | true => rfl
      | false =>
        exact False.elim (h.1 j k hit old atJ
          (ok.fixed v h.2 k (List.mem_of_getElem? hit) true note))
    intro done v fit _ j k hit prev current yes
    have read := ok.total done v fit k (List.mem_of_getElem? hit)
    have pos := (List.getElem?_eq_some_iff.mp hit).choose
    rw [←width] at pos
    have seen := bit_at done pos fit
    rw [current] at seen
    apply live
    rw [conflict]
    exact ⟨j,k,hit,by simpa using prev,by simpa using seen,read.trans yes⟩

theorem certified {prior : Option Assignment} (ok : Independent ks c a s)
    (width : a.values.val.length = ks.length)
    (assigned : ∀ b, prior = some b → b.values.val.length = ks.length ∧ Complete b.values.val)
    (scope : ∀ v, Extends a.values.val v → Chosen prior v) :
    Certified (Defensible ks c prior) a prior s ks := by
  cases prior with
  | none => exact decided ok
  | some b => exact retained ok width (assigned b rfl).1 (assigned b rfl).2 scope

end RustM4.Support

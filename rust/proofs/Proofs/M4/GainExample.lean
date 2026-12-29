import Proofs.M4.GainDrain

/-! Parallel premises establish their target only with a seed.
The same graph contains a self-edge that cannot establish its own key. -/

namespace RustM4.Propagation

open Aeneas.Std katlang_kernel «structure» gain RustM2

namespace Example

/-- Two occurrences of the first premise feed the first rule.
The second rule offers a self-cycle for the same conclusion. -/
def wires (k : Usize) : List Usize :=
  if k.val = 0 then [0#usize,0#usize] else if k.val = 1 then [1#usize] else []

def pair (seed : Bool) : Net where
  node k := k.val < 2
  seed k := seed = true ∧ k.val = 0
  wires := wires
  dest a := if a.val < 2 then some 1#usize else none
  inputs := by
    intro i j h
    unfold wires at h
    split at h
    · simp at h
      subst i
      exact ⟨by omega,by simp⟩
    split at h
    · simp at h
      subst i
      exact ⟨by omega,by simp⟩
    simp at h
  outputs := by
    intro a k h
    split at h
    · cases h; simp
    contradiction

def pending (seed : Bool) : List Usize := if seed then [0#usize] else []
def waiting (seed : Bool) : List Usize := if seed then [1#usize] else [0#usize,1#usize]

def initial (seed : Bool) : Evidence :=
  let empty : scope.Index Usize := ⟨⟨.new _,.new _⟩,.new _⟩
  let direct : Claim := ⟨seed,.from [0#usize,0#usize] (by simp; have := room; omega)⟩
  let cycle : Claim := ⟨false,.from [1#usize] (by simp; have := room; omega)⟩
  { absent := empty, bound := empty, rows := empty, supplied := empty
    todo := ⟨.new _,0#usize⟩
    claims := .from [direct,cycle] (by simp; have := room; omega)
    reasons := .from [⟨1#usize,2#usize⟩,⟨1#usize,1#usize⟩] (by simp; have := room; omega)
    ready := ⟨.from [0#usize] (by simp; have := room; omega),if seed then 1#usize else 0#usize⟩ }

private theorem split_key (j : Usize) : j = 0#usize ∨ j = 1#usize ∨ 2 ≤ j.val := by
  simp only [eqval]
  simp
  omega

theorem concrete (b : Bool) :
    Presented (pair b) (initial b) (pending b) (waiting b) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases b
    · exact ⟨rfl,[0#usize],by simp [initial,pending]⟩
    exact ⟨rfl,[],by simp [initial,pending]⟩
  · cases b <;> simp [pending,pair]
  · cases b <;> simp [waiting]
  · have := room
    cases b <;> simp [pending,waiting] <;> omega
  · intro j
    simp [pair,initial]
  · intro j
    rcases split_key j with rfl|rfl|large
    · simp [pair,Holds,initial]
    · simp [pair,Holds,initial]
    have no : j.val ≠ 0 := by omega
    have away : (initial b).claims.val[j.val]? = none := List.getElem?_eq_none (by simpa [initial])
    simp [pair,no,Holds,away]
  · intro j
    rcases split_key j with rfl|rfl|large
    · cases b <;> simp [waiting,pair]
    · cases b <;> simp [waiting,pair]
    have a : j ≠ 0#usize := by rw [Ne,eqval]; simp; omega
    have c : j ≠ 1#usize := by rw [Ne,eqval]; simp; omega
    cases b <;> simp [waiting,pair,a,c] <;> omega
  · intro j c read
    rcases split_key j with rfl|rfl|large
    · simp [initial] at read
      subst c
      simp [pair,wires]
    · simp [initial] at read
      subst c
      simp [pair,wires]
    have nil : (initial b).claims.val[j.val]? = none := List.getElem?_eq_none (by simpa [initial])
    rw [nil] at read
    contradiction
  · intro a
    rcases split_key a with rfl|rfl|large
    · simp [initial,pair]
    · simp [initial,pair]
    have nil : (initial b).reasons.val[a.val]? = none := List.getElem?_eq_none (by simpa [initial])
    simp [pair,nil]
    omega
  · intro a r read
    rcases split_key a with rfl|rfl|large
    · simp [initial] at read
      subst r
      cases b <;> simp [pending,waiting,credits,pair,wires]
    · simp [initial] at read
      subst r
      cases b <;> simp [pending,waiting,credits,pair,wires]
    have nil : (initial b).reasons.val[a.val]? = none := List.getElem?_eq_none (by simpa [initial])
    rw [nil] at read
    contradiction

theorem both (b : Bool) :
    ∃ z, (initial b).propagate = .ok z ∧ (Holds z 1#usize ↔ b = true) := by
  obtain ⟨z,run,_,_,ans⟩ := closure (concrete b)
  refine ⟨z,run,?_⟩
  rw [ans 1#usize (by simp [pair])]
  constructor
  · intro derive
    apply derive (fun _ => b = true)
    refine ⟨fun _ h => h.1,?_⟩
    intro a j dest rule
    rcases split_key a with rfl|rfl|large
    · exact rule 0#usize (by simp [pair,wires])
    · exact rule 1#usize (by simp [pair,wires])
    simp [pair] at dest
    omega
  · intro seed p closed
    apply closed.2 0#usize 1#usize (by simp [pair])
    intro j h
    apply closed.1
    refine ⟨seed,?_⟩
    by_contra no
    by_cases one : j.val = 1 <;> simp [pair,wires,no,one] at h

end Example

end RustM4.Propagation

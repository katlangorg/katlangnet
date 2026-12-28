import Proofs.M4.Prompt

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

def Trail (a b : Assignment) (action : Action) (prev : Option Usize) (changed : Bool)
    (start : Nat) (valid : Marking → Prop) : Prop :=
  match action with
  | .Reject => ∀ v, Extends a.values.val v → ¬ valid v
  | .Again => holes b.values.val ≤ holes a.values.val ∧
      (changed = false → holes b.values.val < holes a.values.val) ∧
      ∀ v, Extends b.values.val v ↔ Extends a.values.val v ∧ valid v
  | .Split i => b = a ∧ changed = false ∧
      (prev = some i ∨ b.values.val[i.val]? = some none) ∧
      ∀ v, Extends a.values.val v → valid v
  | .Complete => b = a ∧ changed = false ∧ prev = none ∧
      (∀ j, start ≤ j → b.values.val[j]? ≠ some none) ∧
      ∀ v, Extends a.values.val v → valid v

variable {a b : Assignment} {s : Reading} {i : Usize} {k : Key} {ks : List Key}
variable {support changed : Bool} {action : Action} {prev : Option Usize} {x : Choice}

abbrev atTail (a b : Assignment) (s : Reading) (support : Bool) (x : Choice) (prev : Option Usize)
    (changed : Bool) (ks : List Key) (i : Usize) (action : Action) :=
  Trail a b action (vacancy prev x i) changed (i.val+1)
    (Satisfies (i.val+1) ks s support a.values.val)

theorem keep (here : a.values.val[i.val]? = some x)
    (compatible : ∀ v, Extends a.values.val v →
      ∀ w, advice support x (known s k) = some w → v i.val = w)
    (rest : atTail a b s support x prev changed ks i action) :
    Trail a b action prev changed i.val (Satisfies i.val (k::ks) s support a.values.val) := by
  have eq (v : Marking) (ext : Extends a.values.val v) :
      Satisfies i.val (k::ks) s support a.values.val v ↔
      Satisfies (i.val+1) ks s support a.values.val v :=
    (satisfied here).trans (and_iff_right (compatible v ext))
  cases action with
  | Reject => exact fun v fit yes => rest v fit ((eq v fit).mp yes)
  | Again =>
    obtain ⟨len,less,same⟩ := rest
    refine ⟨len,less,fun v => (same v).trans ?_⟩
    exact ⟨fun ⟨fit,h⟩ => ⟨fit,(eq v fit).mpr h⟩,fun ⟨fit,h⟩ => ⟨fit,(eq v fit).mp h⟩⟩
  | Split j =>
    obtain ⟨rfl,clean,free,all⟩ := rest
    refine ⟨rfl,clean,?_,fun v fit => (eq v fit).mpr (all v fit)⟩
    rcases free with h | h
    · cases prev <;> cases x <;> simp [vacancy] at h <;> subst j <;> simp [here]
    exact .inr h
  | Complete =>
    obtain ⟨rfl,clean,free,suffix,all⟩ := rest
    have head : prev = none ∧ x ≠ none := by cases prev <;> cases x <;> simp_all [vacancy]
    refine ⟨rfl,clean,head.1,?_,fun v fit => (eq v fit).mpr (all v fit)⟩
    intro j ge
    by_cases atI : i.val = j
    · subst j
      simpa [here] using head.2
    exact suffix j (by omega)

theorem push (here : a.values.val[i.val]? = some none) {w : Bool}
    (bit : advice support none (known s k) = some w)
    (rest : atTail ⟨RustM3.write a.values i (some w)⟩ b s support none prev true ks i action) :
    Trail a b action prev changed i.val (Satisfies i.val (k::ks) s support a.values.val) := by
  let u : Assignment := ⟨RustM3.write a.values i (some w)⟩
  have eq (v : Marking) :
      Extends u.values.val v ∧ Satisfies (i.val+1) ks s support u.values.val v ↔
      Extends a.values.val v ∧ Satisfies i.val (k::ks) s support a.values.val v := by
    simp only [u,RustM3.write_val,following,restrict here,satisfied here,bit]
    simp [and_assoc]
  cases action with
  | Reject =>
    intro v h ok
    obtain ⟨fit,sat⟩ := (eq v).mpr ⟨h,ok⟩
    exact rest v fit sat
  | Again =>
    obtain ⟨len,_,same⟩ := rest
    simp only [RustM3.write_val] at len
    have lt := fewer here w
    exact ⟨by omega,by intro;omega,fun v => (same v).trans (eq v)⟩
  | Complete | Split _ => cases rest.2.1

end RustM4.Support

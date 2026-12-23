import Proofs.Decisions
import Proofs.Determinacy

/-! Determinacy supplies the converse direction for every complete source refinement. A clean derivation always has a retained root. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel RustM2 Storage

variable {t : Units} {ts us : List lexer.Token} {ns vs : List (Nat × Nat)}
  {ds es : List diagnostics.Diagnostic} {profile : reader.Profile} {out : Outcome}

theorem onePartition (p : Lex.Document t ts ns ds) (q : Lex.Document t us vs es) :
    ts = us ∧ ns = vs ∧ ds = es := by
  unfold Lex.Document at p q
  split at p <;> rename_i h
  · rw [ite_eq_left h] at q
    exact Lex.unique p q
  rw [ite_eq_right h] at q
  grind only

theorem wholeHasRoot (lex : Lex.Document t ts ns ds) (ok : language t ts ns profile out)
    (clean : (ds.any errorBit || out.reports.any Storage.isError) = false) :
    out.root.isSome = true := by
  unfold language at ok
  split at ok
  · obtain ⟨s,_,result,_,finish⟩ := ok
    cases result with
    | halted p =>
      obtain ⟨rfl,errors⟩ := finish
      simp [stopped,errors] at clean
    | endOf p root =>
      obtain ⟨_,_,_,rfl⟩ := finish
      simp only [finalTree] at clean ⊢
      split <;> rename_i found
      · simp [found,List.any_append,Storage.isError] at clean
      rfl
  · rename_i h
    simp [Lex.Document,h] at lex
    simp [lex.2.2,errorBit] at clean

theorem complete (sound : Total language) : Complete language := by
  intro t ts ns ds profile out lex rule cap
  obtain ⟨d,run,es,o,read,tree,matchRoot,reserved,height,notes⟩ := sound t cap profile
  obtain ⟨rfl,rfl,rfl⟩ := onePartition read lex
  cases sameOut tree rule
  exact ⟨d,run,rfl,rfl,matchRoot,reserved,height,notes⟩

theorem acceptance (sound : Total language) : Acceptance language :=
  accepts_iff sound (complete sound)

theorem rejected (sound : Total language) : Rejection language :=
  rejection sound (fun _ _ _ _ _ _ => wholeHasRoot)

end RustM3.Grammar

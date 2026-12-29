import Proofs.M4.ParserCells

/-! Bundles and comparison lists change independently of form and
pattern storage. Grouping copies the old form or allocates a capture
at the original output address. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 Access.Root

variable {t : Units} {d : raw.Document} {a b : raw.Tree}

theorem Entries.put {i n} (ok : Entries t d a)
    (call : raw.Tree.put a i n = .ok b) : Entries t d b := by
  rw [raw.Tree.put] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt with
  | none => simp at call
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨ok.nodes,ok.patterns,ok.scopes⟩

theorem Entries.chain {i} (ok : Entries t d a)
    (call : raw.Tree.chain a = .ok (i,b)) : Entries t d b := by
  rw [raw.Tree.chain] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.nodes,ok.patterns,ok.scopes⟩

theorem Entries.link {i op n} (ok : Entries t d a)
    (call : raw.Tree.link a i op n = .ok b) : Entries t d b := by
  rw [raw.Tree.link] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt with
  | none => simp at call
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨ok.nodes,ok.patterns,ok.scopes⟩

private theorem extended (dst src n) :
    ∀ a i, Returns (fun b => Entries t d a → Entries t d b) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (fun b => Entries t d a → Entries t d b) (loop a i))
  · frame_admissible
  intro loop ih a i b run ok
  dsimp only at run
  split at run
  · obtain ⟨o,_,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    apply ih mid j b run
    cases o with
    | none => cases Result.ok_injective step;exact ok
    | some => exact ok.put step
  cases Result.ok_injective run
  exact ok

theorem Entries.extend {dst src} (ok : Entries t d a)
    (call : raw.Tree.extend a dst src = .ok b) : Entries t d b := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact extended _ _ _ a _ b call ok

theorem Entries.group {id span n} (ok : Entries t d a)
    (call : raw.Tree.group a id span = .ok (n,b)) : Entries t d b := by
  rw [raw.Tree.group] at call
  obtain ⟨s,get,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact ok.emit call trivial
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact ok.emit call trivial
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => exact ok.emit call (ok.scope get).2
  | some i =>
    obtain ⟨e,read,call⟩ := returned call
    obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
    have same : f = e.form := by
      cases h : e.form <;> simp [h] at copy <;> exact copy.1.symm
    subst f
    cases spread
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      have prior := ok.expr read
      exact ok.push_expr call prior
    exact ok.emit call (ok.scope get).2

end RustM4.ParserRoom

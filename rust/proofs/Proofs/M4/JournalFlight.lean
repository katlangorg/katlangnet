import Proofs.M4.JournalReader

/-! Neither the final token check nor the structural preflight can
erase a prior error. A stopped parser cannot supply a root. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

private theorem pending : ∀ it (p : Parser),
    Keeps (stamp p.input) (measure.Parser.preflight_loop0_loop0 it p) := by
  apply measure.Parser.preflight_loop0_loop0.fixpoint_induct
    (motive := fun loop => ∀ it (p : Parser), Keeps (stamp p.input) (loop it p))
  · frame_admissible
  intro loop ih it p
  dsimp only
  repeat' first | apply ih | reader_step

private theorem measured (p : Parser) : ∀ work,
    Keeps (stamp p.input) (measure.Parser.preflight_loop0 work p) := by
  apply measure.Parser.preflight_loop0.fixpoint_induct p
    (motive := fun loop => ∀ work, Keeps (stamp p.input) (loop work))
  · frame_admissible
  intro loop ih work pair get
  dsimp only at get
  obtain ⟨⟨o,v⟩,_,get⟩ := returned get
  cases o with
  | none =>
    obtain ⟨i,_,get⟩ := returned get
    obtain ⟨q,run,get⟩ := returned get
    cases Result.ok_injective get
    exact pending i p q run
  | some item =>
    obtain ⟨_,_⟩ := item
    obtain ⟨_,_,get⟩ := returned get
    split at get
    · obtain ⟨_,report,get⟩ := returned get
      cases Result.ok_injective get
      exact ⟨⟨le_rfl,le_rfl,(counted report).1,id⟩,rfl,fun ok => ok⟩
    obtain ⟨_,_,get⟩ := returned get
    obtain ⟨_,_,get⟩ := returned get
    exact ih _ pair get

theorem flight (p : Parser) (root) : Keeps (stamp p.input) (measure.Parser.preflight p root) := by
  rw [measure.Parser.preflight]
  apply Journal.skip
  intro work
  exact measured p work

theorem finished {m q : Parser} {t : Units} {d : raw.Document}
    (drive : Parser.drive m t = .ok q) (complete : Parser.complete m t 0#usize = .ok d)
    (root : d.root.isSome = true) (clean : d.diagnostics.errors.val = 0) :
    d.root = some 0#usize ∧ Clean (stamp q.input) := by
  rw [Parser.complete,drive,bind_ok] at complete
  obtain ⟨r,last,complete⟩ := returned complete
  have monotone : Preserved (stamp q.input) (stamp r) := by
    split at last
    · cases Result.ok_injective last;exact .refl _
    obtain ⟨_,_,last⟩ := returned last
    split at last
    · cases Result.ok_injective last;exact .refl _
    obtain ⟨_,_,last⟩ := returned last
    exact (here _ _ _ last).toPreserved
  obtain ⟨⟨p,h⟩,run,complete⟩ := returned complete
  cases h with
  | none =>
    simp [core.option.Option.is_some] at complete
    subst d
    contradiction
  | some height =>
    simp [core.option.Option.is_some] at complete
    subst d
    refine ⟨rfl,monotone.clean ?_⟩
    split at run
    · cases Result.ok_injective run
    rename_i active
    obtain ⟨⟨i,u⟩,up,run⟩ := returned run
    cases Result.ok_injective run
    have earlier := flight {q with input := r} _ _ up
    exact ⟨Nat.eq_zero_of_le_zero (earlier.errors.trans (Nat.le_of_eq clean)),
      Bool.eq_false_iff.mpr active⟩

end RustM4.ParserRoom.Journal

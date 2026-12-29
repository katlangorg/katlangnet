import Proofs.M4.BodyState

/-! Finishing a clause appends to the selected family. The mutation
closure writes only group storage, including on the duplicate and
recovered paths. -/

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.declarations.groups

variable {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}

theorem edit_clauses {id c back} (ok : Safe w d p)
    (edit : Tree.clauses_mut p.tree id = .ok (c,back)) (next : raw.Clauses) :
    Entries w.text d (back next) := by
  rw [Tree.clauses_mut] at edit
  obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
  obtain ⟨⟨o,_⟩,_,edit⟩ := returned edit
  cases o
  · simp at edit
  cases Result.ok_injective edit
  exact ⟨ok.entries.nodes,ok.entries.patterns,ok.entries.scopes⟩

theorem finish_clause {pending : Pending} (ok : Safe w d p)
    (run : Parser.finish_clause p pending = .ok q)
    (small : pending.rows.val < Usize.max) : Safe w d q := by
  rw [Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,create,run⟩ := returned run
  have mid := ok.output_body create small
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨r,adjust,run⟩ := returned run
  have tape : SameTape w r := by
    split at adjust
    · exact mid.tape.error adjust
    cases Result.ok_injective adjust;exact mid.tape
  obtain ⟨⟨clauses,_⟩,edit,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,_,run⟩ := returned run
  have ready := mid.arena (mid.edit_clauses edit {clauses with branches,marker})
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact (ready.input tape).declarations
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  split at run
  case isFalse =>
    obtain ⟨_,err,run⟩ := returned run
    cases Result.ok_injective run
    exact (ready.input (tape.error err)).declarations
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact (ready.input tape).declarations
  split at run
  · split at run <;> cases Result.ok_injective run <;> exact (ready.input tape).declarations
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,warn,run⟩ := returned run
  cases Result.ok_injective run
  exact (ready.input (tape.warn warn)).declarations

end RustM4.ParserRoom.Safe

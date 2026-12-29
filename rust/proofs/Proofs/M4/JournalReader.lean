import Proofs.M4.JournalCursor

/-! Reader updates through punctuation recovery, binding checks,
delimiter limits and the chain-depth limit. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

scoped macro "reader_step" : tactic => `(tactic|
  first
  | apply Journal.advance
  | apply Journal.stand_in
  | apply Journal.own
  | apply Journal.error
  | apply Journal.here
  | apply Journal.skipped
  | apply Journal.warn
  | journal_step
  | (apply Journal.done; exact ⟨⟨le_rfl,le_rfl,le_rfl,fun h =>
      Bool.noConfusion (show true = false from h)⟩,rfl,fun ok => ok⟩))

theorem binding (r : reader.Reader) (text pos) :
    Keeps (stamp r) (reader.Reader.binding r text pos) := by
  unfold reader.Reader.binding
  repeat' reader_step

theorem expect (r : reader.Reader) (kind) : Keeps (stamp r) (reader.Reader.expect r kind) := by
  unfold reader.Reader.expect
  repeat' reader_step

theorem unseparated (r : reader.Reader) (item issue) :
    Keeps (stamp r) (reader.Reader.unseparated r item issue) := by
  unfold reader.Reader.unseparated
  repeat' reader_step

theorem enter (r : reader.Reader) (weight) : Keeps (stamp r) (reader.Reader.enter r weight) := by
  unfold reader.Reader.enter
  repeat' reader_step

theorem begin_reader (r : reader.Reader) (close weight) :
    Keeps (stamp r) (reader.Reader.begin r close weight) := by
  unfold reader.Reader.begin
  repeat' first | apply enter | journal_step

theorem leave (r : reader.Reader) (weight) :
    Keeps (stamp r) (reader.Reader.exit r weight) := by
  unfold reader.Reader.exit
  repeat' journal_step

theorem finish (r : reader.Reader) (close weight) :
    Keeps (stamp r) (reader.Reader.finish r close weight) := by
  unfold reader.Reader.finish
  repeat' first | apply leave | reader_step

theorem reject_chain (r : reader.Reader) (pos) :
    Keeps (stamp r) (reader.Reader.reject_chain r pos) := by
  unfold reader.Reader.reject_chain
  repeat' reader_step

scoped macro "parse_step" : tactic => `(tactic|
  first
  | apply Journal.binding
  | apply Journal.expect
  | apply Journal.unseparated
  | apply Journal.enter
  | apply Journal.begin_reader
  | apply Journal.finish
  | apply Journal.reject_chain
  | reader_step)

end RustM4.ParserRoom.Journal

import Proofs.M4.JournalFlight
import Proofs.M4.JournalDispatch

/-! Pair the arena with its reader at the same terminal state.
This recovers the parser path needed to use `each` at a clean
document, including a document produced at diagnostic limit zero. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

def AtEnd (w : Driver.SourceFile) (tree : raw.Tree) (last : Stamp) : Prop :=
  ∃ q, Reached w q ∧ Terminal q ∧ q.tree = tree ∧ stamp q.input = last

private theorem traced (w : Driver.SourceFile) :
    ∀ m, Returns (fun out => Reached w m →
      AtEnd w out.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Read.get out)) (Parser.drive_loop m w.text) := by
  apply Parser.drive_loop.fixpoint_induct w.text
    (motive := fun loop => ∀ m, Returns (fun out => Reached w m →
      AtEnd w out.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Read.get out)) (loop m))
  · frame_admissible
  intro loop ih m out run seen
  dsimp only at run
  cases stop : m.input.stopped with
  | true =>
    rw [ite_eq_left stop] at run
    cases Result.ok_injective run
    exact ⟨m,seen,.inl stop,rfl,rfl⟩
  | false =>
    simp only [stop,Bool.false_eq_true,ite_false] at run
    obtain ⟨⟨o,s⟩,pop,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact ⟨m,seen,.inr ⟨s,pop⟩,rfl,by rw [←stop];rfl⟩
    | some a =>
      cases a with
      | Expr x | Pattern x | Body x =>
        obtain ⟨q,step,run⟩ := returned run
        exact ih q out run (.next seen stop pop step)
      | Exit =>
        simp only [(Recovery.exit _ _).1,bind_ok] at run
        exact ih _ out run (.next seen stop pop rfl)

theorem final_state (w : Driver.SourceFile) {m : Parser}
    (call : Parser.drive w.initial w.text = .ok m) : AtEnd w m.tree (stamp m.input) := by
  rw [Parser.drive] at call
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  exact traced w _ _ run .start

theorem clean_parse {t : Units} {cap profile d}
    (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) :
    d.root = some 0#usize ∧ ∃ w : Driver.SourceFile, ∃ q,
      w.text = t ∧ w.profile = profile ∧ w.cap = cap ∧ Reached w q ∧
        Clean (stamp q.input) ∧ (∃ s, katlang_kernel.parser.Stack.pop q.stack = .ok (none,s)) ∧ q.tree = d.tree := by
  obtain ⟨s,m,ds,start,boot⟩ := Grammar.beginFile le cap profile
  let w : Driver.SourceFile := ⟨t,cap,profile,s,m,ds,start⟩
  have complete := boot.symm.trans read
  have call := complete
  rw [Parser.complete] at call
  obtain ⟨z,drive,_⟩ := returned call
  obtain ⟨root,good⟩ := finished drive complete (clean_root read clean) clean
  obtain ⟨q,seen,terminal,tree,eq⟩ := final_state w drive
  have ok : Clean (stamp q.input) := eq.symm ▸ good
  refine ⟨root,w,q,rfl,rfl,rfl,seen,ok,?_,tree.trans (arena drive complete).symm⟩
  exact terminal.resolve_left (by simp [show q.input.stopped = false from ok.2])

end RustM4.ParserRoom.Journal

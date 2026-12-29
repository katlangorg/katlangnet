import Proofs.M4.ParserTrace

/-! The M3 continuation equation proves the result of parsing. Recover
the chronological sequence of successful handlers from the actual
drive loop too. This supports induction over *every* stored node, even
when a later handler stops parsing and leaves frames outstanding. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 Access.Root parser

inductive Reached (w : Driver.SourceFile) : Parser → Prop where
  | start : Reached w w.initial
  | next {m a s q} : Reached w m → m.input.stopped = false →
    Stack.pop m.stack = .ok (some a,s) →
    Machine.dispatch w.text {m with stack := s} a = .ok q → Reached w q

def Terminal (m : Parser) : Prop :=
  m.input.stopped = true ∨ ∃ s, Stack.pop m.stack = .ok (none,s)

def FinalTree (w : Driver.SourceFile) (tree : raw.Tree) : Prop :=
  ∃ q, Reached w q ∧ Terminal q ∧ q.tree = tree

private theorem traced (w : Driver.SourceFile) :
    ∀ m, Returns (fun out => Reached w m →
      FinalTree w out.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (Parser.drive_loop m w.text) := by
  apply Parser.drive_loop.fixpoint_induct w.text
    (motive := fun loop => ∀ m, Returns (fun out => Reached w m →
      FinalTree w out.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (loop m))
  · frame_admissible
  intro loop ih m out run seen
  dsimp only at run
  cases stop : m.input.stopped with
  | true =>
    rw [ite_eq_left stop] at run
    cases Result.ok_injective run
    exact ⟨m,seen,.inl stop,rfl⟩
  | false =>
    simp only [stop,Bool.false_eq_true,ite_false] at run
    obtain ⟨⟨o,s⟩,pop,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact ⟨m,seen,.inr ⟨s,pop⟩,rfl⟩
    | some a =>
      cases a with
      | Expr x | Pattern x | Body x =>
        obtain ⟨q,step,run⟩ := returned run
        exact ih q out run (.next seen stop pop step)
      | Exit =>
        simp only [(Recovery.exit _ _).1,bind_ok] at run
        exact ih _ out run (.next seen stop pop rfl)

theorem final_tree (w : Driver.SourceFile) {m : Parser}
    (call : Parser.drive w.initial w.text = .ok m) : FinalTree w m.tree := by
  rw [Parser.drive] at call
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  exact traced w _ _ run .start

theorem actual {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d) :
    ∃ w : Driver.SourceFile, w.text = t ∧ w.profile = profile ∧ w.cap = cap ∧
      d.numbers = w.initial.numbers ∧ FinalTree w d.tree := by
  obtain ⟨w,q,xs,rfl,mode,limit,steps,same,numbers,last⟩ := receipt le read
  refine ⟨w,rfl,mode,limit,numbers,?_⟩
  rw [same]
  rcases last with ⟨_,_,dead⟩ | ⟨rfl,_⟩
  · obtain ⟨_,_,call⟩ := steps.stopped w.start.frames dead
    have path := final_tree w call
    exact path
  obtain ⟨_,_,call⟩ := steps.finished w.start.frames
  have path := final_tree w call
  exact path

end RustM4.ParserRoom

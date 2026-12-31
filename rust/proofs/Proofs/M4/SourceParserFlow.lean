import Proofs.M4.SourceParserRoots
import Proofs.M4.SourceBlockedScan

/-! Follow the chronological parser trace. Only a parser that was
still running when its stack emptied can publish a document root.
A diagnostic can block the loader without stopping that parser. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom

def Preserves (a : Action) : Prop :=
  ∀ (w : Driver.SourceFile) (p : Parser) (s : katlang_kernel.parser.Stack) xs q,
    ParserRoom.Reached w p → p.input.stopped = false →
    katlang_kernel.parser.Stack.pop p.stack = .ok (some a,s) →
    Machine.Pending s xs → Roots p (a :: xs) →
    Machine.dispatch w.text {p with stack := s} a = .ok q →
    q.input.stopped = false → Active q

theorem exit : Preserves .Exit := by
  intro w p s xs q _ _ _ pending root run _
  cases Result.ok_injective run
  exact ⟨xs,pending,root⟩

structure Actions : Prop where
  expressions : ∀ e, Preserves (.Expr e)
  bodies : ∀ b, Preserves (.Body b)
  patterns : ∀ f, Preserves (.Pattern f)

theorem Actions.reached (all : Actions) {w : Driver.SourceFile} {p : Parser}
    (seen : ParserRoom.Reached w p) (live : p.input.stopped = false) : Active p := by
  induction seen with
  | start => exact initial _
  | @next m a s q previous running popped run ih =>
    obtain ⟨xs,pending,prior⟩ := ih running
    cases xs with
    | nil =>
      rw [Machine.done pending] at popped
      cases Result.ok_injective popped
    | cons x xs =>
      obtain ⟨t,take,tail⟩ := Machine.pop pending
      have pair := Result.ok_injective (take.symm.trans popped)
      have same : x = a := Option.some.inj (congrArg Prod.fst pair)
      have stack : t = s := congrArg Prod.snd pair
      subst x t
      have pass : Preserves a := by
        cases a with
        | Exit => exact exit
        | Expr => exact all.expressions _
        | Body => exact all.bodies _
        | Pattern => exact all.patterns _
      exact pass w m s xs q previous running popped tail prior run live

theorem Actions.documents (all : Actions) : Documents ∧ BlockedDocuments ∧ LiveDeclarations := by
  have count : ∀ t cap profile d, parser.parse t cap profile = .ok d →
      ∀ b, d.root = some b → Occurrences d.tree b := by
    intro t cap profile d read b root
    obtain ⟨rfl,w,q,_,_,_,seen,live,⟨_,empty⟩,tree,_⟩ := at_exit read root
    rw [←tree]
    exact (terminal (all.reached seen live) empty).1
  refine ⟨fun t cap profile d read _ => count t cap profile d read,
    fun t cap profile d read _ => count t cap profile d read,InTree.live ?_⟩
  intro w q seen clean done i b get nonempty
  obtain ⟨_,empty⟩ := done
  obtain ⟨j,mem,path⟩ :=
    (terminal (all.reached seen clean.2) empty).2 clean i b get nonempty
  cases List.mem_singleton.mp mem
  exact path

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

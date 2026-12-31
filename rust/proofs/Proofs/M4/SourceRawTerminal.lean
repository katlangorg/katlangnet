import Proofs.M4.JournalTrace
import Proofs.M4.SourceRawPaths

/-! A recovered document can have errors and still supply a root. In
that case the parser has also drained the stack. Only the converse
reachability argument for discarded expressions needs a clean reader. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom

theorem at_exit {t : Slice U16} {cap profile d b}
    (read : parser.parse t cap profile = .ok d) (hit : d.root = some b) :
    b = 0#usize ∧ ∃ w : Driver.SourceFile, ∃ q,
      w.text = t ∧ w.profile = profile ∧ w.cap = cap ∧ Reached w q ∧
      q.input.stopped = false ∧ (∃ s, katlang_kernel.parser.Stack.pop q.stack = .ok (none,s)) ∧ q.tree = d.tree ∧
      (d.diagnostics.errors.val = 0 → Journal.Clean (Journal.stamp q.input)) := by
  have le : t.val.length ≤ 2097152 := by
    by_contra large
    obtain ⟨_,_,get,lex,_⟩ := Lex.tokenize t cap
    simp [Lex.Document,large] at lex
    obtain ⟨empty,_,_⟩ := lex
    simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
    subst d
    contradiction
  obtain ⟨s,m,ds,start,boot⟩ := Grammar.beginFile le cap profile
  let w : Driver.SourceFile := ⟨t,cap,profile,s,m,ds,start⟩
  have complete := boot.symm.trans read
  have call := complete
  rw [Parser.complete] at call
  obtain ⟨z,drive,rest⟩ := returned call
  have running : z.input.stopped = false := by
    apply Bool.eq_false_iff.mpr
    intro stopped
    simp [stopped,core.option.Option.is_some] at rest
    subst d
    contradiction
  have zero : b = 0#usize := by
    obtain ⟨_,_,rest⟩ := returned rest
    obtain ⟨⟨_,h⟩,_,rest⟩ := returned rest
    cases h <;> simp [core.option.Option.is_some] at rest <;> subst d <;> simp at hit
    exact hit.symm
  obtain ⟨q,seen,terminal,tree,eq⟩ := Journal.final_state w drive
  have live : q.input.stopped = false :=
    (congrArg Journal.Stamp.stopped eq).trans running
  refine ⟨zero,w,q,rfl,rfl,rfl,seen,live,terminal.resolve_left (by simp [live]),
    tree.trans (arena drive complete).symm,?_⟩
  intro clean
  rw [eq]
  exact (Journal.finished drive complete (by simp [hit]) clean).2

def InTree : Prop :=
  ∀ (w : Driver.SourceFile) q, Reached w q → Journal.Clean (Journal.stamp q.input) →
    (∃ s, katlang_kernel.parser.Stack.pop q.stack = .ok (none,s)) →
      ∀ (i : raw.Body) x, q.tree.bodies.val[i.val]? = some x → x.declarations.val ≠ [] →
        Contains q.tree i (.body 0#usize)

theorem InTree.live (all : InTree) : LiveDeclarations := by
  intro t cap profile d read clean i x get declared
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (clean_root read clean)
  obtain ⟨rfl,w,q,_,_,_,seen,_,empty,tree,ok⟩ := at_exit read hit
  apply (Contains.at_root hit).mp
  rw [←tree] at get ⊢
  exact all w q seen (ok clean) empty i x get declared

end RustM4.SourceAdmission.SourceBranches

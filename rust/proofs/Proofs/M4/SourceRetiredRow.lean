import Proofs.M4.SourceFrontierOperator
import Proofs.M4.SourceFrontierTables

/-! The parser still builds a selection after it reports the retired
colon. The selector is in the register and the receiver is the first
pending root. The selector goes alone into a new list, and the new
expression takes over both roots. Earlier lists keep their items, so
every stored record keeps its children. The reader is never clean
after this step. The result rests on a reader that has not stopped,
which rules out a chain that is too deep. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches.Expansion

namespace SourceRetiredRow

open RustM3

variable {a b t : raw.Tree} {p q : Parser} {n : raw.Node} {xs : List Job}

/-- The new list comes last and holds the selector alone. The earlier
lists and the other tables stay the same. -/
private theorem single {i : raw.Bundle} (make : raw.Tree.bundle a = .ok (i,b))
    (add : raw.Tree.put b i n = .ok t) :
    t = {a with bundles := t.bundles} ∧ a.bundles.val <+: t.bundles.val ∧
      SourceFormJobs.rows t i = [.row n] := by
  rw [raw.Tree.bundle] at make
  obtain ⟨v,push,make⟩ := returned make
  cases Result.ok_injective make
  have table := Host.pushedAny push
  have room : (alloc.vec.Vec.new raw.Node).val.length < Usize.max :=
    lt_of_lt_of_le (by decide) Driver.platform
  cases Result.ok_injective (add.symm.trans (Arena.put (by simp [table]) n room))
  have lists : (write v (alloc.vec.Vec.len a.bundles) (Arena.snoc _ n room)).val =
      a.bundles.val ++ [Arena.snoc _ n room] := by simp [write_val,table]
  refine ⟨rfl,⟨_,lists.symm⟩,?_⟩
  rw [SourceFormJobs.rows,lists]
  simp [Arena.list]

/-- Lists added at the end leave the pending roots as they were. -/
private theorem grown (prior : Frontier a xs) (ok : Configured.Absent.Indices a)
    (frame : t = {a with bundles := t.bundles}) (lists : a.bundles.val <+: t.bundles.val) :
    Frontier t xs := by
  obtain ⟨rs,source,bal,once⟩ := prior
  have keep := Original.extensions (t := t) ok (by rw [frame]) lists (by rw [frame]) (by rw [frame])
  exact ⟨rs,fun r mem => keep r (source r mem),bal,once⟩

/-- Completing a chain, or refusing one that is too deep, changes only
the reader, the register and the node table. -/
private theorem kept {form left depth op}
    (run : expression.Parser.chained p form left depth op = .ok q) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧
      q.tree = {p.tree with nodes := q.tree.nodes} := by
  rw [expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  rw [expression.Parser.yield_node,raw.Tree.emit,raw.Tree.push_expr] at run
  obtain ⟨_,write,run⟩ := returned run
  obtain ⟨_,_,write⟩ := returned write
  cases Result.ok_injective write
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl⟩

end SourceRetiredRow

open SourceRetiredRow

/-- Recovery from a retired colon replaces the selector in the register
and the receiver below it by the selection they form. The pending
actions, the declaration tables, the groups, the links and all earlier
lists stay as they were. -/
theorem source_retired_row {p q : Parser} {n : raw.Node} {pos : layout.Index} {xs : List Job}
    (prior : ResultRoot p (.row n :: xs))
    (ok : Configured.Absent.Indices p.tree)
    (call : expression.Parser.retired p n pos = .ok q)
    (live : q.input.stopped = false) :
    q.stack = p.stack ∧ q.declarations.tables = p.declarations.tables ∧
    q.tree.groups = p.tree.groups ∧ q.tree.links = p.tree.links ∧
    p.tree.bundles.val <+: q.tree.bundles.val ∧ ResultRoot q xs := by
  rw [expression.Parser.retired] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,last,call⟩ := returned call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨t,add,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,hit,old⟩ := prior
  cases Option.some.inj (hit.symm.trans (ParserRoom.Uses.Expr.last_result last))
  obtain ⟨frame,lists,item⟩ := single make add
  obtain ⟨stack,declared,same⟩ := kept call
  refine ⟨stack,by rw [declared],by rw [same,frame],by rw [same,frame],by rw [same];exact lists,
    Frontier.chained ?_ call live⟩
  change Frontier t (.row n :: SourceFormJobs.rows t _ ++ xs)
  rw [item]
  exact (grown old ok frame lists).permute (.swap _ _ _)

end RustM4.SourceAdmission

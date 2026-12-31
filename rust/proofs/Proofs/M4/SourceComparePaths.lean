import Proofs.M4.SourceFormJobs
import Proofs.M4.UseTerms

/-! One step of a comparison chain. The right operand goes into the link
list before the chain has a node, so a suspended chain already requests
every operand it has read. A misplaced spread is stripped before its
operand is stored. What the spread could reach, the operand can reach. -/

namespace RustM4.SourceAdmission
open Aeneas.Std katlang_kernel RustM3 SourceImage.Discovery SourceFormJobs

namespace SourceComparePaths

open ParserRoom Access.Root

variable {p q : parser.Parser} {a b : raw.Tree} {k : raw.Chain} {n m : raw.Node}

/-- A spread and its operand agree on `P`. Having a path to a given body is
such a property, because a spread requests its operand and nothing else. -/
private def Transparent (a : raw.Tree) (P : raw.Node → Prop) : Prop :=
  ∀ (k : raw.Node) e j marker, a.nodes.val[k.val]? = some e →
    e.form = .Spread j marker → (P k ↔ P j)

private theorem strip (p : parser.Parser) {P : raw.Node → Prop} (same : Transparent p.tree P) :
    ∀ n, Returns (fun m => P m ↔ P n) (parser.expression.Parser.strip_spreads p n) := by
  unfold parser.expression.Parser.strip_spreads
  apply parser.expression.Parser.strip_spreads_loop.fixpoint_induct p
    (motive := fun loop => ∀ n, Returns (fun m => P m ↔ P n) (loop n))
  · frame_admissible
  intro loop ih n m run
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Spread => exact (ih _ _ run).trans (same _ _ _ _ (Blocks.read_node get) form).symm
  all_goals cases Result.ok_injective run;exact Iff.rfl

/-- Reporting a misplaced spread changes only the reader. -/
private theorem operand {issue} (run : parser.expression.Parser.operand p n issue = .ok (m,q)) :
    ∃ r, q = {p with input := r} ∧ ∀ P, Transparent p.tree P → (P m ↔ P n) := by
  rw [parser.expression.Parser.operand] at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Spread =>
    obtain ⟨r,_,run⟩ := returned run
    obtain ⟨_,peel,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨r,rfl,fun P same => (strip {p with input := r} same _ _ peel).trans
      (same _ _ _ _ (Blocks.read_node get) form).symm⟩
  all_goals cases Result.ok_injective run;exact ⟨_,rfl,fun _ _ => Iff.rfl⟩

/-- A fresh chain is an empty list at the end of the table. -/
private theorem opened (run : raw.Tree.chain a = .ok (k,b)) :
    ∃ v, b = {a with links := v} ∧ k.val = a.links.val.length ∧
      (∀ i, i ≠ k.val → v.val[i]? = a.links.val[i]?) ∧
      ∀ lead, uses b (.Comparison lead k) = [Job.row lead] := by
  rw [raw.Tree.chain] at run
  obtain ⟨v,push,run⟩ := returned run
  cases Result.ok_injective run
  have table := Host.pushedAny push
  refine ⟨v,rfl,rfl,?_,?_⟩
  · intro i other
    rw [table]
    rcases Nat.lt_or_gt_of_ne other with low | high
    · exact List.getElem?_append_left low
    rw [List.getElem?_eq_none (Nat.le_of_lt high),List.getElem?_eq_none]
    rw [List.length_append,List.length_singleton]
    exact high
  intro lead
  have hit : v.val[a.links.val.length]? = some (alloc.vec.Vec.new raw.Link) := by
    rw [table,List.getElem?_concat_length]
  simp [uses,hit,alloc.vec.Vec.new]

/-- A returned call proves that the edited list exists. -/
private theorem linked {op} (run : raw.Tree.link a k op n = .ok b) :
    ∃ v, b = {a with links := v} ∧ (∀ i, i ≠ k.val → v.val[i]? = a.links.val[i]?) ∧
      ∀ lead, uses b (.Comparison lead k) = uses a (.Comparison lead k) ++ [Job.row n] := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec raw.Link)) a.links.slice k =
      .ok (a.links.val[k.val]?,a.links.slice.set_opt k) := RustM3.update _ _
  simp only [raw.Tree.link,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at run
  cases hit : a.links.val[k.val]? with
  | none => simp [hit] at run
  | some old =>
    rw [hit] at run
    obtain ⟨new,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨write a.links k new,rfl,?_,?_⟩
    · intro i other
      rw [write_val,List.getElem?_set_ne other.symm]
    intro lead
    have now : (write a.links k new).val[k.val]? = some new := by
      rw [write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose]
    change uses {a with links := write a.links k new} _ = _
    simp [uses,now,hit,Host.pushedAny push]

private theorem scheduled {step} {xs : List parser.Action}
    (run : parser.Parser.expression p step = .ok q) (stack : Machine.Pending p.stack xs) :
    ∃ s, q = {p with stack := s} ∧ Machine.Pending s (.Expr step :: xs) := by
  rw [parser.Parser.expression] at run
  obtain ⟨s,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨s,rfl,Targets.pushed stack push⟩

/-- Either the chain limit stops the reader or one node is appended. -/
private theorem completed {form left depth pos}
    (run : parser.expression.Parser.chained p form left depth pos = .ok q) :
    (∃ r, q = {p with input := r} ∧ ¬Journal.Clean (Journal.stamp r)) ∨
      ∃ n v e, q = {p with tree := {p.tree with nodes := v}, result := some n} ∧
        n.val = p.tree.nodes.val.length ∧ v.val = p.tree.nodes.val ++ [e] ∧ e.form = form := by
  rw [parser.expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,stop,run⟩ := returned run
    rw [reader.Reader.reject_chain] at stop
    obtain ⟨_,_,stop⟩ := returned stop
    cases Result.ok_injective stop
    cases Result.ok_injective run
    exact .inl ⟨_,rfl,fun clean => Bool.noConfusion (show true = false from clean.2)⟩
  obtain ⟨_,_,run⟩ := returned run
  rw [parser.expression.Parser.yield_node] at run
  obtain ⟨⟨n,_⟩,emit,run⟩ := returned run
  cases Result.ok_injective run
  rw [raw.Tree.emit,raw.Tree.push_expr] at emit
  obtain ⟨v,push,emit⟩ := returned emit
  cases Result.ok_injective emit
  exact .inr ⟨_,v,_,rfl,rfl,Host.pushedAny push,rfl⟩

end SourceComparePaths

open SourceComparePaths

/-- The right operand joins the link list of its chain, and no other link
list changes. Then the chain waits for one more operand, becomes a node or
is refused as too deep. A refused chain leaves the old register in place,
and its input is not clean. -/
theorem source_compare_paths {p q : parser.Parser} {first : raw.Node} {chain : Option raw.Chain}
    {prev : Usize} {op : layout.Index} {xs : List parser.Action}
    (call : parser.expression.Parser.comparison p first chain prev op = .ok q)
    (stack : Machine.Pending p.stack xs) :
    ∃ (last lhs rhs : raw.Node) (key : raw.Chain),
      p.result = some last ∧
      (∀ P : raw.Node → Prop, (∀ (k : raw.Node) e j marker,
          p.tree.nodes.val[k.val]? = some e → e.form = .Spread j marker → (P k ↔ P j)) →
        (P lhs ↔ P first) ∧ (P rhs ↔ P last)) ∧
      q.tree = {p.tree with nodes := q.tree.nodes, links := q.tree.links} ∧
      (∀ k : Nat, k ≠ key.val → q.tree.links.val[k]? = p.tree.links.val[k]?) ∧
      (match chain with
       | none => key.val = p.tree.links.val.length
       | some c => key = c ∧ lhs = first) ∧
      uses q.tree (.Comparison lhs key) =
        (match chain with
         | none => [Job.row lhs]
         | some c => uses p.tree (.Comparison first c)) ++ [Job.row rhs] ∧
      ((q.tree.nodes = p.tree.nodes ∧ q.result = p.result ∧
        ∃ (d : Usize) (atOp : layout.Index), Machine.Pending q.stack
          (.Expr (.Expression 6#usize) :: .Expr (.Compare lhs (some key) d atOp) :: xs)) ∨
       (q.stack = p.stack ∧
         ((q.tree.nodes = p.tree.nodes ∧ q.result = p.result ∧
            ¬ParserRoom.Journal.Clean (ParserRoom.Journal.stamp q.input)) ∨
          ∃ (n : raw.Node) (e : raw.Expr), q.result = some n ∧ n.val = p.tree.nodes.val.length ∧
            q.tree.nodes.val = p.tree.nodes.val ++ [e] ∧ e.form = .Comparison lhs key))) := by
  rw [parser.expression.Parser.comparison.eq_def] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨r,a,numbers,declarations,s,o,lhs,key,depth⟩,create,call⟩ := returned call
  obtain ⟨u,rfl,rfl,rfl,lead,others,place,before⟩ : ∃ u, a = {p.tree with links := u} ∧
      s = p.stack ∧ o = p.result ∧ (∀ P, Transparent p.tree P → (P lhs ↔ P first)) ∧
      (∀ k : Nat, k ≠ key.val → u.val[k]? = p.tree.links.val[k]?) ∧
      chain.elim (key.val = p.tree.links.val.length) (fun c => key = c ∧ lhs = first) ∧
      uses a (.Comparison lhs key) =
        chain.elim [Job.row lhs] (fun c => uses p.tree (.Comparison first c)) := by
    cases chain with
    | some c =>
      cases Result.ok_injective create
      exact ⟨_,rfl,rfl,rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,⟨rfl,rfl⟩,rfl⟩
    | none =>
      obtain ⟨⟨_,_⟩,left,create⟩ := returned create
      obtain ⟨⟨_,_⟩,start,create⟩ := returned create
      obtain ⟨_,_,create⟩ := returned create
      cases Result.ok_injective create
      obtain ⟨_,rfl,same⟩ := operand left
      obtain ⟨u,rfl,size,others,alone⟩ := opened (a := p.tree) start
      exact ⟨u,rfl,rfl,rfl,same,others,size,alone _⟩
  obtain ⟨last,read,call⟩ := returned call
  obtain ⟨⟨rhs,_⟩,right,call⟩ := returned call
  obtain ⟨_,put,call⟩ := returned call
  obtain ⟨_,rfl,value⟩ := operand right
  obtain ⟨w,rfl,kept,added⟩ := linked put
  have register := ParserRoom.Uses.Expr.last_result read
  have reach : ∀ P, Transparent p.tree P → (P lhs ↔ P first) ∧ (P rhs ↔ P last) :=
    fun P same => ⟨lead P same,value P same⟩
  have rows : ∀ k : Nat, k ≠ key.val → w.val[k]? = p.tree.links.val[k]? :=
    fun k other => (kept k other).trans (others k other)
  have jobs := (added lhs).trans (congrArg (· ++ [Job.row rhs]) before)
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,save,call⟩ := returned call
      obtain ⟨_,rfl,wait⟩ := scheduled save stack
      obtain ⟨_,rfl,wait⟩ := scheduled call wait
      cases chain <;> exact ⟨last,lhs,rhs,key,register,reach,rfl,rows,place,jobs,
        .inl ⟨rfl,rfl,_,_,wait⟩⟩
  all_goals
    rcases completed call with ⟨_,rfl,dirty⟩ | ⟨n,_,e,rfl,size,appended,form⟩
    · cases chain <;> exact ⟨last,lhs,rhs,key,register,reach,rfl,rows,place,jobs,
        .inr ⟨rfl,.inl ⟨rfl,rfl,dirty⟩⟩⟩
    cases chain <;> exact ⟨last,lhs,rhs,key,register,reach,rfl,rows,place,jobs,
      .inr ⟨rfl,.inr ⟨n,e,rfl,size,appended,form⟩⟩⟩

end RustM4.SourceAdmission

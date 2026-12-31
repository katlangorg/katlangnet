import Proofs.M4.SourceParserRoots
import Proofs.M4.SourceRawCarriers

/-! A prefix operator and a binary operator other than a comparison read
their last operand from the register. A left operand comes from the
action that waited for the right one. Each operator appends one node on
its operands. A spread operand is reported before it is stripped, and a
chain beyond the limit stops the reader without a new node. A clean
return has neither, so the new node holds the given operands. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceBranches.Expansion

namespace SourceOperatorPaths

open parser ParserRoom.Journal SourceBranches SourceFormJobs

variable {p q : Parser} {xs ys : List Job}

/-- Only the reader can change. Reporting a spread leaves an error or a
stopped reader, so after a clean return there was no spread and nothing
was reported. The operand then comes back as given. -/
private theorem operand {n i : raw.Node} {issue}
    (run : expression.Parser.operand p n issue = .ok (i,q)) :
    (∃ r, q = {p with input := r}) ∧
      (Clean (stamp q.input) → i = n ∧ q.input = p.input) := by
  rw [expression.Parser.operand] at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Spread =>
    obtain ⟨_,report,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨⟨_,rfl⟩,fun clean => ?_⟩
    split at report
    · rw [reader.Reader.here] at report
      obtain ⟨_,_,report⟩ := returned report
      exact (refused report clean).elim
    exact (refused report clean).elim
  all_goals cases Result.ok_injective run; exact ⟨⟨_,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

/-- An operator trades the jobs `ys` for one root. After any return the
stack, the declaration tables and all arenas but the nodes are the same.
Only a clean return promises the root. -/
private def Trades (p q : Parser) (ys xs : List Job) :=
  q.stack = p.stack ∧ q.declarations.tables = p.declarations.tables ∧
    q.tree = {p.tree with nodes := q.tree.nodes} ∧
      (Clean (stamp q.input) → ParserJobs.Covers p.tree ys →
        ∃ n, q.result = some n ∧ ParserJobs.Covers q.tree (.row n :: xs))

/-- The appended node goes to the register and takes over the jobs that
are its operands. Everything stored before it keeps its address, so
every earlier path survives. -/
private theorem yielded {form pos depth}
    (run : expression.Parser.yield_node p form pos depth = .ok q)
    (kept : Clean (stamp p.input) → ys ⊆ uses p.tree form ++ xs) : Trades p q ys xs := by
  rw [expression.Parser.yield_node,raw.Tree.emit,raw.Tree.push_expr] at run
  obtain ⟨_,write,run⟩ := returned run
  obtain ⟨v,push,write⟩ := returned write
  cases Result.ok_injective write
  cases Result.ok_injective run
  have grown := Host.pushedAny push
  have fresh : v.val[p.tree.nodes.val.length]? = some ⟨form,some pos,some pos,depth⟩ := by
    simp [grown]
  refine ⟨rfl,rfl,rfl,fun clean prior => ⟨_,rfl,fun i s get owns => ?_⟩⟩
  obtain ⟨j,mem,path⟩ := prior i s get owns
  have path : Contains {p.tree with nodes := v} i j := by
    refine Contains.transport (a := p.tree) (fun k x read => ⟨x,?_,List.Subset.refl _⟩)
      (fun _ u read => ⟨u,read,List.Subset.refl _,fun _ mem => ⟨mem,List.Subset.refl _⟩⟩) path
    change v.val[k.val]? = some x
    rwa [grown,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  rcases List.mem_append.mp (kept clean mem) with hit | rest
  · exact ⟨_,List.mem_cons_self,.operand fresh hit path⟩
  exact ⟨j,List.mem_cons_of_mem _ rest,path⟩

/-- Beyond the limit no node is written and the register stays as it
was. The reader is stopped, so no root is promised. -/
private theorem chained {form n depth pos}
    (run : expression.Parser.chained p form n depth pos = .ok q)
    (kept : Clean (stamp p.input) → ys ⊆ uses p.tree form ++ xs) : Trades p q ys xs := by
  rw [expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,stop,run⟩ := returned run
    rw [reader.Reader.reject_chain] at stop
    obtain ⟨_,_,stop⟩ := returned stop
    cases Result.ok_injective stop
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl,fun clean => Bool.noConfusion (show true = false from clean.2)⟩
  obtain ⟨_,_,run⟩ := returned run
  exact yielded run kept

end SourceOperatorPaths

open SourceOperatorPaths

/-- After a clean return every declaring scope that was reached through
an operand is reached through the new node, and all other pending jobs
keep their paths. The stack, the declaration tables and all arenas but
the nodes are the same after any return, even one that stopped the
parser. The call itself shows that the register was filled. The other
jobs are arbitrary, and both operands may be the same node. -/
theorem source_operator_paths {p q : parser.Parser} {left : Option raw.Node} {op : layout.Index}
    {xs : List Job}
    (call : (match left with
      | none => parser.expression.Parser.negate p op
      | some n => parser.expression.Parser.binary p n op) = .ok q) :
    q.stack = p.stack ∧ q.declarations.tables = p.declarations.tables ∧
      q.tree = {p.tree with nodes := q.tree.nodes} ∧
      ∃ last, p.result = some last ∧
        (ParserRoom.Journal.Clean (ParserRoom.Journal.stamp q.input) →
          ParserJobs.Covers p.tree (.row last :: (left.toList.map Job.row ++ xs)) →
          ∃ n, q.result = some n ∧ ParserJobs.Covers q.tree (.row n :: xs)) := by
  cases left with
  | none =>
    rw [parser.expression.Parser.negate] at call
    obtain ⟨last,held,call⟩ := returned call
    obtain ⟨⟨_,_⟩,read,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,rfl⟩,same⟩ := operand read
    obtain ⟨stack,tables,tree,covers⟩ := yielded (ys := .row last :: xs) (xs := xs) call
      fun clean => by cases (same clean).1; exact List.Subset.refl _
    exact ⟨stack,tables,tree,last,ParserRoom.Uses.Expr.last_result held,covers⟩
  | some left =>
    change parser.expression.Parser.binary p left op = .ok q at call
    rw [parser.expression.Parser.binary] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,u⟩,read,call⟩ := returned call
    obtain ⟨last,held,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    -- Choosing the diagnostic for a continued line leaves the parser as it is.
    obtain ⟨⟨v,_,_⟩,choice,call⟩ := returned call
    have same : v = u := by
      split at choice
      · obtain ⟨_,_,choice⟩ := returned choice
        obtain ⟨_,_,choice⟩ := returned choice
        obtain ⟨_,_,choice⟩ := returned choice
        cases Result.ok_injective choice
        rfl
      cases Result.ok_injective choice
      rfl
    subst v
    obtain ⟨⟨_,_⟩,right,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,rfl⟩,first⟩ := operand read
    obtain ⟨⟨_,rfl⟩,second⟩ := operand right
    obtain ⟨stack,tables,tree,covers⟩ :=
      chained (ys := .row last :: .row left :: xs) (xs := xs) call fun clean => by
        obtain ⟨rfl,input⟩ := second clean
        obtain ⟨rfl,_⟩ := first (input ▸ clean)
        exact (List.Perm.swap _ _ _).subset
    exact ⟨stack,tables,tree,last,ParserRoom.Uses.Expr.last_result held,covers⟩

end RustM4.SourceAdmission

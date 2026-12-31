import Proofs.M4.SourceFrontierGroup
import Proofs.M4.SourceFrontierOperator
import Proofs.M4.SourceParserRoots

/-! Closing a delimiter turns the body and the roots saved beside it
into one expression. A parenthesized argument that declares nothing
and opens nothing gives its rows to the call and is retired. Any other
argument becomes a block, the sole row of a fresh list. A call can
also return at the chain limit without an expression, but then its
reader has stopped. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceBranches.Expansion

namespace SourceFrontierClose

open RustM2 RustM3 parser SourceFormJobs SourceBranches
open Configured.Absent (Indices)

variable {a b c d : raw.Tree} {p q : Parser} {i : raw.Body} {n : raw.Node}
  {out : raw.Bundle} {xs : List Job}

/-- A chain that leaves the reader running has appended its node. -/
private theorem chained {f left depth span}
    (run : expression.Parser.chained p f left depth span = .ok q)
    (live : q.input.stopped = false) :
    q.stack = p.stack ∧ q.tree.nodes ≠ p.tree.nodes := by
  rw [expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,reject,run⟩ := returned run
    rw [reader.Reader.reject_chain] at reject
    obtain ⟨_,_,reject⟩ := returned reject
    cases Result.ok_injective reject
    cases Result.ok_injective run
    cases live
  obtain ⟨_,_,run⟩ := returned run
  rw [expression.Parser.yield_node] at run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  rw [raw.Tree.emit,raw.Tree.push_expr] at write
  obtain ⟨v,push,write⟩ := returned write
  cases Result.ok_injective write
  cases Result.ok_injective run
  refine ⟨rfl,fun same => ?_⟩
  have grown := Host.pushedAny push
  rw [show v = p.tree.nodes from same] at grown
  simp at grown

/-- Every kind of call ends in one chain. A spread receiver first
fills a new list, which leaves the nodes alone. -/
private theorem completed {s args span}
    (run : expression.Parser.complete_call p s args span = .ok q)
    (live : q.input.stopped = false) :
    q.stack = p.stack ∧ q.tree.nodes ≠ p.tree.nodes := by
  rw [expression.Parser.complete_call.eq_def] at run
  cases s with
  | Call =>
    cases args with
    | none => simp at run
    | some =>
      obtain ⟨_,_,run⟩ := returned run
      exact chained run live
  | Member =>
    obtain ⟨_,_,run⟩ := returned run
    exact chained run live
  | SpreadReceiver =>
    obtain ⟨_,make,run⟩ := returned run
    obtain ⟨u,add,run⟩ := returned run
    obtain ⟨t,copy,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have copied : t.nodes = u.nodes := by
      cases args with
      | none => cases Result.ok_injective copy; rfl
      | some => exact (ParserRoom.Blocks.extend copy).nodes
    rw [raw.Tree.bundle] at make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    obtain ⟨stack,grew⟩ := chained run live
    have kept := copied.trans (ParserRoom.Blocks.put add).nodes_eq
    exact ⟨stack,fun same => grew (same.trans kept.symm)⟩

/-- The roots saved for the call and the rows of its argument list
are exactly the operands of the new expression. -/
private theorem supplied {s span}
    (prior : Frontier p.tree (rows p.tree out ++ (arguments a s none ++ xs)))
    (ok : Indices p.tree) (low : out.val < p.tree.bundles.val.length)
    (run : expression.Parser.complete_call p s (some out) span = .ok q)
    (live : q.input.stopped = false) : q.stack = p.stack ∧ ResultRoot q xs := by
  obtain ⟨stack,grew⟩ := completed run live
  have joined : arguments p.tree s (some out) = arguments a s none ++ rows p.tree out := by
    cases s <;> rfl
  have front : Frontier p.tree (arguments p.tree s (some out) ++ xs) := by
    rw [joined,List.append_assoc]
    exact prior.permute (List.perm_append_comm_assoc _ _ _)
  rcases front.call ok (by rintro _ ⟨⟩; exact low) run with ⟨_,same,_⟩ | root
  · exact (grew same).elim
  exact ⟨stack,root⟩

/-- A body with no declarations and no open rows is retired. Only its
output rows remain, repeated rows included. -/
private theorem released {s : raw.Scope} (prior : Frontier a (.body i :: xs))
    (read : raw.Tree.scope a i = .ok s) (clear : raw.Tree.declares a i = .ok false) :
    Frontier a (rows a s.output ++ xs) := by
  have body := prior.release (.scope (Projection.scope read))
  rw [raw.Tree.declares,read,bind_ok] at clear
  obtain ⟨_,test,clear⟩ := returned clear
  cases Result.ok_injective test
  split at clear
  case isFalse => cases Result.ok_injective clear
  case isTrue empty =>
    obtain ⟨_,size,zero⟩ := returned clear
    obtain ⟨_,get,blank⟩ := Projection.empty size (by simpa using zero)
    have bare : s.declarations.val = [] := List.length_eq_zero_iff.mp (of_decide_eq_true empty)
    have opened : rows a s.opens = [] := by simp [SourceFormJobs.rows,get,blank]
    simpa only [source_rows,opened,bare,declared,List.nil_append,List.flatMap_nil,
      List.map_nil,List.append_nil] using body

/-- A new list with one row leaves the earlier lists and the other
tables as they were. -/
private theorem singleton (make : raw.Tree.bundle a = .ok (out,b))
    (add : raw.Tree.put b out n = .ok c) :
    ∃ (w : Vec (Vec raw.Node)) (u : Vec raw.Node), c = {a with bundles := w} ∧
      out.val = a.bundles.val.length ∧ w.val = a.bundles.val ++ [u] ∧ u.val = [n] := by
  rw [raw.Tree.bundle] at make
  obtain ⟨v,push,make⟩ := returned make
  cases Result.ok_injective make
  have table := Host.pushedAny push
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Vec raw.Node)) v.slice (alloc.vec.Vec.len a.bundles) =
      .ok (v.val[(alloc.vec.Vec.len a.bundles).val]?,
        v.slice.set_opt (alloc.vec.Vec.len a.bundles)) := RustM3.update _ _
  have hit : v.val[(alloc.vec.Vec.len a.bundles).val]? = some (alloc.vec.Vec.new _) := by
    simp [table]
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair,
    hit] at add
  obtain ⟨u,one,add⟩ := returned add
  cases Result.ok_injective add
  exact ⟨write v _ u,u,rfl,rfl,by simp [write_val,table],Host.pushedAny one⟩

/-- A body passed as a block is the sole row of a new list. Both new
addresses are in range, a list of length one is within the bound on
widths, and every earlier address keeps its contents. -/
private theorem wrapped {span depth} (prior : Frontier a (.body i :: xs)) (ok : Indices a)
    (node : raw.Tree.emit a (.Block i) span depth = .ok (n,b))
    (make : raw.Tree.bundle b = .ok (out,c)) (add : raw.Tree.put c out n = .ok d) :
    Frontier d (rows d out ++ xs) ∧ Indices d ∧ out.val < d.bundles.val.length := by
  rw [raw.Tree.emit,raw.Tree.push_expr] at node
  obtain ⟨v,push,node⟩ := returned node
  cases Result.ok_injective node
  obtain ⟨w,u,rfl,place,lists,sole⟩ := singleton make add
  have nodes := Host.pushedAny push
  have grow : ParserRoom.Extent.Growth a {a with nodes := v, bundles := w} :=
    ⟨by simp [nodes],by simp [lists],le_rfl⟩
  refine ⟨?_,⟨?_,?_,?_,ok.chain⟩,by simp [place,lists]⟩
  · have one : rows {a with nodes := v, bundles := w} out =
        [.row (alloc.vec.Vec.len a.nodes)] := by
      simp [SourceFormJobs.rows,place,lists,sole]
    rw [one]
    exact Frontier.expression (a := a) (e := ⟨.Block i,span,span,depth⟩) prior (by simp)
      (by simp [nodes]) (Original.extensions ok rfl ⟨_,lists.symm⟩ ⟨_,nodes.symm⟩
        (List.prefix_refl _))
  · exact fun s mem => ⟨(ok.rows s mem).1.trans_le grow.bundles,
      (ok.rows s mem).2.trans_le grow.bundles⟩
  · intro e mem
    rcases List.mem_append.mp (nodes ▸ mem) with old | new
    · exact grow.indexed (ok.terms e old)
    cases List.mem_singleton.mp new
    exact trivial
  intro ys mem
  rcases List.mem_append.mp (lists ▸ mem) with old | new
  · exact ok.width ys old
  cases List.mem_singleton.mp new
  have wide := Driver.platform
  rw [sole,List.length_singleton]
  omega

end SourceFrontierClose

open SourceFrontierClose

/-- A closed delimiter keeps the pending actions and leaves one live
expression in place of the body and the roots saved with it. The other
roots keep their use counts. The input may have been recovered, and the
arguments may repeat a row or follow a spread receiver. A reader that
stopped is excluded, because its last call can lack a node. -/
theorem source_frontier_close {p q : parser.Parser} {how : parser.expression.Delimited}
    {i : raw.Body} {start : layout.Index} {xs : List Job}
    (call : parser.expression.Parser.close_body p how i start = .ok q)
    (live : q.input.stopped = false)
    (ok : Configured.Absent.Indices p.tree)
    (prior : Frontier p.tree (.body i :: (ParserJobs.delimited p.tree how ++ xs))) :
    q.stack = p.stack ∧ ResultRoot q xs := by
  rw [parser.expression.Parser.close_body] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨r,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases how with
  | Group =>
    obtain ⟨⟨n,_⟩,group,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,n,rfl,prior.group group⟩
  | Block =>
    refine ⟨?_,Frontier.yielded (p := {p with input := r}) (f := .Block i) prior call⟩
    rw [parser.expression.Parser.yield_node] at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  | Arguments s =>
    obtain ⟨owns,declares,call⟩ := returned call
    cases owns with
    | true =>
      obtain ⟨⟨t,_⟩,prepare,call⟩ := returned call
      obtain ⟨⟨_,_⟩,node,prepare⟩ := returned prepare
      obtain ⟨⟨_,_⟩,make,prepare⟩ := returned prepare
      obtain ⟨_,add,prepare⟩ := returned prepare
      cases Result.ok_injective prepare
      obtain ⟨front,valid,low⟩ := wrapped prior ok node make add
      exact supplied (p := {p with input := r, tree := t}) front valid low call live
    | false =>
      obtain ⟨_,prepare,call⟩ := returned call
      obtain ⟨_,read,prepare⟩ := returned prepare
      cases Result.ok_injective prepare
      exact supplied (p := {p with input := r}) (released prior read declares) ok
        (ok.rows _ (List.mem_of_getElem? (RustM3.Projection.scope read))).2 call live
  | Trailing s =>
    obtain ⟨⟨_,_⟩,node,call⟩ := returned call
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    obtain ⟨t,add,call⟩ := returned call
    obtain ⟨front,valid,low⟩ := wrapped prior ok node make add
    exact supplied (p := {p with input := r, tree := t}) front valid low call live

end RustM4.SourceAdmission

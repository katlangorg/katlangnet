import Proofs.M4.SourceFrontierCall
import Proofs.M4.SourceRawCarriers

/-! A dotted name without an argument list ends in one new expression.
A member has its receiver as the only operand and stores the fallback
beside it. A spread receiver becomes the sole row of a new list that is
passed to the fallback. New lists and expressions follow the stored
ones, so every earlier path stays. A chain at its limit also returns,
but it stops the reader. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceBranches
open SourceBranches.Expansion

namespace SourceDotResult

variable {a t : raw.Tree} {p q : Parser} {i : raw.Body} {n : raw.Node} {j : Job}

/-- A chain that leaves the reader running has added its expression.
The register alone could not tell, because it may hold an older one. -/
private theorem chained {form left depth span}
    (run : expression.Parser.chained p form left depth span = .ok q)
    (live : q.input.stopped = false) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧ q.tree.nodes ≠ p.tree.nodes := by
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
  refine ⟨rfl,rfl,fun same => ?_⟩
  have grown := Host.pushedAny push
  rw [show v = p.tree.nodes from same] at grown
  simp at grown

/-- An ordinary call cannot finish without its argument list. The list
made for a spread receiver leaves the expressions alone. -/
private theorem completed {s span}
    (run : expression.Parser.complete_call p s none span = .ok q)
    (live : q.input.stopped = false) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧ q.tree.nodes ≠ p.tree.nodes := by
  rw [expression.Parser.complete_call.eq_def] at run
  cases s with
  | Call => simp at run
  | Member =>
    obtain ⟨_,_,run⟩ := returned run
    exact chained run live
  | SpreadReceiver =>
    obtain ⟨_,make,run⟩ := returned run
    rw [raw.Tree.bundle] at make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    obtain ⟨u,add,run⟩ := returned run
    obtain ⟨_,copy,run⟩ := returned run
    cases Result.ok_injective copy
    obtain ⟨_,_,run⟩ := returned run
    have kept : u.nodes = p.tree.nodes := (ParserRoom.Blocks.put add).nodes_eq
    rw [←kept]
    exact chained (p := {p with tree := u}) run live

/-- The record of an expression lists the operands stored at its address. -/
private theorem operands {js : List Job} (old : Original t ⟨.row n,js,0⟩) :
    ∃ e, t.nodes.val[n.val]? = some e ∧ js ⊆ SourceFormJobs.uses t e.form := by
  cases old with
  | row get => exact ⟨_,get,List.Subset.refl _⟩

/-- Stored expressions and scopes name only lists that already exist.
A list added later therefore changes none of their edges. -/
private theorem carried (ok : Configured.Absent.Indices a)
    (frame : t = {a with bundles := t.bundles, nodes := t.nodes})
    (lists : a.bundles.val <+: t.bundles.val) (nodes : a.nodes.val <+: t.nodes.val)
    (old : Contains a i j) : Contains t i j := by
  have bodies : t.bodies = a.bodies := by rw [frame]
  have groups : t.groups = a.groups := by rw [frame]
  refine old.transport (fun k e get => ?_) (fun k u get => ?_)
  · exact operands (Original.extensions ok (by rw [frame]) lists nodes (by rw [bodies]) _
      (.row get))
  obtain ⟨opened,closed⟩ := ok.rows _ (List.mem_of_getElem? get)
  refine ⟨u,by rwa [bodies],?_,fun d mem => ⟨mem,?_⟩⟩
  · rw [source_rows,source_rows,stored_rows lists opened,stored_rows lists closed]
  cases d <;> simp [SourceDeclaredJobs.destinations,groups]

end SourceDotResult

open SourceDotResult in
/-- A live return keeps the pending actions and the declaration tables.
The result replaces the saved operands as one root, and it reaches
every body that one of them reached. The journal may already hold
errors. Only a stopped reader is excluded. -/
theorem source_dot_result {p q : Parser} {s : expression.Supply} {span : source.Span}
    {xs : List Job} (prior : Frontier p.tree (arguments p.tree s none ++ xs))
    (ok : Configured.Absent.Indices p.tree)
    (call : expression.Parser.complete_call p s none span = .ok q)
    (live : q.input.stopped = false) :
    q.stack = p.stack ∧ q.declarations = p.declarations ∧
    q.tree = {p.tree with bundles := q.tree.bundles, nodes := q.tree.nodes} ∧
    p.tree.bundles.val <+: q.tree.bundles.val ∧ p.tree.nodes.val <+: q.tree.nodes.val ∧
    (∀ i j, Contains p.tree i j → Contains q.tree i j) ∧
    ∃ k, q.result = some k ∧ Frontier q.tree (.row k :: xs) ∧
      ∀ i, ∀ j ∈ arguments p.tree s none, Contains p.tree i j → Contains q.tree i (.row k) := by
  obtain ⟨stack,tables,grew⟩ := completed call live
  obtain ⟨frame,lists,made⟩ := source_call_paths call (by simp)
  obtain ⟨n,e,out,addr,added,jobs⟩ := made.resolve_left fun h => grew h.2.1
  obtain ⟨_,again,root⟩ := (prior.call ok (by simp) call).resolve_left fun h => grew h.2.1
  cases Option.some.inj (out.symm.trans again)
  have nodes : p.tree.nodes.val <+: q.tree.nodes.val := ⟨_,added.symm⟩
  have read : q.tree.nodes.val[n.val]? = some e := by simp [addr,added]
  refine ⟨stack,tables,frame,lists,nodes,fun _ _ => carried ok frame lists nodes,n,out,root,
    fun _ _ mem old => .operand read ?_ (carried ok frame lists nodes old)⟩
  rw [jobs]
  cases s <;> exact mem

end RustM4.SourceAdmission

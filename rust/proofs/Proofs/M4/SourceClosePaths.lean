import Proofs.M4.SourceParserRoots
import Proofs.M4.SourceRawCarriers
import Proofs.M4.SourceGroupPaths

/-! Closing a delimiter trades a scope, and the saved operands of a
call, for one new expression. The arena only grows, so all other
paths stay as they were. Each traded job is an operand of the new
expression, at most with a block in between. A scope without
declarations and opens can drop out. It declares nothing itself, so
its output rows have all of its paths. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs
open SourceBranches SourceBranches.Expansion

namespace SourceClosePaths

open RustM3
open Configured.Absent (Indices)
open ParserRoom.Journal (Clean stamp)
open parser.expression (Supply)

variable {a b c t : raw.Tree} {p q : parser.Parser} {d i : raw.Body} {n : raw.Node}
  {out : raw.Bundle} {j : Job} {s : Supply} {span : source.Span}

/-- New lists and expressions follow the stored ones. The rest of the
arena is the same. -/
private structure Grown (a t : raw.Tree) : Prop where
  frame : t = {a with bundles := t.bundles, nodes := t.nodes}
  lists : a.bundles.val <+: t.bundles.val
  nodes : a.nodes.val <+: t.nodes.val

namespace Grown

private theorem trans (ab : Grown a b) (bc : Grown b c) : Grown a c :=
  ⟨by rw [bc.frame,ab.frame],ab.lists.trans bc.lists,ab.nodes.trans bc.nodes⟩

private theorem bodies (more : Grown a t) : t.bodies = a.bodies := by rw [more.frame]

private theorem node {x : raw.Expr} (more : Grown a t) (get : a.nodes.val[n.val]? = some x) :
    t.nodes.val[n.val]? = some x := by
  obtain ⟨_,same⟩ := more.nodes
  rw [←same,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get]

private theorem row {js : List Job} (old : Original t ⟨.row n,js,0⟩) :
    ∃ x, t.nodes.val[n.val]? = some x ∧ js ⊆ uses t x.form := by
  cases old with
  | row get => exact ⟨_,get,List.Subset.refl _⟩

/-- The stored edges name only lists that already exist, so no later
list can change where they lead. -/
private theorem path (more : Grown a t) (ok : Indices a) (old : Contains a d j) :
    Contains t d j := by
  refine old.transport (fun k x get => ?_) (fun k u get => ?_)
  · exact row (Original.extensions ok (by rw [more.frame]) more.lists more.nodes
      (by rw [more.bodies]) _ (.row get))
  obtain ⟨opened,closed⟩ := ok.rows _ (List.mem_of_getElem? get)
  refine ⟨u,by rwa [more.bodies],?_,fun x mem => ⟨mem,?_⟩⟩
  · rw [source_rows,source_rows,stored_rows more.lists opened,stored_rows more.lists closed]
  have groups : t.groups = a.groups := by rw [more.frame]
  cases x <;> simp [SourceDeclaredJobs.destinations,groups]

end Grown

/-- The new expression reaches every declaring scope that one of the
traded jobs reached. -/
private def Carries (a t : raw.Tree) (js : List Job) (n : raw.Node) : Prop :=
  ∀ (d : raw.Body) u, a.bodies.val[d.val]? = some u → u.declarations.val ≠ [] →
    ∀ j ∈ js, Contains a d j → Contains t d (.row n)

/-- The state after a delimiter that used up `js`. Only a clean reader
is sure to have a result. -/
private def Closed (p q : parser.Parser) (js : List Job) : Prop :=
  q.declarations = p.declarations ∧ Grown p.tree q.tree ∧
    (Clean (stamp q.input) → ∃ n, q.result = some n ∧ Carries p.tree q.tree js n)

/-- The block goes behind all earlier expressions. -/
private theorem emitted {extent : Option source.Span}
    (call : raw.Tree.emit a (.Block i) extent 0#usize = .ok (n,b)) :
    Grown a b ∧ ∃ x, b.nodes.val[n.val]? = some x ∧ x.form = .Block i := by
  rw [raw.Tree.emit,raw.Tree.push_expr] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  have nodes := Host.pushedAny push
  exact ⟨⟨rfl,List.prefix_refl _,⟨_,nodes.symm⟩⟩,
    ⟨.Block i,extent,extent,0#usize⟩,by simp [nodes],rfl⟩

/-- The argument list of a block holds the block and nothing else. -/
private theorem single (make : raw.Tree.bundle b = .ok (out,c))
    (add : raw.Tree.put c out n = .ok t) :
    Grown b t ∧ out.val < t.bundles.val.length ∧ rows t out = [.row n] := by
  rw [raw.Tree.bundle] at make
  obtain ⟨w,grow,make⟩ := returned make
  cases Result.ok_injective make
  have table := Host.pushedAny grow
  have room : (alloc.vec.Vec.new raw.Node).val.length < Usize.max := by simp; scalar_tac
  cases Result.ok_injective ((Arena.put (by simp [table]) n room).symm.trans add)
  exact ⟨⟨rfl,⟨[Arena.snoc _ n room],by simp [write_val,table]⟩,List.prefix_refl _⟩,
    by simp [write_val,table],by simp [SourceFormJobs.rows,write_val,table,Arena.list]⟩

/-- A negative answer rules out both declarations and opens. -/
private theorem bare {u : raw.Scope} (ok : Indices a) (get : a.bodies.val[i.val]? = some u)
    (clear : raw.Tree.declares a i = .ok false) :
    u.declarations.val = [] ∧ rows a u.opens = [] := by
  have read := List.getElem?_eq_getElem (ok.rows _ (List.mem_of_getElem? get)).1
  have both := Result.ok_injective
    ((Arena.declaration get ⟨_,read,rfl⟩).symm.trans clear)
  simp only [Bool.not_eq_false',Bool.and_eq_true,List.isEmpty_iff] at both
  exact ⟨both.1,by simp [SourceFormJobs.rows,read,both.2]⟩

/-- A scope without them is not the declaring one, so the path goes on
through its output. -/
private theorem through {u v : raw.Scope} (get : a.bodies.val[i.val]? = some u)
    (empty : u.declarations.val = []) (closed : rows a u.opens = [])
    (read : a.bodies.val[d.val]? = some v) (owns : v.declarations.val ≠ [])
    (old : Contains a d (.body i)) : ∃ k ∈ rows a u.output, Contains a d k := by
  refine (Contains.output get empty closed ?_).mp old
  rintro rfl
  cases Option.some.inj (read.symm.trans get)
  exact owns empty

/-- The new expression is the block, a capture of the output or a copy
of its only row. An empty group has no path to keep. -/
private theorem grouped (ok : Indices a) (call : raw.Tree.group a i span = .ok (n,t)) :
    Grown a t ∧ Carries a t [.body i] n := by
  obtain ⟨u,e,get,frame,addr,nodes,shape⟩ := source_group_paths call
  have more : Grown a t := ⟨by rw [frame],by rw [frame],⟨_,nodes.symm⟩⟩
  have stored : t.nodes.val[n.val]? = some e := by simp [addr,nodes]
  refine ⟨more,fun d v read owns j mem old => ?_⟩
  cases List.mem_singleton.mp mem
  rcases shape with block | ⟨empty,closed,shape⟩
  · exact (Contains.block stored block).mpr (more.path ok old)
  obtain ⟨k,hit,old⟩ := through get empty closed read owns old
  rcases shape with ⟨_,none⟩ | capture | ⟨m,x,sole,copy,same,_⟩
  · simp [none] at hit
  · refine .operand stored ?_ (more.path ok old)
    rw [capture]
    rwa [uses,stored_rows more.lists (ok.rows _ (List.mem_of_getElem? get)).2]
  rw [sole] at hit
  cases List.mem_singleton.mp hit
  exact (Contains.copied stored (more.node copy) same).mpr (more.path ok old)

/-- A refused chain changes only the reader. Any other chain adds its
expression. -/
private theorem chained {form left depth pos}
    (run : parser.expression.Parser.chained p form left depth pos = .ok q) :
    q.declarations = p.declarations := by
  rw [parser.expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    rfl
  obtain ⟨_,_,run⟩ := returned run
  rw [parser.expression.Parser.yield_node] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

private theorem declarations {args : raw.Bundle}
    (run : parser.expression.Parser.complete_call p s (some args) span = .ok q) :
    q.declarations = p.declarations := by
  rw [parser.expression.Parser.complete_call.eq_def] at run
  cases s with
  | Call | Member =>
    obtain ⟨_,_,run⟩ := returned run
    exact chained run
  | SpreadReceiver =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨t,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact chained (p := {p with tree := t}) run

/-- A finished call has its head and the supplied rows as operands. The
premise `inside` finds the paths of the closed scope in those rows. A
chain that is too long stops the reader. -/
private theorem supplied {args : raw.Bundle} {r : reader.Reader} (ok : Indices p.tree)
    (mid : Grown p.tree b) (low : args.val < b.bundles.val.length)
    (inside : ∀ t, Grown b t → ∀ (d : raw.Body) u, p.tree.bodies.val[d.val]? = some u →
      u.declarations.val ≠ [] → Contains p.tree d (.body i) → ∃ k ∈ rows b args, Contains t d k)
    (call : parser.expression.Parser.complete_call {p with input := r, tree := b} s (some args)
      span = .ok q) :
    Closed p q (.body i :: arguments p.tree s none) := by
  obtain ⟨frame,lists,made⟩ := source_call_paths call (by rintro _ ⟨⟩; exact low)
  refine ⟨declarations (p := {p with input := r, tree := b}) call,?_⟩
  rcases made with ⟨_,nodes,stopped⟩ | ⟨n,e,result,addr,nodes,jobs⟩
  · exact ⟨mid.trans ⟨frame,lists,by rw [nodes]⟩,fun clean => (stopped clean).elim⟩
  have more : Grown b q.tree := ⟨frame,lists,⟨_,nodes.symm⟩⟩
  have stored : q.tree.nodes.val[n.val]? = some e := by simp [addr,nodes]
  refine ⟨mid.trans more,fun _ => ⟨n,result,fun d u read owns j mem old => ?_⟩⟩
  rcases List.mem_cons.mp mem with rfl | head
  · obtain ⟨k,hit,path⟩ := inside _ more d u read owns old
    refine .operand stored ?_ path
    rw [jobs]
    exact List.mem_append_right _ hit
  refine .operand stored ?_ ((mid.trans more).path ok old)
  rw [jobs]
  cases s <;> exact List.mem_append_left _ (by simpa [arguments] using head)

/-- Here the whole scope is one argument, passed as a block. -/
private theorem boxed {extent : Option source.Span} {r : reader.Reader} (ok : Indices p.tree)
    (node : raw.Tree.emit p.tree (.Block i) extent 0#usize = .ok (n,b))
    (make : raw.Tree.bundle b = .ok (out,c)) (add : raw.Tree.put c out n = .ok t)
    (call : parser.expression.Parser.complete_call {p with input := r, tree := t} s (some out)
      span = .ok q) :
    Closed p q (.body i :: arguments p.tree s none) := by
  obtain ⟨first,_,stored,block⟩ := emitted node
  obtain ⟨second,low,sole⟩ := single make add
  have mid := first.trans second
  refine supplied ok mid low (fun _ more _ _ _ _ old => ⟨.row n,?_,?_⟩) call
  · rw [sole]
    exact List.mem_cons_self
  exact (Contains.block (more.node (second.node stored)) block).mpr ((mid.trans more).path ok old)

/-- Every kind of delimiter ends in that state. -/
private theorem closes {how : parser.expression.Delimited} {start : layout.Index}
    (ok : Indices p.tree) (call : parser.expression.Parser.close_body p how i start = .ok q) :
    Closed p q (.body i :: ParserJobs.delimited p.tree how) := by
  rw [parser.expression.Parser.close_body] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases how with
  | Group =>
    obtain ⟨⟨n,_⟩,made,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨more,carries⟩ := grouped ok made
    exact ⟨rfl,more,fun _ => ⟨n,rfl,carries⟩⟩
  | Block =>
    rw [parser.expression.Parser.yield_node] at call
    obtain ⟨⟨n,_⟩,made,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨more,_,stored,block⟩ := emitted made
    refine ⟨rfl,more,fun _ => ⟨n,rfl,fun d _ _ _ j mem old => ?_⟩⟩
    cases List.mem_singleton.mp mem
    exact (Contains.block stored block).mpr (more.path ok old)
  | Arguments =>
    obtain ⟨owns,answer,call⟩ := returned call
    cases owns
    case true =>
      obtain ⟨⟨_,_⟩,choice,call⟩ := returned call
      obtain ⟨⟨_,_⟩,node,choice⟩ := returned choice
      obtain ⟨⟨_,_⟩,make,choice⟩ := returned choice
      obtain ⟨_,add,choice⟩ := returned choice
      cases Result.ok_injective choice
      exact boxed ok node make add call
    obtain ⟨⟨_,_⟩,choice,call⟩ := returned call
    obtain ⟨u,scope,choice⟩ := returned choice
    cases Result.ok_injective choice
    have get := Projection.scope scope
    obtain ⟨empty,closed⟩ := bare ok get answer
    refine supplied ok ⟨rfl,List.prefix_refl _,List.prefix_refl _⟩
      (ok.rows _ (List.mem_of_getElem? get)).2 (fun _ more _ _ read owns old => ?_) call
    obtain ⟨k,hit,path⟩ := through get empty closed read owns old
    exact ⟨k,hit,more.path ok path⟩
  | Trailing =>
    obtain ⟨⟨_,_⟩,node,call⟩ := returned call
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    obtain ⟨_,add,call⟩ := returned call
    exact boxed ok node make add call

end SourceClosePaths

open SourceClosePaths

/-- Closing a delimiter leaves the declaration tables, the clause
groups, the comparison chains and every earlier list as they were,
even if the reader has stopped. A clean close has a result. It reaches
each scope with declarations that was reachable through the closed
scope or the saved call. All other pending jobs keep their paths. -/
theorem source_close_paths {p q : parser.Parser} {how : parser.expression.Delimited}
    {i : raw.Body} {start : layout.Index} {xs : List Job}
    (call : parser.expression.Parser.close_body p how i start = .ok q)
    (ok : Configured.Absent.Indices p.tree) :
    q.declarations.tables = p.declarations.tables ∧ q.tree.groups = p.tree.groups ∧
      q.tree.links = p.tree.links ∧ p.tree.bundles.val <+: q.tree.bundles.val ∧
      (ParserRoom.Journal.Clean (ParserRoom.Journal.stamp q.input) →
        ParserJobs.Covers p.tree (.body i :: (ParserJobs.delimited p.tree how ++ xs)) →
        ∃ n, q.result = some n ∧ ParserJobs.Covers q.tree (.row n :: xs)) := by
  obtain ⟨tables,more,made⟩ := closes ok call
  refine ⟨by rw [tables],by rw [more.frame],by rw [more.frame],more.lists,fun clean prior => ?_⟩
  obtain ⟨n,result,carries⟩ := made clean
  refine ⟨n,result,fun d u get owns => ?_⟩
  rw [more.bodies] at get
  obtain ⟨j,mem,old⟩ := prior d u get owns
  rcases List.mem_append.mp (List.cons_append ▸ mem) with traded | rest
  · exact ⟨_,List.mem_cons_self,carries d u get owns j traded old⟩
  exact ⟨j,List.mem_cons_of_mem _ rest,more.path ok old⟩

end RustM4.SourceAdmission

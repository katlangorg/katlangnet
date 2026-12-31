import Proofs.M4.SourceOpenStart
import Proofs.M4.SourceFrontierOperand

/-! A quoted target is a fresh call. Its argument is the text just
emitted, its callee is the load directive and neither has children.
The list reserved for the targets is older than the argument list. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM2 RustM3 parser ParserRoom SourceImage.Discovery
open SourceFormJobs parser.declarations

variable {a b c d t u : raw.Tree} {js : List Job}

private theorem argument {args url} (make : raw.Tree.bundle b = .ok (args,c))
    (put : raw.Tree.put c args url = .ok d) :
    ∃ w, d = {b with bundles := w} ∧ b.bundles.val <+: w.val ∧
      rows d args = [.row url] := by
  rw [raw.Tree.bundle] at make
  obtain ⟨w,add,make⟩ := returned make
  cases Result.ok_injective make
  have lists := Host.pushedAny add
  have room : (alloc.vec.Vec.new raw.Node).val.length < Usize.max := by simp; scalar_tac
  cases Result.ok_injective ((Arena.put (by simp [lists]) url room).symm.trans put)
  exact ⟨_,rfl,⟨[Arena.snoc _ url room],by simp [write_val,lists]⟩,
    by simp [SourceFormJobs.rows,write_val,lists,Arena.list]⟩

private theorem quoted_target {x bad span url args callee n}
    (ok : Configured.Absent.Indices a) (prior : Frontier a js)
    (text : raw.Tree.emit a (.Text x bad) (some span) 0#usize = .ok (url,b))
    (make : raw.Tree.bundle b = .ok (args,c)) (put : raw.Tree.put c args url = .ok d)
    (directive : raw.Tree.emit d .Load none 0#usize = .ok (callee,t))
    (call : raw.Tree.emit t (.Call callee args) (some span) 0#usize = .ok (n,u)) :
    u = {a with bundles := u.bundles,nodes := u.nodes} ∧
    a.bundles.val <+: u.bundles.val ∧ a.nodes.val <+: u.nodes.val ∧
    Frontier u (.row n :: js) := by
  rw [raw.Tree.emit,raw.Tree.push_expr] at text
  obtain ⟨v,push,text⟩ := returned text
  cases Result.ok_injective text
  have nodes := Host.pushedAny push
  obtain ⟨w,rfl,lists,one⟩ := argument make put
  let tree := {a with nodes := v,bundles := w}
  have leaf : Frontier tree (.row (alloc.vec.Vec.len a.nodes) :: js) :=
    Frontier.expression (a := a) (e := ⟨.Text x bad,some span,some span,0#usize⟩)
      prior (by simp) (by simp [tree,nodes]) (Original.extensions ok rfl
        lists ⟨_,nodes.symm⟩ (List.prefix_refl _))
  have loaded := Frontier.push (xs := .row (alloc.vec.Vec.len a.nodes) :: js)
    (e := ⟨.Load,none,none,0#usize⟩) leaf directive
  have result : Frontier u (.row n :: js) := by
    apply Frontier.push (xs := js) (e := ⟨.Call callee args,some span,some span,0#usize⟩) _ call
    rw [raw.Tree.emit,raw.Tree.push_expr] at directive
    obtain ⟨_,_,directive⟩ := returned directive
    cases Result.ok_injective directive
    change Frontier _ ((Job.row _ :: rows tree args) ++ js)
    change rows tree args = _ at one
    rw [one]
    exact loaded
  rw [raw.Tree.emit,raw.Tree.push_expr] at directive call
  obtain ⟨m,load,directive⟩ := returned directive
  cases Result.ok_injective directive
  obtain ⟨y,last,call⟩ := returned call
  cases Result.ok_injective call
  have first := Host.pushedAny load
  have second := Host.pushedAny last
  have step : a.nodes.val <+: v.val := ⟨_,nodes.symm⟩
  have next : v.val <+: m.val := ⟨_,first.symm⟩
  exact ⟨rfl,lists,(step.trans next).trans ⟨_,second.symm⟩,result⟩

theorem open_target (o : opens.OpenList) : Preserves (.Body (.Target o)) := by
  intro w p s xs q seen live pop pending root step _
  have prior := (Journal.dispatch step).clean
  obtain ⟨tables,_,push,work⟩ :=
    (source_open_frame (p := {p with stack := s}) (q := q)).2 o step
  change q.declarations = p.declarations at tables
  have more := Targets.pushed pending push
  have before : jobs p (.Body (.Target o) :: xs) = rows p.tree o.items ++ parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,List.append_assoc]
  unfold Roots at root
  rw [before] at root
  rcases work with ⟨tree,_,expr⟩ |
    ⟨stack,x,bad,span,url,a,args,b,c,callee,d,n,text,make,put,directive,call,res⟩
  · have planned := Targets.pushed more expr
    change q.tree = p.tree at tree
    refine ⟨_,planned,?_⟩
    have same : jobs q (.Expr (.Expression 0#usize) :: .Body (.More o) :: xs) =
        rows p.tree o.items ++ parked p xs := by
      simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
        Registry.key,List.append_assoc,tables,tree]
    unfold Roots
    rw [same,tree]
    refine ⟨root.1,fun clean => ?_⟩
    obtain ⟨paths,_,route⟩ := root.2 (prior clean)
    exact ⟨paths,(fun _ => rfl),(fun h => by cases h),route⟩
  have ok := reached_indices (p := p) seen
  obtain ⟨shape,lists,nodes,front⟩ := quoted_target ok root.1 text make put directive call
  have old := parked_before (q := q) seen pop pending (by rw [tables])
    (by rw [shape]) (by rw [shape]) lists
  obtain ⟨_,_,_,_,_,stored,_⟩ := Extent.Start.pop (Extent.reached seen) live pop (by simp)
  have low : o.items.val < p.tree.bundles.val.length := stored.held.2.1 _
    (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_cons_self⟩)
  have same : jobs q (.Body (.More o) :: xs) =
      .row n :: (rows p.tree o.items ++ parked p xs) := by
    rw [←old,←stored_rows lists low]
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,List.append_assoc,res]
  refine ⟨.Body (.More o) :: xs,stack.symm ▸ more,?_⟩
  unfold Roots
  rw [same]
  refine ⟨front,fun clean => ?_⟩
  obtain ⟨paths,_,route⟩ := root.2 (prior clean)
  refine ⟨?_,(fun h => by cases h),route⟩
  intro i u get full
  obtain ⟨j,mem,path⟩ := paths.extend ok shape lists nodes i u get full
  exact ⟨j,List.mem_cons_of_mem _ mem,path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

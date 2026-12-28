import Relations.M4.SourceAdmission
import Proofs.M4.HostPassage
import Proofs.M4.BudgetRoutes

/-! Eager source admission. No parent registrations are constructed. The
root call appends its own block, checks it, and returns the same graph.
The graph bounds below still have to be established by the source passes. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural RustM2 Host.Storage Completion

/-- Conditions solely on graph storage. No order, structural verdict,
diagnostic, identity assignment or successful inspection is assumed. -/
structure Storage (g : graph.Graph) : Prop where
  tables : Tables g g.bodies.val.length
  source : g.levels.val = []
  room : 2 * cells g + 2 ≤ Usize.max
  declarations : Admit.Walk.total g ≤ Usize.max
  names : g.names.words.val.length < Usize.max
  keys : ∀ a : Slice host.Access, a.val = [] → Written.Keys.Room g a

variable {g : graph.Graph} {i : graph.Node} {r : ParentGraph.Network}

private theorem active (table : Admit.Walk.Table g r) (start : .Expr i ∈ r.nodes)
    (bounds : ∀ q ∈ r.nodes, InRange g q) : Active g i r := by
  refine ⟨start,?_,table.closed⟩
  intro p mem
  refine ⟨r.children p,table.read p mem,?_⟩
  symm
  apply List.filter_eq_self.mpr
  intro e edge
  have inside := bounds _ (table.closed _ mem e edge)
  cases eq : e.part with
  | Body k =>
    rw [eq] at inside
    change k.val < g.bodies.val.length at inside
    have read := table.direct _ (List.getElem_mem (l := g.bodies.val) inside)
    simp [available,List.getElem?_eq_getElem inside,read]
  | Expr | Level | Head | Rows | Patterns => rfl

private theorem eager (store : Storage g) (table : Admit.Walk.Table g r)
    (start : .Expr i ∈ r.nodes) (acc : Slice host.Access) (blank : acc.val = [])
    (ps : Slice graph.Parent) (empty : ps.val = []) :
    ∃ v, admission.identified g acc (.Expression i) ps = .ok v ∧
      HostRules.StopTrace g (.Expr i) acc v ∧ FirstVerdict g i acc r v := by
  have encoding : Host.Encoding g.levels.val := by simp [Host.Encoding,store.source]
  have clean : Host.Clean g := by
    intro p b call
    unfold admission.provenance.invalid at call
    obtain ⟨_,read,_⟩ := returned call
    simp [graph.Graph.level,fetch,store.source] at read
  have tokens := Host.verify_clean encoding clean ps (by simp [empty])
  obtain ⟨s,read,seq⟩ := Admit.Walk.declarations table start
  obtain ⟨c,compare,choice⟩ := Written.Keys.firstConflict table (store.keys _ blank) start seq
  cases c with
  | some diff =>
    obtain ⟨loc,blame,stop⟩ := Written.Keys.refused (e := .Expression i) table start tokens read compare choice
    exact ⟨_,stop,(fun _ h => by cases h),some diff,choice,loc,blame,rfl⟩
  | none =>
    obtain ⟨xs,tour,_,_⟩ := seq.visit
    obtain ⟨clear,error⟩ := Written.Keys.noDeclaration (e := .Expression i) seq tokens read compare tour
    cases found : xs.findSome? (Admit.Walk.sameLevel g) with
    | some m =>
      obtain ⟨p,atMember,stop⟩ := error m found
      refine ⟨_,stop,(fun _ h => by cases h),none,choice,?_⟩
      intro ys path
      rw [←tour.unique path,found]
      exact ⟨p,atMember,rfl⟩
    | none =>
      have fits : 2 * g.patterns.val.length < Usize.max := by
        have size := store.room
        unfold cells at size
        omega
      obtain ⟨v,run,bounds,paid,valid⟩ := HostRules.measured_stage (e := .Expression i) table start read
        store.tables.patterns
        (fun a h => (store.tables.entries a h).2.1) fits store.names
      have noDuplicate := (Admit.Walk.unique seq tour).2.duplicate.trans found
      have trace : HostRules.StopTrace g (.Expr i) acc v := fun why hit =>
        ⟨bounds.reason why hit,s,read,compare,noDuplicate,run,paid⟩
      refine ⟨v,(clear found).trans run,trace,none,choice,?_⟩
      intro ys path
      rw [←tour.unique path,found]
      exact valid

theorem decide_block (store : Storage g) (id : graph.Instance)
    (last : i.val + 1 = g.nodes.val.length)
    (block : g.nodes.val[i.val]? = some ⟨.Block id,none,none⟩)
    (acc : Slice host.Access) (blank : acc.val = []) :
    ∃ v, admission.check_program g acc (.Expression i) = .ok (v,g) ∧
      HostRules.StopTrace g (.Expr i) acc v ∧ SourceDecision g id v := by
  obtain ⟨d,r,layout,spec,all,nodes,edges⟩ := describe store.tables
  have start : .Expr i ∈ d.nodes := by
    rw [all,within]
    change i.val < g.nodes.val.length
    omega
  by_cases ok : Below d (.Expr i) 300
  · have here : .Expr i ∈ r.nodes := by rw [nodes]; exact start
    have encoding : Host.Encoding g.levels.val := by simp [Host.Encoding,store.source]
    obtain ⟨ps,order,run⟩ := ParentGraph.public_prefix (e := .Expression i) layout start spec here ok encoding acc
    have inside {p} (hit : ParentGraph.Reached r (.Expr i) p) : InRange g p := by
      rw [←within,←all,←nodes]
      exact hit.inside spec here
    have empty : (alloc.vec.Vec.deref ps).val = [] := by
      rw [deref_val]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q mem
      have missing := inside (Host.order_member order mem)
      change q.val < g.levels.val.length at missing
      simp [store.source] at missing
    have views : Host.PrivateViews g g.bodies.val.length := by simp [Host.PrivateViews,store.source]
    have room : 2 * r.nodes.length + 2 ≤ Usize.max := by rw [nodes,all,size]; exact store.room
    obtain ⟨direct,table,atRoot,_,domain⟩ :=
      orient store.tables layout spec start nodes edges ok (by trivial) views room store.declarations
    obtain ⟨v,answer,trace,judged⟩ := eager store table atRoot acc blank _ empty
    have live := active table atRoot fun p h => inside ((domain p).mp h)
    exact ⟨v,by rw [run,answer,bind_ok],trace,i,_,d,last,block,rfl,rfl,store.source,layout,start,
      .inr ⟨ok,direct,acc,live,blank,judged⟩⟩
  obtain ⟨err,stop,first⟩ := host_refusal (e := .Expression i) layout start ok acc
  exact ⟨_,stop,(fun _ h => by cases h),i,_,d,last,block,rfl,rfl,store.source,layout,start,
    .inl ⟨ok,err,rfl,first⟩⟩

def RootTrace (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict) : Prop :=
  ∃ (i : graph.Node) (acc : Slice host.Access), i.val + 1 = g.nodes.val.length ∧
    g.nodes.val[i.val]? = some ⟨.Block id,none,none⟩ ∧ acc.val = [] ∧
    HostRules.StopTrace g (.Expr i) acc v

/-- The wrapper has exactly one new node and the empty access slice.
The decision concerns that node, even when it fails the depth limit. -/
theorem check_root (g : graph.Graph) (id : graph.Instance)
    (space : g.nodes.val.length < Usize.max)
    (storage : ∀ ns : alloc.vec.Vec graph.Expression,
      ns.val = g.nodes.val ++ [⟨.Block id,none,none⟩] → Storage {g with nodes := ns}) :
    ∃ v h, admission.check_root g id = .ok (v,h) ∧
      SourceDecision h id v ∧ RootTrace h id v := by
  obtain ⟨ns,add,eq⟩ := RustM2.push g.nodes ⟨.Block id,none,none⟩ space
  let i := alloc.vec.Vec.len g.nodes
  let h := { g with nodes := ns }
  have here : h.nodes.val[i.val]? = some ⟨.Block id,none,none⟩ := by simp [h,i,eq]
  have last : i.val + 1 = h.nodes.val.length := by simp [i,h,eq]
  let acc := Array.to_slice (Aeneas.Std.Array.empty host.Access)
  obtain ⟨v,run,trace,answer⟩ := decide_block (storage ns eq) id last here acc rfl
  refine ⟨v,h,?_,answer,i,acc,last,here,rfl,trace⟩
  unfold admission.check_root graph.Graph.expression
  simp only [add,bind_ok,lift,uncurry_apply_pair]
  exact run

end RustM4.SourceAdmission

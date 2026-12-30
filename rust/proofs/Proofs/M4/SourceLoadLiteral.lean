import Proofs.M4.ScanPush
import Proofs.M4.Transport
import Relations.M4.SourceImage

/-! Discovery records the result of classifying the arguments of the
directive at each emitted node. Keep those two reads together while the
worklist changes, including while a surrounding clause is waiting. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel modules.discover

namespace SourceLoadLiteral

open Access.Root
open Loading.ScanProof (row_frame arm_frame member_frame)

private def Emitted (g : graph.Graph) (key : graph.Name) (xs : alloc.vec.Vec Load) : Prop :=
  ∀ x ∈ xs.val, ∃ args allowed, modules.directive g key x.node = .ok (some args) ∧
    form g args allowed = .ok x.form

private def Traced (g : graph.Graph) (key : graph.Name) (s : Scan) : Prop :=
  s.directive = key ∧ Emitted g key s.sites

variable {g : graph.Graph} {key : graph.Name} {s t : Scan} {c : modules.discover.Context}

private theorem rows {r : graph.Rows} (ok : Traced g key s)
    (run : Scan.rows s g r c = .ok t) : Traced g key t := by
  unfold Scan.rows at run
  obtain ⟨_,_,run⟩ := returned run
  refine row_frame (P := Traced g key) ?_ _ _ _ run ok
  intro _ _ _ _ prior _
  exact prior

private theorem body {i : graph.Instance} (ok : Traced g key s)
    (run : Scan.body s g i c = .ok t) : Traced g key t := by
  unfold Scan.body at run
  obtain ⟨_,get,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,visit,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have beforeOpens : Traced g key x := by
    split at visit
    · rw [Scan.clauses,get,bind_ok] at visit
      refine arm_frame (P := Traced g key) _ _ ?_ _ _ _ visit ok
      intro _ _ _ _ _ prior _
      exact prior
    obtain ⟨_,_,visit⟩ := returned visit
    obtain ⟨_,outputs,properties⟩ := returned visit
    rw [Scan.properties,get,bind_ok] at properties
    refine member_frame (P := Traced g key) ?_ _ _ _ properties (rows ok outputs)
    intro _ _ _ _ _ _ _ _ prior _
    exact prior
  exact rows beforeOpens run

/-- Only the directive arm appends a site. Its node is the very handle
passed to the directive test, even if a different site has the same URL. -/
private theorem row {n : graph.Node} (ok : Traced g key s)
    (run : Scan.row s g n c = .ok t) : Traced g key t := by
  unfold Scan.row at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨o,site,run⟩ := returned run
  cases o with
  | none =>
    cases term : e.term <;> rw [term] at run
    case' Block => obtain ⟨_,_,run⟩ := returned run
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ok
  | some args =>
    obtain ⟨_,classified,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨ok.1,?_⟩
    intro x mem
    change x ∈ v.val at mem
    rw [appended push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ok.2 x old
    rw [ok.1] at site
    exact ⟨args,c.allowed,site,classified⟩

private theorem step {task : Task} (ok : Traced g key s)
    (run : Scan.step s g task = .ok t) : Traced g key t := by
  unfold Scan.step at run
  cases task with
  | Body => exact body ok run
  | Row => exact row ok run
  | Children =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨child,_,run⟩ := returned run
    cases child with
    | none => cases Result.ok_injective run; exact ok
    | some pair =>
      obtain ⟨_,_⟩ := pair
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run
        exact ok
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ok

private theorem walkSites (g : graph.Graph) (key : graph.Name) :
    ∀ x, Traced g key x → Returns (Emitted g key) (sites_loop g x) := by
  apply sites_loop.fixpoint_induct g
    (motive := fun loop => ∀ x, Traced g key x → Returns (Emitted g key) (loop x))
  · frame_admissible
  intro loop ih x ok xs run
  dsimp only at run
  obtain ⟨⟨task,w⟩,_,run⟩ := returned run
  cases task with
  | none => cases Result.ok_injective run; exact ok.2
  | some task =>
    obtain ⟨y,visit,run⟩ := returned run
    exact ih y (step (s := {x with work := w}) ok visit) xs run

private theorem directive_call {n : graph.Node} {args : graph.Rows}
    (hit : modules.directive g key n = .ok (some args)) :
    ∃ f : graph.Node, ∃ s e s' e', g.nodes.val[n.val]? = some ⟨.Call f args,s,e⟩ ∧
      g.nodes.val[f.val]? = some ⟨.Read key,s',e'⟩ := by
  unfold modules.directive at hit
  obtain ⟨⟨term,s,e⟩,get,hit⟩ := returned hit
  cases term
  case Call f xs =>
    obtain ⟨⟨callee,a,b⟩,read,hit⟩ := returned hit
    cases callee
    case Read word =>
      by_cases same : word = key
      · subst word
        simp at hit
        subst xs
        exact ⟨f,s,e,a,b,(Admit.expr_iff ..).mp get,(Admit.expr_iff ..).mp read⟩
      simp [same] at hit
    all_goals cases Result.ok_injective hit
  all_goals cases Result.ok_injective hit

private theorem static_argument {args : graph.Rows} {allowed : Bool} {url : graph.Name}
    (fixed : form g args allowed = .ok (.Static url)) :
    ∃ item : graph.Node, ∃ s e ys, g.rows.val[args.val]? = some ys ∧ ys.val = [item] ∧
      g.nodes.val[item.val]? = some ⟨.Text url false,s,e⟩ := by
  unfold form at fixed
  split at fixed
  · obtain ⟨o,one,fixed⟩ := returned fixed
    cases o with
    | none => cases Result.ok_injective fixed
    | some item =>
      obtain ⟨ys,read,sole⟩ := Transport.only_read one
      obtain ⟨⟨term,s,e⟩,get,fixed⟩ := returned fixed
      cases term
      case Text word recovered =>
        cases recovered with
        | true => cases Result.ok_injective fixed
        | false =>
          cases Result.ok_injective fixed
          exact ⟨item,s,e,ys,read,Transport.sole_read sole,(Admit.expr_iff ..).mp get⟩
      all_goals cases Result.ok_injective fixed
  cases Result.ok_injective fixed

end SourceLoadLiteral

open SourceLoadLiteral

/-- Every static site in the returned scan is a call of the given directive
at that site, with a single unrecovered text argument carrying its URL. -/
theorem source_static_call {g : graph.Graph} {key : graph.Name} {start : modules.discover.Start}
    {xs : alloc.vec.Vec modules.discover.Load}
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, ∀ url, x.form = .Static url →
      ∃ (f item : graph.Node) (args : graph.Rows), ∃ s e s' e' s'' e'' ys,
        g.nodes.val[x.node.val]? = some ⟨.Call f args,s,e⟩ ∧
        g.nodes.val[f.val]? = some ⟨.Read key,s',e'⟩ ∧
        g.rows.val[args.val]? = some ys ∧ ys.val = [item] ∧
        g.nodes.val[item.val]? = some ⟨.Text url false,s'',e''⟩ := by
  unfold sites at scan
  obtain ⟨_,_,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  have emitted := walkSites g key _ ⟨rfl,by simp [Emitted,alloc.vec.Vec.new]⟩ xs scan
  intro x mem url fixed
  obtain ⟨args,_,hit,classified⟩ := emitted x mem
  rw [fixed] at classified
  obtain ⟨f,s,e,a,b,call,read⟩ := directive_call hit
  obtain ⟨item,u,v,ys,row,one,str⟩ := static_argument classified
  exact ⟨f,item,args,s,e,a,b,u,v,ys,call,read,row,one,str⟩

end RustM4.SourceAdmission

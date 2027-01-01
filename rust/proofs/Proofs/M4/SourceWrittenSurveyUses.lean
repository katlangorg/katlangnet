import Proofs.M4.SourceWrittenSurveyTransfer

/-! Transport complete consumer paths, with the same role at every
position. An argument list can start at one after a dot receiver. Its
logical positions and the point where they stop being known agree. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel SourceFinalSurvey Roles
open SourceRecording (prefix_read children_grow)

variable {b : Analysis} {x : Run b} {n : graph.Node} {m : Inputs}
  {xs ys : List Roles.Read} {i : graph.Instance} {l : scope.Level}

namespace Bridge

private theorem slots (z : Bridge x) (id) :
    argumentsOf b.program id = argumentsOf x.picked id := by
  cases id with
  | none => rfl
  | some i =>
    by_cases low : i.val < x.picked.bodies.val.length
    · have low' := low
      rw [← z.stable.fixed.length] at low'
      have old := List.getElem?_eq_getElem low
      have now := List.getElem?_eq_getElem low'
      simp only [argumentsOf,Option.bind_some,old,now,Option.map_some,Option.getD_some]
      exact (z.tags i _ _ old now).2.symm
    have low' := low
    rw [← z.stable.fixed.length] at low'
    simp [argumentsOf,List.getElem?_eq_none (Nat.le_of_not_gt low),
      List.getElem?_eq_none (Nat.le_of_not_gt low')]

private theorem spread (z : Bridge x) (low : n.val < x.picked.nodes.val.length)
    (m term role) :
    spreads b.program (refs b) m n term role = spreads x.picked (priorRefs x) m n term role := by
  simp only [spreads,z.member_eq low]

private theorem dot (z : Bridge x) (low : n.val < x.picked.nodes.val.length)
    {r f args} (left : Present x.picked (priorRefs x) r) (right : Present x.picked (priorRefs x) f)
    (lists : ∀ i, args = some i → ∃ v, x.picked.rows.val[i.val]? = some v)
    (m term) : edge b.program (refs b) m n r f args term =
      edge x.picked (priorRefs x) m n r f args term := by
  have firstAt : first b.program (refs b) f = first x.picked (priorRefs x) f := by
    have same : invoked b.program (refs b) = invoked x.picked (priorRefs x) := by
      funext i
      simp only [invoked,z.stable.members]
    simp only [first,z.obs right.node,same]
  have dec : decisive b.program (refs b) f args = decisive x.picked (priorRefs x) f args := by
    cases args with
    | none => simp only [decisive,firstAt,z.slots,Option.any_none]
    | some i =>
      obtain ⟨v,read⟩ := lists i rfl
      simp only [decisive,firstAt,z.slots,Option.any_some,read,z.view.more.rows _ _ not_false read]
  simp only [edge,route,z.obs low,dec,extend,wide,z.member_eq left.node,z.spread left.node,
    z.slots,callee_same z.toReturned low,callee_same z.toReturned right.node]

private theorem spawned (z : Bridge x) (low : n.val < x.picked.nodes.val.length)
    {term} (links : Connected x.picked (priorRefs x) term) (m mode) :
    Connected b.program (refs b) term ∧
    spawn b.program (refs b) m n mode term = spawn x.picked (priorRefs x) m n mode term := by
  cases term
  case Call callee rows =>
    change Present _ _ callee at links
    exact ⟨z.view.after links.node,by simp only [spawn,args,callee_same z.toReturned links.node,z.slots]⟩
  case Dot r _ _ list f =>
    obtain ⟨left,right,rows⟩ := links
    refine ⟨⟨z.view.after left.node,z.view.after right.node,?_⟩,?_⟩
    · intro i hit
      obtain ⟨v,read⟩ := rows i hit
      exact ⟨v,z.view.more.rows _ _ not_false read⟩
    · have read := List.getElem?_eq_getElem left.node
      simp only [spawn,read,prefix_read z.view.more.nodes read,z.dot low left right rows]
  all_goals exact ⟨trivial,rfl⟩

private theorem path (z : Bridge x) {ts} (h : Path x.picked (priorRefs x) m ts xs) :
    Path b.program (refs b) m ts xs := by
  induction h with
  | @visit n mode _ _ _ p read links space _ ih =>
    obtain ⟨here,same⟩ := z.spawned p.node links m mode
    exact .visit (z.view.after p.node) (prefix_read z.view.more.nodes read) here space (by rw [same]; exact ih)
  | done => exact .done
  | lastChild read edges endAt _ ih =>
    exact .lastChild (prefix_read z.view.more.nodes read)
      (children_grow z.view.more (fun _ _ => not_false) edges) endAt ih
  | child read edges atI step space _ ih =>
    exact .child (prefix_read z.view.more.nodes read) (children_grow z.view.more (fun _ _ => not_false) edges)
      atI step space ih
  | lastArg rows endAt _ ih => exact .lastArg (z.view.more.rows _ _ not_false rows) endAt ih
  | arg rows atI step index read p space _ ih =>
    refine .arg (z.view.more.rows _ _ not_false rows) atI step index
      (prefix_read z.view.more.nodes read) (z.view.after p.node) space ?_
    simpa only [nextSlot,z.spread p.node] using ih

theorem uses (z : Bridge x) {a rs} (old : x.picked.bodies.val[i.val]? = some a)
    (closedAt : closed a.kind = true) (h : Uses x.picked (priorRefs x) m i l (output x.picked i) rs xs) :
    Uses b.program (refs b) m i l (output b.program i) rs xs := by
  induction h with
  | none => exact .none
  | next src p read walk _ ih =>
    obtain ⟨q,hit,_,same⟩ := z.holds _ _ src
    refine .next hit (by rw [same]; exact z.view.after p.node)
      (by rw [same]; exact prefix_read z.view.more.nodes read) ?_ ih
    rw [same]
    simpa only [row,z.count _ _ old closedAt,z.site p.node,callee_same z.toReturned p.node] using z.path walk

end Bridge

variable {g : graph.Graph} {r : Roles.References}

private theorem path_unique {ts} (one : Path g r m ts xs) (two : Path g r m ts ys) : xs = ys := by
  induction one generalizing ys with
  | done => cases two; rfl
  | visit _ read _ _ _ ih =>
    cases two with
    | visit _ found _ _ tail =>
      cases Option.some.inj (read.symm.trans found)
      rw [ih tail]
  | lastChild read edges endAt _ ih =>
    cases two with
    | lastChild _ _ _ tail => exact ih tail
    | child found listed atI =>
      cases Option.some.inj (read.symm.trans found)
      cases Option.some.inj (edges.symm.trans listed)
      cases endAt.symm.trans atI
  | child read edges atI step _ _ ih =>
    cases two with
    | lastChild found listed endAt =>
      cases Option.some.inj (read.symm.trans found)
      cases Option.some.inj (edges.symm.trans listed)
      cases endAt.symm.trans atI
    | child found listed atI' step' _ tail =>
      cases Option.some.inj (read.symm.trans found)
      cases Option.some.inj (edges.symm.trans listed)
      cases Option.some.inj (atI.symm.trans atI')
      cases UScalar.eq_of_val_eq (step.trans step'.symm)
      exact ih tail
  | lastArg rows endAt _ ih =>
    cases two with
    | lastArg _ _ tail => exact ih tail
    | arg found atI =>
      cases Option.some.inj (rows.symm.trans found)
      cases endAt.symm.trans atI
  | arg rows atI step index here _ _ _ ih =>
    cases two with
    | lastArg found endAt =>
      cases Option.some.inj (rows.symm.trans found)
      cases endAt.symm.trans atI
    | arg found atI' step' index' read _ _ tail =>
      cases Option.some.inj (rows.symm.trans found)
      cases Option.some.inj (atI.symm.trans atI')
      cases Option.some.inj (here.symm.trans read)
      cases UScalar.eq_of_val_eq (step.trans step'.symm)
      cases UScalar.eq_of_val_eq (index.trans index'.symm)
      exact ih tail

theorem uses_unique {out rs} (one : Uses g r m i l out rs xs) (two : Uses g r m i l out rs ys) :
    xs = ys := by
  induction one generalizing ys with
  | none => cases two; rfl
  | next src _ read walk _ ih =>
    cases two with
    | next hit _ found path tail =>
      cases Option.some.inj (src.symm.trans hit)
      cases Option.some.inj (read.symm.trans found)
      rw [path_unique walk path,ih tail]

end RustM4.Configured.SourceWrittenSurvey

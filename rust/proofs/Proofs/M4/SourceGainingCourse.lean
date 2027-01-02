import Proofs.M4.SourceGainingClosed
import Proofs.M4.SourceGainingPile
import Proofs.M4.SourceScheduledReportsCourse

/-! One expression of the detection walk. It reports what it names and puts at most four steps aside. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {u : overlay.Map}
  {z : budget.Meter} {n : graph.Node} {e : graph.Expression}
  {Fit : katlang_kernel.«structure».gain.Gains → Prop}

/-- What the walk reads, and the room that it has. -/
structure Course (g p : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (u : overlay.Map)
    (z : budget.Meter) (Fit : katlang_kernel.«structure».gain.Gains → Prop) : Prop extends Board g p s f u where
  settling : Settling g p s f z Fit
  tables : g.rows.val <+: p.rows.val
  chains : g.links.val <+: p.links.val
  parts : ∀ a ∈ g.bodies.val, (∀ m ∈ a.properties.val, m.val < g.members.val.length) ∧
    ∀ x ∈ a.arms.val, x.body.val < g.bodies.val.length
  listed : ∀ (i : Nat) l, s.levels.val[i]? = some l →
    ∀ r ∈ l.written.val, SourceScheduledResolution.Whole g r.value
  short : (∀ v ∈ g.rows.val, v.val.length + 2 < Usize.max) ∧
    ∀ v ∈ g.links.val, v.val.length + 2 < Usize.max
  files : 4 * (units p).length < Usize.max
  space : ((List.range g.bodies.val.length).map (fee g s)).sum + 4 * g.nodes.val.length + 2 ≤
    Usize.max

private theorem given {v : alloc.vec.Vec graph.Node} {m : graph.Node} (hit : m ∈ v.val) :
    ∃ x ∈ arguments v.val, x.1 = m := by
  rw [← SourceChoosing.arguments_fst v.val] at hit
  obtain ⟨x,mem,eq⟩ := List.mem_map.mp hit
  exact ⟨x,mem,eq⟩

private theorem call_rows (h : SourceScheduledResolution.Whole g n)
    (read : g.nodes.val[n.val]? = some e) {m : graph.Node} {r : graph.Rows}
    (term : e.term = .Call m r) : Valid g (.Arguments r 0#usize) := by
  obtain ⟨es,parts⟩ := h.parts read
  have known := parts
  rw [term] at known
  obtain ⟨v,row,rfl⟩ := Option.map_eq_some_iff.mp known
  refine ⟨v,row,fun m hit => ?_⟩
  obtain ⟨x,mem,rfl⟩ := given hit
  exact h.child read parts (List.mem_cons_of_mem _ mem)

private theorem dot_rows (h : SourceScheduledResolution.Whole g n)
    (read : g.nodes.val[n.val]? = some e) {m k y c} {r : graph.Rows}
    (term : e.term = .Dot m k y (some r) c) : Valid g (.Arguments r 0#usize) := by
  obtain ⟨es,parts⟩ := h.parts read
  have known := parts
  rw [term] at known
  obtain ⟨v,row,rfl⟩ := Option.map_eq_some_iff.mp known
  refine ⟨v,row,fun m hit => ?_⟩
  obtain ⟨x,mem,rfl⟩ := given hit
  exact h.child read parts (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))

/-- The parts of a loaded expression stay its parts. -/
theorem Course.children (c : Course g p s f u z Fit) (t : graph.Term) {es : List Address}
    (read : Ownership.children g t = some es) : Ownership.children p t = some es := by
  cases t
  case Capture | List | Call | Select =>
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,ahead c.tables at_,rfl⟩
  case Dot _ _ _ args _ =>
    cases args
    · exact read
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,ahead c.tables at_,rfl⟩
  case Comparison =>
    obtain ⟨_,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,ahead c.chains at_,rfl⟩
  all_goals exact read

theorem Course.few (c : Course g p s f u z Fit) (t : graph.Term) {es : List Address}
    (read : Ownership.children g t = some es) : es.length < Usize.max := by
  have big := RustM2.room
  cases t
  case Capture | List | Call | Select =>
    obtain ⟨v,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    have := c.short.1 v (List.mem_of_getElem? at_)
    simp [arguments]
    omega
  case Dot _ _ _ args _ =>
    cases args
    · cases Option.some.inj read
      simp
      omega
    obtain ⟨v,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    have := c.short.1 v (List.mem_of_getElem? at_)
    simp [arguments]
    omega
  case Comparison =>
    obtain ⟨v,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    have := c.short.2 v (List.mem_of_getElem? at_)
    simp
    omega
  all_goals
    cases Option.some.inj read
    simp
    omega

/-- What one expression does to the walk. -/
def Spent (g : graph.Graph) (s : scope.Scopes) (Fit : katlang_kernel.«structure».gain.Gains → Prop)
    (y : katlang_kernel.reports.detection.State) (o : reports.Reports) (xs : List reports.detection.Step)
    (z : katlang_kernel.reports.detection.State × reports.Reports) : Prop :=
  z.2.imports = o.imports ∧ z.1.seen = y.seen ∧ Fit z.1.gains ∧ z.1.decided = y.decided ∧
    ∃ ys, RustM4.Stack z.1.work (ys ++ xs) ∧ (∀ v ∈ ys, Valid g v) ∧ breadths g s ys ≤ 4

/-- An expression reports at most once and puts at most four steps aside. -/
theorem Course.expression (c : Course g p s f u z Fit) {y : katlang_kernel.reports.detection.State}
    {xs : List reports.detection.Step} (fit : Fit y.gains)
    (at_ : SourceScheduledResolution.Whole g n) (stack : RustM4.Stack y.work xs)
    (room : xs.length + 4 < Usize.max) (o : reports.Reports) :
    katlang_kernel.reports.detection.State.expression y p s f u n o ⦃ Spent g s Fit y o xs ⦄ := by
  have stay : Spent g s Fit y o xs (y,o) :=
    ⟨rfl,rfl,fit,rfl,[],stack,by simp,by simp⟩
  have one : ∀ v, Valid g v → breadth g s v = 1 →
      (do let w ← walk.Pending.push y.work v
          ok (({y with work := w} : katlang_kernel.reports.detection.State),o)) ⦃ Spent g s Fit y o xs ⦄ := by
    intro v good size
    refine via _ (stacked stack v (by omega)) (fun w pile => ?_)
    exact returns rfl ⟨rfl,rfl,fit,rfl,[v],pile,by simpa using good,by simp [size]⟩
  unfold katlang_kernel.reports.detection.State.expression
  refine via _ (c.expr at_.written) (fun e ok => ?_)
  obtain ⟨read,sound⟩ := ok
  cases term : e.term
  case Number | Text | Boolean | Empty | Parameter | Hole => exact returns rfl stay
  case Read k =>
    dsimp only
    refine via _ (c.settling.reads c.toBoard fit at_.written o) ?_
    rintro ⟨o1,x⟩ ⟨same,good⟩
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨same,rfl,good,rfl,[],stack,by simp,by simp⟩
  case Grace m before after =>
    have inside := at_.mark read term
    dsimp only
    refine via _ (c.edge n) (fun o1 _ => ?_)
    refine via (fun z : katlang_kernel.reports.detection.State × reports.Reports => z.2.imports = o.imports ∧
      ∃ x, Fit x ∧ z.1 = {y with gains := x}) ?_ ?_
    · split
      · exact c.settling.grace c.toBoard y fit at_ o
      · exact returns rfl ⟨rfl,_,fit,rfl⟩
    rintro ⟨y1,o1⟩ ⟨same,x,good,rfl⟩
    simp only [uncurry_apply_pair]
    refine via _ (stacked stack (.Visit m) (by omega)) (fun w pile => ?_)
    exact returns rfl ⟨same,rfl,good,rfl,[.Visit m],pile,by simpa [Valid] using inside,by simp [breadth]⟩
  case Block body =>
    rw [term] at sound
    exact one (.Enter ⟨body,e.site⟩) sound rfl
  case Capture => exact one (.Children n 0#usize) at_ rfl
  case List => exact one (.Children n 0#usize) at_ rfl
  case Select => exact one (.Children n 0#usize) at_ rfl
  case Spread => exact one (.Children n 0#usize) at_ rfl
  case Unary => exact one (.Children n 0#usize) at_ rfl
  case Binary => exact one (.Children n 0#usize) at_ rfl
  case Comparison => exact one (.Children n 0#usize) at_ rfl
  case Call m r =>
    have inside := at_.function read term
    have args := call_rows at_ read term
    dsimp only
    refine via _ (stacked stack (.Visit m) (by omega)) (fun w pile => ?_)
    refine via _ (stacked pile (.Arguments r 0#usize) (by rw [List.length_cons]; omega))
      (fun w1 pile => ?_)
    refine returns rfl ⟨rfl,rfl,fit,rfl,[.Arguments r 0#usize,.Visit m],pile,?_,by simp [breadth]⟩
    intro v hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact args
    · exact inside
  case Dot m k w args d =>
    obtain ⟨left,right⟩ := at_.receiver read term
    dsimp only
    refine via _ (stacked stack (.Visit d) (by omega)) (fun w1 pile1 => ?_)
    refine via _ (truly (referred c.held at_.written.low)) (fun r _ => ?_)
    cases r.lowered with
    | none =>
      simp only [core.option.Option.is_some]
      refine via (fun w2 => RustM4.Stack w2 (.MemberGrace d :: .Visit m :: .Visit d :: xs)) ?_
        (fun w2 pile2 => ?_)
      · refine via _ (stacked pile1 (.Visit m) (by simp only [List.length_cons]; omega))
          (fun w2 pile2 => ?_)
        exact stacked pile2 (.MemberGrace d) (by simp only [List.length_cons]; omega)
      cases args with
      | none =>
        dsimp only
        rw [bind_ok]
        refine returns rfl ⟨rfl,rfl,fit,rfl,[.MemberGrace d,.Visit m,.Visit d],pile2,?_,
          by simp [breadth]⟩
        intro v hit
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with rfl | rfl | rfl
        · exact right
        · exact left
        · exact right
      | some r =>
        have given := dot_rows at_ read term
        dsimp only
        refine via _ (stacked pile2 (.Arguments r 0#usize) (by simp only [List.length_cons]; omega))
          (fun w3 pile3 => ?_)
        refine returns rfl ⟨rfl,rfl,fit,rfl,[.Arguments r 0#usize,.MemberGrace d,.Visit m,.Visit d],
          pile3,?_,by simp [breadth]⟩
        intro v hit
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with rfl | rfl | rfl | rfl
        · exact given
        · exact right
        · exact left
        · exact right
    | some low =>
      have yes : core.option.Option.is_some (some low) = true := rfl
      simp only [yes,ite_true,bind_ok]
      cases args with
      | none =>
        dsimp only
        rw [bind_ok]
        refine via _ (stacked pile1 (.Visit m) (by simp only [List.length_cons]; omega))
          (fun w2 pile2 => ?_)
        refine returns rfl ⟨rfl,rfl,fit,rfl,[.Visit m,.Visit d],pile2,?_,by simp [breadth]⟩
        intro v hit
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with rfl | rfl
        · exact left
        · exact right
      | some r =>
        have given := dot_rows at_ read term
        dsimp only
        refine via _ (stacked pile1 (.Arguments r 0#usize) (by simp only [List.length_cons]; omega))
          (fun w2 pile2 => ?_)
        refine via _ (stacked pile2 (.Visit m) (by simp only [List.length_cons]; omega))
          (fun w3 pile3 => ?_)
        refine returns rfl ⟨rfl,rfl,fit,rfl,[.Visit m,.Arguments r 0#usize,.Visit d],pile3,?_,
          by simp [breadth]⟩
        intro v hit
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with rfl | rfl | rfl
        · exact left
        · exact given
        · exact right

end RustM4.Configured.SourceGaining

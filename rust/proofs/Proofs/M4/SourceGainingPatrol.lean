import Proofs.M4.SourceGainingAdvance
import Proofs.M4.SourceScheduledReportsPatrol

/-! The check of a body in the detection walk. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {u : overlay.Map}
  {z : budget.Meter} {i : graph.Instance} {n : graph.Node}
  {Fit : katlang_kernel.«structure».gain.Gains → Prop} {y : katlang_kernel.reports.detection.State}
  {o : reports.Reports} {bs ns : List Nat} {xs : List reports.detection.Step}

/-- Every row is pushed once. -/
private theorem halves (rows : List scope.Row) :
    (rows.filter fun r => assigned r = true).length +
      (rows.filter fun r => assigned r = false).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons x rows ih => cases h : assigned x <;> simp_all <;> omega

/-- The problem of a body whose inputs stay undecided. -/
private theorem circles (c : Course g p s f u z Fit) (low : i.val < g.bodies.val.length)
    (o : reports.Reports) (b : Bool) :
    (if b = true then ok o else do
      let l ← scope.Scopes.level s i
      if l.fixed_list
      then
        let site ←
          match l.ingress with
          | none => ok none
          | some e =>
            match e with
            | scope.Ingress.Prelude => ok none
            | scope.Ingress.Math => ok none
            | scope.Ingress.Root => ok none
            | scope.Ingress.Member m =>
              do
              let p ← graph.Graph.property p m
              ok p.site
            | scope.Ingress.Arm _ _ => ok none
            | scope.Ingress.Block _ => ok none
            | scope.Ingress.Inline _ => ok none
        reports.Reports.error o reports.Phase.Detection site
          (reports.Reason.Detection (reports.detection.Issue.Circular i))
      else ok o) ⦃ z => z.imports = o.imports ⦄ := by
  split
  · exact returns rfl rfl
  have read := List.getElem?_eq_getElem (c.ground.levels ▸ low : i.val < s.levels.val.length)
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  split
  · refine via (fun _ => True) ?_ (fun site _ => noted _ _ _ _)
    cases way : (s.levels.val[i.val]'(c.ground.levels ▸ low)).ingress with
    | none => exact returns rfl trivial
    | some e =>
      cases e with
      | Member m =>
        have inside := c.entrances _ (List.mem_of_getElem? read) m way
        dsimp only
        refine via _ (truly (c.property inside)) (fun q _ => ?_)
        exact returns rfl trivial
      | _ => exact returns rfl trivial
  · exact returns rfl rfl

/-- A body is checked once. Then its rows and the bodies it declares wait. -/
theorem body_checks (c : Course g p s f u z Fit)
    (t : Trip g p Fit y.seen y.gains o.imports bs ns) (h : Todo g s bs ns (.Check i::xs))
    (stack : RustM4.Stack y.work xs) :
    katlang_kernel.reports.detection.State.step y p s f u (.Check i) o
      ⦃ Later g p s Fit bs ns (efforts g s (.Check i::xs)) ⦄ := by
  have here : i.val < g.bodies.val.length := h.valid _ List.mem_cons_self
  have room := (t.room c).1
  have places := h.places
  have size := length_le (g := g) (s := s) xs
  simp only [breadths_cons] at places
  have cost : breadth g s (.Check i) = 1 + inner g s i.val := rfl
  obtain ⟨l,read⟩ : ∃ l, s.levels.val[i.val]? = some l :=
    ⟨_,List.getElem?_eq_getElem (c.ground.levels ▸ here)⟩
  have body := List.getElem?_eq_getElem here
  have holds : inner g s i.val = l.written.val.length +
      ((g.bodies.val[i.val]).properties.val.length + (g.bodies.val[i.val]).arms.val.length) := by
    unfold inner
    rw [read,body]
    rfl
  have both := halves l.written.val
  obtain ⟨properties,arms⟩ := c.parts _ (List.getElem_mem here)
  unfold katlang_kernel.reports.detection.State.step
  dsimp only
  refine via _ (c.targeting here false o) (fun o1 one => ?_)
  refine via _ (truly (summary_runs c.held here)) (fun m _ => ?_)
  refine via (fun _ : Bool => True) (returns rfl trivial) (fun b _ => ?_)
  refine via _ (circles c here o1 b) (fun o2 two => ?_)
  refine via _ (c.targeting here true o2) (fun o3 three => ?_)
  refine via _ (c.body here) (fun a _ => ?_)
  refine via (fun _ : Bool => True) (by choices) (fun b1 _ => ?_)
  refine via (fun z : katlang_kernel.reports.detection.State × reports.Reports => z.2.imports = o.imports ∧
    ∃ x, Fit x ∧ z.1 = {y with gains := x}) ?_ ?_
  · have still : o3.imports = o.imports := three.trans (two.trans one)
    have closing : katlang_kernel.reports.detection.closed p s f u i o3 y.gains ⦃ z =>
        z.1.imports = o.imports ∧ Fit z.2 ⦄ := by
      obtain ⟨z,run,same,good⟩ := finishes (c.settling.closes c.toBoard t.fit here o3)
      exact returns run ⟨same.trans still,good⟩
    split
    · refine via (fun z : katlang_kernel.«structure».gain.Gains × reports.Reports =>
        z.2.imports = o.imports ∧ Fit z.1) ?_ ?_
      · split
        · refine via _ closing ?_
          rintro ⟨r,x⟩ ok
          exact returns rfl ok
        · rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
          split
          · refine via _ closing ?_
            rintro ⟨r,x⟩ ok
            exact returns rfl ok
          · refine via _ (c.withholds here) (fun b2 _ => ?_)
            split
            · exact returns rfl ⟨still,t.fit⟩
            · refine via _ closing ?_
              rintro ⟨r,x⟩ ok
              exact returns rfl ok
      · rintro ⟨x,r⟩ ok
        exact returns rfl ⟨ok.1,x,ok.2,rfl⟩
    · exact returns rfl ⟨still,_,t.fit,rfl⟩
  rintro ⟨y1,o4⟩ ⟨same,x,good,rfl⟩
  simp only [uncurry_apply_pair]
  refine via _ (nodes_runs read true (k := {y with gains := x}) stack (by omega)) (fun y2 ok2 => ?_)
  obtain ⟨eq2,pile2⟩ := ok2
  refine via _ (nodes_runs read false pile2 (by
    rw [List.length_append,List.length_map]; omega)) (fun y3 ok3 => ?_)
  obtain ⟨eq3,pile3⟩ := ok3
  rw [declared_same c.same i]
  refine via _ (declared_runs c.ground.members body properties arms (by omega)) (fun v ok => ?_)
  obtain ⟨few,all⟩ := ok
  refine via _ (entering_runs v pile3 (by
    simp only [List.length_append,List.length_map]; omega)) (fun z ok => ?_)
  obtain ⟨eq4,pile⟩ := ok
  have rows : ∀ own, ∀ w ∈ ((l.written.val.filter fun r => assigned r = own).map
      fun r => reports.detection.Step.Visit r.value), Valid g w := by
    intro own w hit
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
    exact c.listed i.val l read r (List.mem_of_mem_filter mem)
  have flat : ∀ own, breadths g s ((l.written.val.filter fun r => assigned r = own).map
      fun r => reports.detection.Step.Visit r.value) =
        (l.written.val.filter fun r => assigned r = own).length ∧
      efforts g s ((l.written.val.filter fun r => assigned r = own).map
        fun r => reports.detection.Step.Visit r.value) =
        (l.written.val.filter fun r => assigned r = own).length := by
    intro own
    have := visiting (g := g) (s := s) ((l.written.val.filter fun r => assigned r = own).map (·.value))
    simpa only [List.map_map,List.length_map,Function.comp_def] using this
  refine returns rfl ⟨bs,ns,_,?_,?_,pile,.inr ⟨rfl,?_⟩⟩
  · rw [eq4,eq3,eq2]
    dsimp only
    rw [same]
    exact t.gains good
  · refine ⟨fun w hit => ?_,?_⟩
    · simp only [List.mem_append] at hit
      rcases hit with new | one | two | old
      · obtain ⟨z,mem,rfl⟩ := List.mem_map.mp new
        exact all z mem
      · exact rows false w one
      · exact rows true w two
      · exact h.valid w (List.mem_cons_of_mem _ old)
    · simp only [breadths_append,(entering _).1,(flat _).1]
      have := over_le (v.val.map reports.detection.Step.Enter ++
        ((l.written.val.filter fun r => assigned r = false).map
          (fun r => reports.detection.Step.Visit r.value) ++
        ((l.written.val.filter fun r => assigned r = true).map
          (fun r => reports.detection.Step.Visit r.value) ++ xs)))
      omega
  · simp only [efforts_cons,efforts_append,(entering _).2,(flat _).2]
    have : effort g s (.Check i) = 1 + inner g s i.val := rfl
    omega

end RustM4.Configured.SourceGaining

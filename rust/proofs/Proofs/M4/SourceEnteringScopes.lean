import Proofs.M4.NoticeEnding
import Proofs.M4.SourceEnteringRegion
import Proofs.M4.SourceEnteringWork

/-! The scopes of a selected clause. The load was clean, so its depth check passed and the layout
of the loaded graph is a region for the builder. What is left are facts about the state before
`resume`: room in the tables, the old scopes read in the loaded graph, and new bodies that are
still as the parser stored them. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open Ownership Structural
open SourceScheduledSettlement (Under)

private theorem refused_error {r t : reports.Reports} {f : preflight.Rejection}
    (call : reports.Reports.structure r f = .ok t) : t.errors ≠ 0#usize := by
  have more : t.errors = core.num.Usize.saturating_add r.errors 1#usize := by
    unfold reports.Reports.structure reports.Reports.error reports.Reports.record at call
    cases f <;> simp only [bind_ok,lift,↓reduceIte] at call
    all_goals
      split at call
      · obtain ⟨_,_,call⟩ := returned call
        cases Result.ok_injective call
        rfl
      split at call <;> · cases Result.ok_injective call; rfl
  intro zero
  have value := congrArg UScalar.val (more.symm.trans zero)
  have big := RustM2.room
  rw [Structural.saturated] at value
  simp at value
  omega

/-- A clean load has passed the depth check, so the clause lies in a layout of bounded height. -/
theorem loaded_depth {d z : Analysis} {r : materialization.Request}
    {item : modules.source.PendingBody} {table : modules.source.Inputs} {m : modules.source.Modules}
    {g : graph.Graph} {notes : reports.Reports}
    (run : modules.acquire.require d.program d.deferred.settings table d.modules item d.reports =
      .ok (m,g,notes))
    (layout : m.cancelled = false → ∃ diagram, Layout g .Loaded diagram ∧
      .Body item.body ∈ diagram.nodes)
    (call : materialization.load d r item table = .ok z) (clean : z.reports.errors = 0#usize)
    (fuel : z.meter.failure = none) :
    ∃ diagram, Layout z.program .Loaded diagram ∧ Under diagram 300 (.Body item.body) := by
  rw [materialization.load,run,bind_ok] at call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨meter,stop,call⟩ := returned call
    cases Result.ok_injective call
    change meter.failure = none at fuel
    unfold budget.Meter.stop at stop
    dsimp only at stop
    split at stop
    · cases Result.ok_injective stop
      cases fuel
    rename_i old
    cases Result.ok_injective stop
    rw [fuel] at old
    exact (old rfl).elim
  rename_i live
  obtain ⟨diagram,form,here⟩ := layout (by simpa using live)
  obtain ⟨o,check,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact ⟨diagram,form,clause_under form here check⟩
  | some refusal =>
    obtain ⟨_,report,call⟩ := returned call
    cases Result.ok_injective call
    exact (refused_error report clean).elim

/-- The parts of a diagram that lie below one part. -/
private noncomputable def under (d : Diagram) (x : Part) : Diagram := by
  classical exact {d with nodes := d.nodes.filter fun y => decide (y = x ∨ Descends d x y)}

private theorem inside {d : Diagram} {x y : Part} :
    y ∈ (under d x).nodes ↔ y ∈ d.nodes ∧ (y = x ∨ Descends d x y) := by
  simp [under]

private theorem under_layout {g : graph.Graph} {d : Diagram} {q : Profile} {x : Part}
    (form : Layout g q d) : Layout g q (under d x) where
  capacity := by
    have small := form.capacity
    have less : (under d x).nodes.length ≤ d.nodes.length := by
      simp only [under]
      exact List.length_filter_le ..
    omega
  bounded y hit := form.bounded y (inside.mp hit).1
  arcs y hit := form.arcs y (inside.mp hit).1
  closed y hit e mem := by
    obtain ⟨here,way⟩ := inside.mp hit
    refine inside.mpr ⟨form.closed y here e mem,.inr ?_⟩
    rcases way with rfl | way
    · exact .edge mem
    exact way.trans (.edge mem)
  charges y hit := form.charges y (inside.mp hit).1
  bridges y hit := form.bridges y (inside.mp hit).1

private theorem moved {d u : Diagram} {x : Part} {k : Nat} (edges : u.edges = d.edges)
    (weight : u.weight = d.weight) (extra : u.extra = d.extra) (h : Below d x k) :
    Below u x k := by
  induction h with
  | node afford fees _ ih =>
    exact .node (by rwa [weight]) (by rwa [edges,weight,extra]) (by rwa [edges,weight,extra])

/-- What step six still needs from the state before `resume`. The first two parts are about room and
about the scopes of the whole program, read in the loaded graph. The others are about the text:
every read names a word, the clause is new, and every new body below it is as the parser stored it. -/
structure Ready (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (body : graph.Instance)
    (place : scope.Clause) : Prop where
  state : Resumable g p s body place
  carried : Carried g s
  reads : SourceScheduledSettlement.Reads g
  new : ¬hasParent s body
  text : ∀ d, Layout g .Loaded d → ∀ (i : graph.Instance) a,
    i = body ∨ Descends d (.Body body) (.Body i) → ¬hasParent s i →
      g.bodies.val[i.val]? = some a → Unchanged g (hasParent s) a

/-- A bounded layout turns these facts into the ground of the resumed scopes. -/
theorem ready_scopes {g : graph.Graph} {p : prelude.Prelude} {s : scope.Scopes}
    {body : graph.Instance} {place : scope.Clause} {d : Diagram} (ready : Ready g p s body place)
    (form : Layout g .Loaded d) (deep : Under d 300 (.Body body)) :
    ∃ u, scope.resume g p s body place = .ok u ∧ ∃ h, SourceScheduledSettlement.Ground g u h := by
  refine grounded_scopes ⟨ready.state,ready.carried,region_of (under_layout (x := .Body body) form)
    ⟨inside.mpr ⟨deep.1,.inl rfl⟩,moved (d := d) rfl rfl rfl deep.2⟩ (ready.reads.named ready.state.links)
    ready.new fun i a hit new read => ready.text d form i a ?_ new read⟩
  rcases (inside.mp hit).2 with same | way
  · cases same
    exact .inl rfl
  exact .inr way

/-- Six: the scopes of the selected clause, with the ground facts that the settlement needs. -/
def Resumed : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
    Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
      ∀ b, materialization.begin a r = .ok b →
      ∀ item d, materialization.copied b r.item = .ok (item,d) →
      ∀ z, materialization.load d r item table = .ok z →
        z.reports.errors = 0#usize → z.provisional = false → z.meter.failure = none →
          ∃ s, scope.resume z.program z.prelude z.scopes item.body r.place = .ok s ∧
            ∃ height, SourceScheduledSettlement.Ground z.program s height

/-- The open part of step six: a clean load leaves a state that is ready for `resume`. -/
def Prepares : Prop := ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → ∀ a,
    with_modules t cap profile ops policy (some table) = .ok a →
    a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
    Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
      ∀ b, materialization.begin a r = .ok b →
      ∀ item d, materialization.copied b r.item = .ok (item,d) →
      ∀ z, materialization.load d r item table = .ok z →
        z.reports.errors = 0#usize → z.provisional = false → z.meter.failure = none →
          Ready z.program z.prelude z.scopes item.body r.place

/-- The scopes follow from the second load and from the state that it leaves. -/
theorem request_scopes (loads : Required) (ready : Prepares) : Resumed := by
  intro t cap profile ops policy table fit legal a call root admitted pub ok i r arm body fresh
    b start item d made z loaded clean full fuel
  obtain ⟨m,g,notes,run,layout⟩ := loads _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm
    body fresh b start item d made
  obtain ⟨_,form,deep⟩ := loaded_depth run layout loaded clean fuel
  exact ready_scopes (ready _ _ _ _ _ _ fit legal _ call root admitted pub ok i r arm body fresh b
    start item d made z loaded clean full fuel) form deep

end RustM4.Configured.SourceEntering

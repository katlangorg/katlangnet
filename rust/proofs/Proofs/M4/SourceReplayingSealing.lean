import Proofs.M4.SourceSelectingBase

/-! What the end of a replay leaves, and what every step keeps of the uses and the plans. The
last three statements have no proof yet. They are premises of the whole operation. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel SourceChoosing SourceScheduledSettlement

/-- A demand names a stored reference, a stored callee and a stored list. -/
def Asked (g : graph.Graph) (q : signature.seal.Demand) : Prop :=
  q.reference.val < g.nodes.val.length ∧ q.callee.val < g.bodies.val.length ∧
    q.patterns.val < g.patterns.val.length

/-- The marker and the demand of a use are stored. -/
def Neat (g : graph.Graph) (u : signature.Use) : Prop :=
  (∀ i, u.marker = some i → i.val < g.members.val.length) ∧ ∀ q, u.demand = some q → Asked g q

/-- The lists and the demands of a plan are stored. -/
def Planned (g : graph.Graph) (x : signature.seal.Plan) : Prop :=
  x.own.val < g.patterns.val.length ∧ x.parameters.val < g.patterns.val.length ∧
    ∀ q ∈ x.dependencies.val, Asked g q

/-- Each equation belongs to a body of its own, an inferred one, and starts with the list of that
body. -/
structure Registered (g : graph.Graph) (y : signature.System) : Prop where
  alone : (y.equations.val.map fun e => e.owner).Nodup
  own : ∀ e ∈ y.equations.val, ∃ x, g.bodies.val[e.owner.val]? = some x ∧ x.kind = .Inferred ∧
    e.own = x.parameters

/-- A plan with the lists of one equation, or with the list that an answer chose in place of them. -/
def Drawn (c : signature.Selection) (x : signature.seal.Plan) : Prop :=
  ∃ e ∈ c.system.equations.val, x.own = e.own ∧
    (x.parameters = e.own ∨ ∃ a, some a ∈ c.answers.val ∧ x.parameters = a.patterns)

/-- What sealing may change: new plans at the end and the demands of the uses. -/
structure Sealed (g : graph.Graph) (c : signature.Selection) (m : budget.Meter)
    (d : signature.Selection) (u : budget.Meter) : Prop where
  frame : d = {c with plans := d.plans, system := {c.system with uses := d.system.uses}}
  older : c.plans.val <+: d.plans.val
  drawn : ∀ x ∈ d.plans.val, x ∈ c.plans.val ∨ Drawn c x
  good : Good g d
  plans : ∀ x ∈ d.plans.val, Planned g x
  neat : ∀ x ∈ d.system.uses.val, Neat g x
  later : Later m u

/-- Only one flag of the uses differs. -/
def Flagged (c d : signature.Selection) : Prop :=
  d = {c with system := {c.system with uses := d.system.uses}} ∧
  d.system.uses.val.map (fun u => {u with spread_requires_call := false}) =
    c.system.uses.val.map fun u => {u with spread_requires_call := false}

/-- The part of `prepare_rewrite` between the replay and the bundles. -/
def sealing (c : signature.Selection) (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (t : overlay.Map) (m : budget.Meter) : Result (signature.Selection × budget.Meter) := do
  let (c1,m1) ← signature.equations.Selection.close c g s f t m
  let (c2,m2) ← signature.seal.Selection.seal c1 g s m1
  signature.roles.markers.Selection.marked c2 g s f t m2

/-- What this part needs of the selection `c` that the replay leaves. `n` and `b` bound its gates and
its reads. -/
structure Replayed (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
    (R : graph.Node → Prop) (W : graph.Instance → Nat) (n b : Nat) (c : signature.Selection) : Prop where
  world : World g s f t R
  lists : Lists g
  planted : Planted g s t R W
  good : Good g c
  sole : Inferring g c.system
  filed : Filed g t R W c.system
  once : c.system.order.val.Nodup
  stored : ∀ i ∈ c.system.order.val, i.val < g.bodies.val.length
  room : Room c n b
  fit : n + 536870912 ≤ Usize.max
  space : b ≤ Usize.max
  alone : (c.system.equations.val.map fun e => e.owner).Nodup
  answers : c.answers.val.length = c.system.equations.val.length
  plans : ∀ x ∈ c.plans.val, Planned g x
  neat : ∀ x ∈ c.system.uses.val, Neat g x

/-- What it leaves, whether it ends or stops at a limit. -/
structure Concluded (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (W : graph.Instance → Nat)
    (n b : Nat) (c : signature.Selection) (m : budget.Meter) (d : signature.Selection) (u : budget.Meter) :
    Prop where
  frame : d = {c with
    system := {c.system with uses := d.system.uses, equations := d.system.equations, rows := d.system.rows}
    gates := d.gates, plans := d.plans}
  kept : d.system.equations.val.map (fun e => (e.owner,e.own,e.link)) =
    c.system.equations.val.map fun e => (e.owner,e.own,e.link)
  older : c.plans.val <+: d.plans.val
  drawn : ∀ x ∈ d.plans.val, x ∈ c.plans.val ∨ Drawn c x
  good : Good g d
  filed : Filed g t R W d.system
  room : Room d (n + 536870912) b
  plans : ∀ x ∈ d.plans.val, Planned g x
  neat : ∀ x ∈ d.system.uses.val, Neat g x
  later : Later m u

/-- After a replay, the closing steps return and make the plans. -/
def Concluding : Prop := ∀ (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
  (R : graph.Node → Prop) (W : graph.Instance → Nat) (n b : Nat) (c : signature.Selection) (m : budget.Meter),
  Replayed g s f t R W n b c → sealing c g s f t m ⦃ d u => Concluded g t R W n b c m d u ⦄

/-- The start of an operation leaves stored markers, demands and plans, and it registers each
equation with its own body. -/
def Beginning : Prop := ∀ (g h : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
  (c c1 d : signature.Selection) (y : signature.System) (m u : budget.Meter),
  signature.Selection.reopen c g = .ok c1 → signature.equations.System.analyze c1.system g s f m = .ok (y,h,u) →
  signature.Selection.prepare {c1 with system := y} = .ok d → (∀ x ∈ c.system.uses.val, Neat g x) →
  (∀ x ∈ c.plans.val, Planned g x) → Registered g c.system → d.system.order.val.Nodup →
  (∀ i ∈ d.system.order.val, ∀ e ∈ c.system.equations.val, e.owner ≠ i) → Good h d →
    (∀ x ∈ d.system.uses.val, Neat h x) ∧ (∀ x ∈ d.plans.val, Planned h x) ∧ Registered h d.system

/-- The choice leaves the markers and the demands of the uses stored. -/
def Keeping : Prop := ∀ (g h : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
  (c d : signature.Selection) (m u : budget.Meter), signature.select.Selection.select c g s f t m = .ok (d,h,u) →
  (∀ x ∈ c.system.uses.val, Neat g x) → ∀ x ∈ d.system.uses.val, Neat h x

end RustM4.Configured.SourceSealing

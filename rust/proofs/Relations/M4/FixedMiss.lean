import Relations.M4.WrittenRows

/-! MOD-10. Evidence for the closed-body check at a direct receiver A
whose one row is an inferred input x. The row can carry either Grace
marker. The hypotheses describe the graph and the facts of detection,
before any decision made by implicit-argument resolution. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel «structure»

/-- Consult opens only through the deciding level, inclusive. For a
missing name there is no deciding level, so the walk reaches the
outermost level of the pending clause. -/
inductive Consulted (s : scope.Scopes) (through : Option graph.Instance) :
    Option graph.Instance → Bool → Prop
  | endAt : Consulted s through none true
  | outside {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region = 0#usize →
      Consulted s through (some i) true
  | waiting {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      l.uncertain_open = true → Consulted s through (some i) false
  | deciding {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      l.uncertain_open = false → through = some i → Consulted s through (some i) true
  | enclosing {i : graph.Instance} {l clear} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      l.uncertain_open = false → through ≠ some i → Consulted s through l.parent clear →
      Consulted s through (some i) clear

abbrev Opens (s : scope.Scopes) := Consulted s none

/-- All potential parameter owners precede every open. A closed
signature cannot acquire a name. The first inferred list records
whether the entire remaining chain is fixed. Construction of this
flag from the source dependency graph is a separate obligation. -/
inductive Owners (g : graph.Graph) (s : scope.Scopes) : Option graph.Instance → Bool → Prop
  | endAt : Owners g s none true
  | outside {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region = 0#usize →
      Owners g s (some i) true
  | closed {i : graph.Instance} {l a clear} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      g.bodies.val[i.val]? = some a → (a.kind = .Written ∨ a.kind = .Branch) →
      Owners g s l.parent clear → Owners g s (some i) clear
  | inferred {i : graph.Instance} {l a} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      g.bodies.val[i.val]? = some a → a.kind ≠ .Written → a.kind ≠ .Branch →
      Owners g s (some i) l.fixed_list

/-- A read that can participate in detection. Inside an inferred body,
even the fallback of a provisional receiver is indexed. A name from
an open target does not count. -/
def Candidate (g : graph.Graph) (s : scope.Scopes) (n : graph.Node) (key : graph.Name) : Prop :=
  ∃ (e : graph.Expression) (site : scope.Occurrence), g.nodes.val[n.val]? = some e ∧ e.term = .Read key ∧
    s.sites.val[n.val]? = some (some site) ∧ site.in_open = false

/-- Only a level with an occurrence of this name can acquire it by
promotion. A fixed list also establishes stability of its parents. -/
inductive Potential (s : scope.Scopes) (f : Facts) (key : graph.Name) :
    Option graph.Instance → Bool → Prop
  | endAt : Potential s f key none true
  | outside {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region = 0#usize →
      Potential s f key (some i) true
  | fixed {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      l.fixed_list = true → Potential s f key (some i) true
  | possible {i : graph.Instance} {l} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      l.fixed_list = false → Ownership.Entry f.candidates i key () →
      Potential s f key (some i) false
  | different {i : graph.Instance} {l clear} : s.levels.val[i.val]? = some l → l.region ≠ 0#usize →
      l.fixed_list = false → ¬ Ownership.Entry f.candidates i key () →
      Potential s f key l.parent clear → Potential s f key (some i) clear

/-- Missing names ask about the site and every enclosing owner.
An ambiguity established at a level excludes promotion there and
below it. A more distant owner still takes precedence over the opens. -/
inductive CheckedOwners (s : scope.Scopes) (f : Facts) (key : graph.Name) (site : graph.Instance) :
    Option graph.Instance → Bool → Prop
  | missing {clear} : Potential s f key (some site) clear → CheckedOwners s f key site none clear
  | providers {i : graph.Instance} {l clear} : s.levels.val[i.val]? = some l →
      Potential s f key l.parent clear → CheckedOwners s f key site (some i) clear

/-- A structural miss that already selects a lexical error at detection.
A normal property, an intrinsic and a possible miss remain separate. -/
def Certain (r : Route) (b : Resolution) (directive : graph.Member) : Prop :=
  r = .Extension .Always ∧
    (b = .Missing ∨ (∃ i, b = .Ambiguous i) ∨ b = .Direct directive)

def Own (id : graph.Instance) (a : Summary) : Prop :=
  a.complete = true ∧ a.has_input = true ∧ a.link = .Calculation ∧ a.surface = .Known id

/-- Even an input that detection has installed can disappear if the
clause's open or dependency chain can change. -/
def Stable (id : graph.Instance) (a : Summary) (level : scope.Level) (clear : Bool) : Prop :=
  Own id a ∧ level.reaches = false ∧ level.fixed_list = true ∧ clear = true

/-- The inferred property is a single unbraced name. Its normalized row
and the written output may be at different locations. -/
structure Receiver (g : graph.Graph) (s : scope.Scopes) (f : Facts)
    (m : graph.Member) (p : graph.Property) where
  body : graph.Algorithm
  level : scope.Level
  row : scope.Row
  input : graph.Node
  occurrence : graph.Expression
  variableName : graph.Name
  selected : Reference
  facts : Summary
  member : g.members.val[m.val]? = some p
  storage : g.bodies.val[p.body.val]? = some body
  inferred : body.kind = .Inferred
  unbraced : body.block = false
  localBody : body.module = none
  ordinary : body.assignment = none
  params : ∃ v, g.patterns.val[body.parameters.val]? = some v ∧ v.val = []
  opens : Ownership.containsRows g body.opens []
  members : body.properties.val = []
  output : Ownership.containsRows g body.output [row.value]
  scopeAt : s.levels.val[p.body.val]? = some level
  pending : level.region ≠ 0#usize
  enters : level.ingress = some (.Member m)
  written : level.written.val = [row]
  readAt : g.nodes.val[input.val]? = some occurrence
  variableUse : occurrence.term = .Read variableName
  spelling : row.value = input ∨ ∃ e a b,
    g.nodes.val[row.value.val]? = some e ∧ e.term = .Grace input a b
  installed : f.summaries.val[p.body.val]? = some facts
  lone : facts.row = some input
  binding : f.references.val[input.val]? = some selected
  own : selected.resolution = .Parameter p.body
  prelude : ∃ directive, g.members.val[f.prelude.directive.val]? = some directive

/-- A direct lexical use of the property as the receiver of an
ordinary extension. No position or argument list is prescribed. -/
structure Use (g : graph.Graph) (f : Facts) (m : graph.Member) (p : graph.Property)
    (edge : graph.Node) where
  receiver : graph.Node
  fallback : graph.Node
  field : graph.Name
  loc : Option graph.Site
  args : Option graph.Rows
  atDot : graph.Expression
  atReceiver : graph.Expression
  atName : graph.Expression
  path : Reference
  route : Reference
  missing : Reference
  dot : g.nodes.val[edge.val]? = some atDot
  step : atDot.term = .Dot receiver field loc args fallback
  head : g.nodes.val[receiver.val]? = some atReceiver
  reads : atReceiver.term = .Read p.name
  endAt : g.nodes.val[fallback.val]? = some atName
  lookup : atName.term = .Read field
  selected : f.references.val[receiver.val]? = some path
  direct : path.resolution = .Direct m
  edgeAt : f.references.val[edge.val]? = some route
  keyAt : f.references.val[fallback.val]? = some missing
  certain : Certain route.route missing.resolution f.prelude.directive

end RustM4.FixedMiss

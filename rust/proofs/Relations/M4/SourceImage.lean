import Relations.SyntaxLanguage
import Relations.M4.NativeContents
import Relations.M4.SpliceSite
import Relations.M4.CallerTables
import Relations.M4.CoreBridge

/-! The unrewritten program that scope construction must consume. A
history starts on the actual root document. It can add a source only at
its recorded addresses and may replace a directive only by the recorded
source selected by that literal. Synthetic recovery is a final fresh slot. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel

abbrev Resource := modules.source.Resource

def Advertises (r : Resource) (w : List U16) : Prop :=
  r.canonical.val = w ∨ ∃ spelling ∈ r.aliases.val, spelling.val = w

/-- Earlier spellings take precedence. When a later resource has a
known canonical name its new aliases point to that same earlier entry. -/
inductive Selects : List Resource → List U16 → Resource → Prop where
  | here {prior : List Resource} {r : Resource} {later w} :
      Advertises r w → (∀ p ∈ prior, ¬ Advertises p w) →
      (∀ p ∈ prior, ¬ Advertises p r.canonical.val) → Selects (prior ++ r::later) w r
  | earlier {prior : List Resource} {r : Resource} {later w target} :
      Advertises r w → (∀ p ∈ prior, ¬ Advertises p w) →
      Selects prior r.canonical.val target → Selects (prior ++ r::later) w target

def Preserved (g h : graph.Graph) : Prop :=
  Lowering.Keeps g.nodes.val h.nodes.val ∧ Lowering.Keeps g.members.val h.members.val ∧
  Lowering.Keeps g.bodies.val h.bodies.val ∧ Lowering.Keeps g.links.val h.links.val ∧
  Lowering.Keeps g.rows.val h.rows.val ∧ Lowering.Keeps g.patterns.val h.patterns.val ∧
  Words.Embeds g.names h.names ∧ h.levels = g.levels

def Literal (g : graph.Graph) (node : graph.Node) (word : List U16) : Prop :=
  ∃ (f item : graph.Node) (args : graph.Rows), ∃ callee url s e s' e' s'' e'' xs,
    g.nodes.val[node.val]? = some ⟨.Call f args,s,e⟩ ∧
    g.nodes.val[f.val]? = some ⟨.Read callee,s',e'⟩ ∧
    Words.Spells g.names callee (.text (RustM2.Encoding.units "load")) ∧
    g.rows.val[args.val]? = some xs ∧ xs.val = [item] ∧
    g.nodes.val[item.val]? = some ⟨.Text url false,s'',e''⟩ ∧ Words.Spells g.names url (.text word)

def Holds (g : graph.Graph) (node : graph.Node) (m : graph.Member) : Prop :=
  ∃ p a ps opens rows, g.members.val[m.val]? = some p ∧ g.bodies.val[p.body.val]? = some a ∧
    a.kind = .Inferred ∧ a.assignment = none ∧ a.properties.val = [] ∧
    g.patterns.val[a.parameters.val]? = some ps ∧ ps.val = [] ∧
    g.rows.val[a.opens.val]? = some opens ∧ opens.val = [] ∧
    g.rows.val[a.output.val]? = some rows ∧ rows.val = [node]

def Recorded (state : modules.source.Modules) (unit : graph.Unit) (s : modules.source.Source) :=
  unit ≠ 0#usize ∧ state.sources.val[unit.val - 1]? = some s

def FromLiteral (resources : List Resource) (g : graph.Graph)
    (node : graph.Node) (s : modules.source.Source) : Prop :=
  ∃ w r, Literal g node w ∧ Selects resources w r ∧
    Words.Spells g.names s.url (.text r.canonical.val) ∧ r.response = .Source s.text

/-- Canonical inputs and the actual UTF-16 parsed for each retained
source, including failed parses. The nested reference profile charges
the active importer stack. Native parsing starts with a fresh stack. -/
def Parsed (resources : List Resource) (g : graph.Graph) (capacity : Usize)
    (profile : reader.Profile) (s : modules.source.Source) : Prop :=
  let t := alloc.vec.Vec.deref s.text
  ∃ canonicalWord r nested, Words.Spells g.names s.url (.text canonicalWord) ∧
    Selects resources canonicalWord r ∧ r.canonical.val = canonicalWord ∧ r.response = .Source s.text ∧
    (match profile with
     | .Native => nested = reader.Profile.Native
     | _ => ∃ cost, nested = reader.Profile.Nested cost) ∧
    parser.parse t capacity nested = .ok s.tree ∧
    RustM3.Spec RustM3.Grammar.language t capacity nested s.tree

/-- Only imports of a successfully completed child can join its parent.
The parent can still fail later. Preserve the order and multiplicity. -/
def direct (m : modules.source.Modules) (owner : graph.Unit) : List graph.Unit :=
  m.splices.val.filterMap fun e =>
    if e.owner = owner then
      match m.sources.val[e.unit.val - 1]? with
      | some child => if child.completed then some e.unit else none
      | none => none
    else none

inductive Reaches (m : modules.source.Modules) : graph.Unit → graph.Unit → Prop where
  | self {u} : Reaches m u u
  | step {u v w s} : Recorded m u s → v ∈ s.imports.val → Reaches m v w → Reaches m u w

def lengthOfUnit (m : modules.source.Modules) (u : graph.Unit) : Nat :=
  match m.sources.val[u.val - 1]? with
  | some s => s.text.val.length
  | none => 0

def Address (r : lower.Region) (d : raw.Document) (n : graph.Node) : Prop :=
  r.nodes.val ≤ n.val ∧ n.val < r.nodes.val + d.tree.nodes.val.length

/-- Every installed edge points down the completion order. This excludes
a cycle even through a cache hit. The cached weight counts distinct
reachable units, whereas the direct import list counts occurrences. -/
def Imports (m : modules.source.Modules) (r : lower.Region) (d : raw.Document) : Prop :=
  ∃ rank : graph.Unit → Nat,
    (∀ e ∈ m.splices.val, rank e.unit < rank e.owner ∧
      (if e.owner = 0#usize then Address r d e.written
       else ∃ s base, Recorded m e.owner s ∧ s.region = some base ∧ Address base s.tree e.written)) ∧
    ∀ u s, Recorded m u s →
      s.imports.val = direct m u ∧
      (s.completed = true →
        s.closure.val.Nodup ∧ (∀ w, w ∈ s.closure.val ↔ Reaches m u w) ∧
        s.weight.val = (s.closure.val.map (lengthOfUnit m)).sum)

/-- A load mutates exactly the direct holder when one exists. In a row
or expression the expression itself becomes a block. -/
def Replaced (resources : List Resource) (state : modules.source.Modules)
    (event : modules.source.Splice) (g h : graph.Graph) : Prop :=
  ∃ s id holder, Recorded state event.unit s ∧ s.root = some id ∧
    FromLiteral resources g event.written s ∧
    (∀ m, holder = some m ↔ Holds g event.written m) ∧
    Replacement g h event.written holder id ∧
    (event.cached = true → s.completed = true)

/-- Module roots carry their unit. A waiting clause gets a pending flag. -/
def Marked (g h : graph.Graph) (id : graph.Instance) (unit : Option graph.Unit) : Prop :=
  ∃ a bodies, g.bodies.val[id.val]? = some a ∧ h = {g with bodies} ∧
    bodies.val = g.bodies.val.set id.val
      (match unit with
       | some u => {a with module := some u}
       | none => {a with pending := true})

def Appended (unit : graph.Unit) (s : modules.source.Source)
    (r : lower.Region) (root : graph.Instance) (g u : graph.Graph) : Prop :=
  let t := alloc.vec.Vec.deref s.text
  lower.append unit t s.tree g = .ok (r,u) ∧
  CoreView.Members r t s.tree.tree u ∧ Preserved g u ∧
  lower.root r s.tree = .ok (some root)

inductive History (resources : List Resource) (state : modules.source.Modules) (start : graph.Graph) :
    graph.Graph → List graph.Unit → List modules.source.Splice → Prop where
  | base : History resources state start start [] []
  | words {g units events names} : History resources state start g units events →
      Words.Embeds g.names names → History resources state start {g with names} units events
  | pending {g h units events} {p : modules.source.PendingBody} :
      History resources state start g units events → p ∈ state.deferred.val →
      Marked g h p.body none → History resources state start h units events
  | source {g u h units events unit s root r} :
      History resources state start g units events → unit ∉ units → Recorded state unit s →
      s.region = some r → s.root = some root → r.unit = unit →
      Appended unit s r root g u → Marked u h root (some unit) →
      History resources state start h (units ++ [unit]) events
  | splice {g h units events} {event : modules.source.Splice} :
      History resources state start g units events → event.unit ∈ units →
      (event.cached = true ↔ ∃ e ∈ events, e.unit = event.unit) →
      Replaced resources state event g h →
      History resources state start h units (events ++ [event])

def Acquired (text : Slice U16) (d : raw.Document) (profile : reader.Profile)
    (ops : Slice prelude.Operation)
    (inputs : Option modules.source.Inputs) (l : Loaded) : Prop :=
  ∃ g h v u units,
    graph.Graph.empty = .ok g ∧ lower.append 0#usize text d g = .ok (l.region,h) ∧
    l.document = d ∧ l.root = d.root ∧ CoreView.Members l.region text d.tree h ∧
    prelude.install h ops = .ok (l.prelude,v) ∧ Preserved h v ∧ Catalogue v l.prelude ops ∧
    History (CallerTables.resources inputs) l.modules v u units l.modules.splices.val ∧
    (l.modules.sources.val.map (·.url)).Sublist l.modules.requests.val ∧
    (∀ s ∈ l.modules.sources.val,
      Parsed (CallerTables.resources inputs) u d.diagnostics.capacity profile s) ∧
    Imports l.modules l.region d ∧
    (∀ unit s, Recorded l.modules unit s → (unit ∈ units ↔ s.root.isSome = true)) ∧
    (∀ i j x y, Recorded l.modules i x → Recorded l.modules j y →
      x.url = y.url → x.completed = true → y.completed = true → i = j) ∧
    graph.Graph.slot u .Inferred = .ok (l.deferred.recovery,l.program) ∧
    l.deferred.recovery.val = u.bodies.val.length ∧ Preserved u l.program ∧
    Catalogue l.program l.prelude ops ∧ Words.Identifies l.program.names

end RustM4.SourceImage

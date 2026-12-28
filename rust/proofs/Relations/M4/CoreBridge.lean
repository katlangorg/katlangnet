import Relations.M4.CoreDomain
import Relations.M4.Reservation

/-! Address-based correspondence between the stored M3 declaration and
the clause observation. Unpacking assignments introduce multiple members.
Their generated members are not interpreted as original written clauses. -/

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel RustM3 Lowering

inductive Direct (r : lower.Region) (t : Slice U16) (tree : raw.Tree)
    (g : graph.Graph) (owner : graph.Instance) : raw.Declaration → graph.Member → Prop where
  | property {m : graph.Member} {s rawId pub marker n id} :
    g.members.val[m.val]? =
      some ⟨owner,n,some ⟨r.unit,s⟩,id,pub,Heads.At r marker⟩ →
    Words.Spells g.names n (Words.SourceWord t s) → Edge r.bodies rawId id →
    Direct r t tree g owner (.Property s rawId pub marker) m
  | group {i : raw.Group} {m : graph.Member} {group : raw.Clauses} {head : raw.Clause}
      {xs n} {id : graph.Instance} {a} :
    tree.groups.val[i.val]? = some group → group.branches.val = head::xs →
    g.members.val[m.val]? =
      some ⟨owner,n,some ⟨r.unit,head.name⟩,id,group.public,Heads.At r group.marker⟩ →
    Words.Spells g.names n (Words.SourceWord t head.name) →
    g.bodies.val[id.val]? = some a → Arms r group id a → Marked r g group →
    Direct r t tree g owner (.Clauses i) m

/-- Each slot has a private property at its own written name and span.
Its single row calls a written helper with the hidden holder as sole
argument. The helper has the common packed signature and reads this
slot's name. These are stored edges, including each synthetic site. -/
def Target (r : lower.Region) (t : Slice U16) (g : graph.Graph) (owner : graph.Instance)
    (holder : graph.Name) (packed : graph.Patterns) (b : raw.Binding) (m : graph.Member) : Prop :=
  ∃ (n : graph.Name) (projection helper : graph.Instance) (wrapper binding : graph.Algorithm)
      (call callee arg value : graph.Node) (args : graph.Rows) (rows supply output : alloc.vec.Vec graph.Node),
    g.members.val[m.val]? = some ⟨owner,n,some ⟨r.unit,b.name⟩,projection,false,none⟩ ∧
    Words.Spells g.names n (Words.SourceWord t b.name) ∧
    g.bodies.val[projection.val]? = some wrapper ∧
    g.rows.val[wrapper.output.val]? = some rows ∧ rows.val = [call] ∧
    g.nodes.val[call.val]? = some ⟨.Call callee args,none,none⟩ ∧
    g.nodes.val[callee.val]? = some ⟨.Block helper,none,none⟩ ∧
    g.rows.val[args.val]? = some supply ∧ supply.val = [arg] ∧
    g.nodes.val[arg.val]? = some ⟨.Read holder,none,none⟩ ∧
    g.bodies.val[helper.val]? = some binding ∧ binding.kind = .Written ∧
    binding.parameters = packed ∧
    g.rows.val[binding.output.val]? = some output ∧ output.val = [value] ∧
    g.nodes.val[value.val]? = some ⟨.Read n,none,none⟩

inductive Targets (r : lower.Region) (t : Slice U16) (g : graph.Graph) (owner : graph.Instance)
    (holder : graph.Name) (packed : graph.Patterns) : List raw.Pattern → List graph.Member → Prop where
  | nil : Targets r t g owner holder packed [] []
  | cons {b m ps ms} : Target r t g owner holder packed b m →
    Targets r t g owner holder packed ps ms →
    Targets r t g owner holder packed (.Bind b::ps) (m::ms)

def Unpacked (r : lower.Region) (t : Slice U16) (tree : raw.Tree) (g : graph.Graph)
    (owner : graph.Instance) (serial : Usize) (sigId : raw.Patterns) (body : raw.Body)
    (added : List graph.Member) : Prop :=
  ∃ (v : alloc.vec.Vec raw.Pattern) (m : graph.Member), ∃ ms n id packed,
    tree.patterns.val[sigId.val]? = some v ∧ added = m::ms ∧
    g.members.val[m.val]? = some ⟨owner,n,none,id,false,none⟩ ∧
    Words.Spells g.names n (.synthetic r.unit serial true) ∧ Edge r.bodies body id ∧
    Targets r t g owner n packed v.val ms

inductive Declarations (r : lower.Region) (t : Slice U16) (tree : raw.Tree)
    (g : graph.Graph) (owner : graph.Instance) :
    List raw.Declaration → List graph.Member → Prop where
  | nil : Declarations r t tree g owner [] []
  | cons {p m ps ms} : Direct r t tree g owner p m →
    Declarations r t tree g owner ps ms →
    Declarations r t tree g owner (p::ps) (m::ms)
  | assignment {i j sigId body added ps ms} : Unpacked r t tree g owner i sigId body added →
    Declarations r t tree g owner ps ms →
    Declarations r t tree g owner (.Assignment i j sigId body::ps) (added ++ ms)

def Members (r : lower.Region) (t : Slice U16) (tree : raw.Tree) (g : graph.Graph) : Prop :=
  ∀ (i : raw.Body) s, tree.bodies.val[i.val]? = some s → ∀ (id : graph.Instance) a,
    Edge r.bodies i id → g.bodies.val[id.val]? = some a →
    Declarations r t tree g id s.declarations.val a.properties.val

def Body (r : lower.Region) (tree : raw.Tree) (g : graph.Graph) : Clauses.Lower :=
  fun s a => ∃ fromId toId,
    Storage.Reads tree (.body fromId) (.scope s) ∧ Edge r.bodies fromId toId ∧
    View g (.body toId) (.body a)

def Branch (r : lower.Region) (t : Slice U16) (d : raw.Document) (g : graph.Graph) :=
  Clauses.Branch (Heads.input t d) (Body r d.tree g)

/-- A raw address cannot simultaneously be the body of an unheaded
declaration (or expression block) and a written clause. The two tables
are read before any classification. -/
def FreeForm (r : lower.Region) (tree : raw.Tree) : raw.Form → Prop
  | .Block i => r.bodies.val + i.val ∉ touched r tree tree.bodies.val
  | _ => True

/-- A clause written with braces reuses the body of its sole block.
The obsolete wrapper still exists in the append-only node table, but
that alone is not a second use. Check addresses at the places where
the program reads an expression, including nested arguments and opens. -/
def FreeNode (r : lower.Region) (tree : raw.Tree) (i : raw.Node) : Prop :=
  ∀ e, tree.nodes.val[i.val]? = some e → FreeForm r tree e.form

def FreeRows (r : lower.Region) (tree : raw.Tree) (i : raw.Bundle) : Prop :=
  ∀ v, tree.bundles.val[i.val]? = some v → ∀ n ∈ v.val, FreeNode r tree n

/-- Demand ordinary uses of the bodies a construct actually claims. The
parser reserves a temporary scope for each parenthesis pair. A redundant
group copies the row and leaves that temporary scope without an owner. -/
def FreeBody (r : lower.Region) (tree : raw.Tree) (i : raw.Body) : Prop :=
  ∀ s, tree.bodies.val[i.val]? = some s →
    FreeRows r tree s.opens ∧ FreeRows r tree s.output

def FreeMember (r : lower.Region) (tree : raw.Tree) : raw.Declaration → Prop
  | .Property _ i _ _ =>
      r.bodies.val + i.val ∉ touched r tree tree.bodies.val ∧ FreeBody r tree i
  | _ => True

def FreeArgs (r : lower.Region) (tree : raw.Tree) : Option raw.Bundle → Prop
  | none => True
  | some i => FreeRows r tree i

def FreeChildren (r : lower.Region) (t : raw.Tree) : raw.Form → Prop
  | .Capture b | .List b => FreeRows r t b
  | .Call n b | .Select n b => FreeNode r t n ∧ FreeRows r t b
  | .Dot n _ b fb => FreeNode r t n ∧ FreeArgs r t b ∧ FreeNode r t fb
  | .Grace n _ | .Spread n _ | .Unary _ n | .Comparison n _ => FreeNode r t n
  | .Binary _ i j => FreeNode r t i ∧ FreeNode r t j
  | .Block i => FreeBody r t i
  | .Resolve _ | .Number _ | .Text _ _ | .Boolean _
  | .Empty | .Load | .Placeholder => True

/-- A body is used at the root, in a block, as a property or in a clause.
A bundle used as arguments or in a capture is checked by its own edge. -/
structure SeparateUses (r : lower.Region) (tree : raw.Tree) (root : Option raw.Body) : Prop where
  children : ∀ e ∈ tree.nodes.val, FreeChildren r tree e.form
  links : ∀ v ∈ tree.links.val, ∀ l ∈ v.val, FreeNode r tree l.operand
  rows : ∀ i, root = some i → FreeBody r tree i
  arms : ∀ group ∈ tree.groups.val, ∀ b ∈ group.branches.val, FreeBody r tree b.body
  members : ∀ s ∈ tree.bodies.val, ∀ p ∈ s.declarations.val, FreeMember r tree p

structure Linked (r : lower.Region) (t : Slice U16) (d : raw.Document) (g : graph.Graph) : Prop where
  tables : Rebased r t d g
  shells : ∃ first, Bodies r first d.tree g
  members : Members r t d.tree g
  untouched : ∀ (i : raw.Body) s, d.tree.bodies.val[i.val]? = some s →
    ∀ (j : graph.Instance), Edge r.bodies i j →
    r.bodies.val + i.val ∉ touched r d.tree d.tree.bodies.val → Plain g j

def Projects (r : lower.Region) (t : Slice U16) (d : raw.Document) (g : graph.Graph)
    (tag : Syntax.Family) (arms : List Syntax.Arm) (bs : List KatLang.CondBranch) : Prop :=
  ∃ (m : graph.Member), ∃ p, ∃ (i : raw.Group), ∃ group a,
    Property g m p ∧ d.tree.groups.val[i.val]? = some group ∧
    Storage.family group = tag ∧ g.bodies.val[p.body.val]? = some a ∧
    Arms r group p.body a ∧ Marked r g group ∧ View g (.arms a.arms.val) (.arms bs) ∧
    List.Forall₂ (Branch r t d g) arms bs

end RustM4.CoreView

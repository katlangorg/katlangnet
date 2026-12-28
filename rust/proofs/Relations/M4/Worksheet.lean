import Relations.M4.Spelling
import Relations.M4.Captured
import Relations.Observation

/-! The M2 fragment as positions in a published graph. Each occurrence
keeps its own site. A name resolves at its written occurrence even if
rewriting gave its parameter use a new node. All indices below are
table reads and all lists are compared in order. Compare binders with
uses in the initial graph g. Its dictionary survives in the published
program, which may have interned additional names. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel

def Bundle (g : graph.Graph) (id : graph.Rows) (nodes : List graph.Node) : Prop :=
  ∃ v, g.rows.val[id.val]? = some v ∧ v.val = nodes

def Here (s : Option graph.Site) (span : source.Span) : Prop :=
  ∃ site, s = some site ∧ site.unit = 0#usize ∧ site.span = span

inductive Atom : graph.Term → syntax.Literal → Prop where
  | empty : Atom .Empty .Empty
  | boolean (b : Bool) : Atom (.Boolean b) (.Boolean b)

def Origin (a : Analysis) (n i : graph.Node) (r : «structure».Resolution) : Prop :=
  ∃ p ref, a.map.places.val[n.val]? = some p ∧ p.origin = .Written i ∧
    a.facts.references.val[i.val]? = some ref ∧ ref.resolution = r

def Target (a : Analysis) (m : graph.Member) (n : graph.Node) : Prop :=
  ∃ p x i, a.program.members.val[m.val]? = some p ∧ a.program.nodes.val[n.val]? = some x ∧
    x.term = .Read p.name ∧ Origin a n i (.Direct m)

def Word (t : RustM2.Text) (g : graph.Graph) (n : graph.Name) (s : source.Span) : Prop :=
  Words.Spells g.names n (Words.SourceWord t s)

def Binder (t : RustM2.Text) (g : graph.Graph) (p : graph.Pattern)
    (w : syntax.Parameter) : Prop :=
  ∃ b, p.kind = .Bind b ∧ Here p.written w.name ∧ Word t g b.name w.name ∧
    b.mode = (if w.collecting then .Collecting else .Normal)

def Use (t : RustM2.Text) (g : graph.Graph) (a : Analysis) (m : graph.Member) (n : graph.Node)
    (wordId : graph.Name) (s : source.Span) : Prop :=
  ∃ p proc i x l hit, a.program.members.val[m.val]? = some p ∧
    a.program.bodies.val[p.body.val]? = some proc ∧ Origin a n i (.Parameter p.body) ∧
    a.program.nodes.val[i.val]? = some x ∧ x.term = .Read wordId ∧ Word t g wordId s ∧
    a.scopes.levels.val[p.body.val]? = some l ∧
    Ownership.Entry a.scopes.captures (Access.binderHead l proc) wordId hit

inductive Leaf (t : RustM2.Text) (g : graph.Graph) (a : Analysis) (m : graph.Member) (n : graph.Node) :
    Bool → graph.Term → syntax.Term → Prop where
  | constant {role term v} : Atom term v → Leaf t g a m n role term (.Literal v)
  | read {wordId s} : Use t g a m n wordId s → Leaf t g a m n false (.Parameter wordId) (.Reference s)
  | nested {callee ids s} : Target a m callee → Bundle a.program ids [] →
      Leaf t g a m n true (.Call callee ids) (.Nullary s)

def Expr (t : RustM2.Text) (g : graph.Graph) (a : Analysis) (m : graph.Member) (role : Bool)
    (n : graph.Node) (w : syntax.Expression) : Prop :=
  ∃ x, a.program.nodes.val[n.val]? = some x ∧ Here x.extent w.span ∧ Leaf t g a m n role x.term w.term

def Supply (t : RustM2.Text) (g : graph.Graph) (a : Analysis) (m : graph.Member) (n : graph.Node)
    (w : syntax.Argument) : Prop :=
  if w.spread then ∃ x child site, a.program.nodes.val[n.val]? = some x ∧
    x.term = .Spread child (some site) ∧ Expr t g a m true child w.expression
  else Expr t g a m true n w.expression

def Application (t : RustM2.Text) (g : graph.Graph) (a : Analysis) (m : graph.Member) (row : graph.Node)
    (w : syntax.Application) : Prop :=
  ∃ p proc params item call callee args nodes,
    a.program.members.val[m.val]? = some p ∧ a.program.bodies.val[p.body.val]? = some proc ∧
    Here p.site w.name ∧ Word t a.program p.name w.name ∧ p.marker = none ∧
    proc.kind = .Written ∧ proc.pending = false ∧ proc.block = false ∧
    proc.properties.val = [] ∧ Bundle a.program proc.opens [] ∧ proc.module = none ∧
    a.program.patterns.val[proc.parameters.val]? = some params ∧
    List.Forall₂ (Binder t g) params.val w.parameters.val ∧
    Bundle a.program proc.output [item] ∧ Expr t g a m false item w.body ∧
    a.program.nodes.val[row.val]? = some call ∧ Here call.site w.site ∧
    call.term = .Call callee args ∧ Target a m callee ∧
    a.program.rows.val[args.val]? = some nodes ∧
    List.Forall₂ (Supply t g a m) nodes.val w.arguments.val

def Content (t : RustM2.Text) (g : graph.Graph) (a : Analysis) (root : graph.Algorithm) (row : graph.Node) :
    syntax.Worksheet → Prop
  | .Literal v => root.properties.val = [] ∧
      ∃ x, a.program.nodes.val[row.val]? = some x ∧ Atom x.term v
  | .Application w => ∃ m, root.properties.val = [m] ∧ Application t g a m row w

def Presents (t : RustM2.Text) (g : graph.Graph) (a : Analysis) (w : syntax.Worksheet) : Prop :=
  Words.Embeds g.names a.program.names ∧
  ∃ id root ps row, a.root = some id ∧ a.program.bodies.val[id.val]? = some root ∧
    root.pending = false ∧ Bundle a.program root.opens [] ∧
    a.program.patterns.val[root.parameters.val]? = some ps ∧ ps.val = [] ∧
    Bundle a.program root.output [row] ∧ Content t g a root row w

end RustM4.Sheet

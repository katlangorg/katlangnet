import Relations.Observation

/-! The embedding of M2 worksheets into raw, ordered syntax. Arena positions
are existential. Each edge must reach its own kind, preserved spelling,
extent and ordered children. These are data relations only. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel RustM2

def Fields (t : raw.Tree) (b : raw.Bundle) (xs : List raw.Node) : Prop :=
  ∃ v, t.bundles.val[b.val]? = some v ∧ v.val = xs

def Node (t : raw.Tree) (n : raw.Node) (f : raw.Form) (s written : Span) : Prop :=
  ∃ chain, t.nodes.val[n.val]? = some ⟨f,some s,some written,chain⟩

def Name (t : raw.Tree) (n : raw.Node) (s : Span) := Node t n (.Resolve s) s s

def constant : syntax.Literal → raw.Form
  | .Empty => .Empty
  | .Boolean b => .Boolean b

inductive Expression (t : raw.Tree) : Bool → raw.Node → syntax.Expression → Prop where
  | literal {arg n v s} : Node t n (constant v) s s → Expression t arg n ⟨.Literal v,s⟩
  | param {n id s} : Node t n (.Resolve id) id s → Expression t false n ⟨.Reference id,s⟩
  | call {n callee args id s} :
    Node t n (.Call callee args) s s → Name t callee id → Fields t args [] →
    Expression t true n ⟨.Nullary id,s⟩

inductive Argument (t : raw.Tree) : raw.Node → syntax.Argument → Prop where
  | one {n e} : Expression t true n e → Argument t n ⟨e,false⟩
  | spread {n e m marker s} : Expression t true m e →
    Node t n (.Spread m marker) s s → Argument t n ⟨e,true⟩

inductive Parameter : raw.Pattern → syntax.Parameter → Prop where
  | fixed {s} : Parameter (.Bind ⟨s,.Fixed⟩) ⟨s,false⟩
  | collect {s star} : Parameter (.Bind ⟨s,.Collect star⟩) ⟨s,true⟩

def Formals (t : raw.Tree) (id : raw.Patterns) (ps : List syntax.Parameter) : Prop :=
  ∃ v, t.patterns.val[id.val]? = some v ∧ List.Forall₂ Parameter v.val ps

def Actuals (t : raw.Tree) (id : raw.Bundle) (args : List syntax.Argument) : Prop :=
  ∃ ns, Fields t id ns ∧ List.Forall₂ (Argument t) ns args

def Scope (t : raw.Tree) (id : raw.Body) (decls : List raw.Declaration) (row : raw.Node) : Prop :=
  ∃ s, t.bodies.val[id.val]? = some s ∧ s.written_block = false ∧
    Fields t s.opens [] ∧ s.declarations.val = decls ∧ Fields t s.output [row]

structure Branch (t : raw.Tree) (c : raw.Clause) (a : syntax.Application) : Prop where
  id : c.name = a.name
  visibility : c.public = false
  output : c.marker = none
  intact : c.recovered = false
  parameters : Formals t c.parameters a.parameters.val
  row : ∃ n, Scope t c.body [] n ∧ Expression t false n a.body

def Group (t : raw.Tree) (id : raw.Group) (a : syntax.Application) : Prop :=
  ∃ g c, t.groups.val[id.val]? = some g ∧ g.grouping = .Ordinary ∧ g.marker = none ∧
    g.public = false ∧ g.branches.val = [c] ∧ Branch t c a

def Invocation (t : raw.Tree) (n : raw.Node) (a : syntax.Application) : Prop :=
  ∃ callee args, Node t n (.Call callee args) a.site a.site ∧ Name t callee a.callee ∧
    Actuals t args a.arguments.val

inductive Root (t : raw.Tree) (b : raw.Body) : syntax.Worksheet → Prop where
  | literal {n v s} : Scope t b [] n → Node t n (constant v) s s → Root t b (.Literal v)
  | call {id n a} : Scope t b [.Clauses id] n → Group t id a → Invocation t n a →
    Root t b (.Application a)

def Represents (doc : raw.Document) (w : syntax.Worksheet) : Prop :=
  ∃ b, doc.root = some b ∧ Root doc.tree b w

def Fault : diagnostics.Problem → Span → diagnostics.Diagnostic :=
  fun p s => ⟨.Syntax p,some s,.Error⟩

/-- An M2 derivation describes the whole recovered prefix on both
historically diagnosed families. No arbitrary tree is consumed on error. -/
def Image (doc : raw.Document) (p : Parsed) : Prop :=
  doc.diagnostics.dropped = none ∧
  match issueFor p with
  | none => doc.diagnostics.errors.val = 0 ∧ doc.diagnostics.prefix.val = [] ∧
      Represents doc p.worksheet
  | some (.UnexpectedToken s) => doc.diagnostics.errors.val = 1 ∧
      doc.diagnostics.prefix.val = [Fault (.Unexpected .RParen) s]
  | some (.InvalidCollectingBinding s) => doc.diagnostics.errors.val = 1 ∧
      doc.diagnostics.prefix.val = [Fault .MultipleCollectors s]
  | some (.Source _) => False

def Preservation : Prop := ∀ t p, Input t p →
  ∃ doc, parser.parse t lexer.MAX_NOTICES .Native = .ok doc ∧ Image doc p

end RustM3.Fragment

import Relations.Embedding

/-! Characterize the raw data consumed by the ordinary execution path.
The narrower M2 embedding also constrains every extra span and the
private original declaration. The projection forgets visibility, raw
chain weights and irrelevant locations. Kept locations describe both
the callee's spelling and the full written argument. This relation is
defined for any document, including a fabricated or unreachable tree. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2 RustM3.Fragment

def FormAt (t : raw.Tree) (n : raw.Node) (f : raw.Form) : Prop :=
  ∃ x, t.nodes.val[n.val]? = some x ∧ x.form = f

def Written (t : raw.Tree) (n : raw.Node) (f : raw.Form) (s : Span) : Prop :=
  ∃ x, t.nodes.val[n.val]? = some x ∧ x.form = f ∧ x.written = some s

inductive Term (t : raw.Tree) : Bool → raw.Node → syntax.Expression → Prop where
  | literal {arg n v s} : Written t n (constant v) s → Term t arg n ⟨.Literal v,s⟩
  | param {n id s} : Written t n (.Resolve id) s → Term t false n ⟨.Reference id,s⟩
  | call {n callee args id s} :
    Written t n (.Call callee args) s → FormAt t callee (.Resolve id) → Fields t args [] →
    Term t true n ⟨.Nullary id,s⟩

inductive Slot (t : raw.Tree) : raw.Node → syntax.Argument → Prop where
  | one {n e} : Term t true n e → Slot t n ⟨e,false⟩
  | spread {n e m marker} : Term t true m e →
    FormAt t n (.Spread m marker) → Slot t n ⟨e,true⟩

def Slots (t : raw.Tree) (b : raw.Bundle) (args : List syntax.Argument) : Prop :=
  ∃ ns, Fields t b ns ∧ List.Forall₂ (Slot t) ns args

def Row (t : raw.Tree) (id : raw.Body) (decls : List raw.Declaration) (row : raw.Node) : Prop :=
  ∃ s, t.bodies.val[id.val]? = some s ∧ Fields t s.opens [] ∧
    s.declarations.val = decls ∧ Fields t s.output [row]

/-- Ordinary grouping is already an input fact. Only this first clause
supplies a body. The separate grouping law must ensure there is no
second clause in such a group on the parser's output. -/
def Procedure (t : raw.Tree) (id : raw.Group) (a : syntax.Application) : Prop :=
  ∃ g c item, t.groups.val[id.val]? = some g ∧ g.grouping = .Ordinary ∧ g.marker = none ∧
    g.branches.val[0]? = some c ∧ c.name = a.name ∧ Formals t c.parameters a.parameters.val ∧
    Scope t c.body [] item ∧ Term t false item a.body

def Applied (t : raw.Tree) (n : raw.Node) (a : syntax.Application) : Prop :=
  ∃ x callee args, t.nodes.val[n.val]? = some x ∧ x.form = .Call callee args ∧ x.span = some a.site ∧
    FormAt t callee (.Resolve a.callee) ∧ Slots t args a.arguments.val

inductive Output (t : raw.Tree) (b : raw.Body) : syntax.Worksheet → Prop where
  | literal {n v} : Row t b [] n → FormAt t n (constant v) → Output t b (.Literal v)
  | call {id n a} : Row t b [.Clauses id] n → Procedure t id a → Applied t n a →
    Output t b (.Application a)

def View (doc : raw.Document) (w : syntax.Worksheet) : Prop :=
  ∃ b, doc.root = some b ∧ Output doc.tree b w

def Sound : Prop := ∀ d w, syntax.project d = .ok (.Ok w) → View d w

def Exact : Prop := ∀ d w, syntax.project d = .ok (.Ok w) ↔ View d w

end RustM3.Projection

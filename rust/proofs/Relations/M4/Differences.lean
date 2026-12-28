import Relations.M4.Errors
import Relations.M4.Ownership

/-! Compare every later occurrence with its first, in traversal order.
Compare written bodies. A member entry refers to its own declaration and
parent wiring. It does not recursively copy the child's entire written body
into the parent. The class indices below are structural equivalence classes
in a single encoding. Each sort uses its own observation. -/

namespace RustM4.Written

open Aeneas.Std katlang_kernel

inductive Form where
  | rows (parameters output : Usize)
  | family (branches : Usize)
  | link (target : Usize) (reference : Bool)

structure Occurrence where
  id : graph.Instance
  identity : graph.Identity
  members : Usize
  opens : Usize
  form : Form

def bodyDifference : Form → Form → Option admission.Field
  | .rows x a, .rows y b =>
    if x ≠ y then some .Parameters else if a ≠ b then some .Output else none
  | .family bs, .family cs => if bs = cs then none else some .Branches
  | .link .., .link .. => none
  | _, _ => some .Kind

def difference (a b : Occurrence) : Option admission.Field :=
  match a.form,b.form with
  | .link t x,.link u y =>
    if t ≠ u then some .AliasTarget else
    if x ≠ y then some .AliasKind else
    if a.opens ≠ b.opens then some .AliasOpens else
    if a.members ≠ b.members then some .AliasDeclarations else none
  | f,h =>
    if a.members ≠ b.members then some .Declarations else
    if a.opens ≠ b.opens then some .Opens else bodyDifference f h

def reference (seen : List Occurrence) (key : graph.Identity) :=
  seen.find? (fun o => o.identity == key)

def compareWith (seen : List Occurrence) (b : Occurrence) : Option admission.Conflict := do
  let a ← reference seen b.identity
  let k ← difference a b
  some ⟨a.id,b.id,k⟩

def differences (seen : List Occurrence) : List Occurrence → List admission.Conflict
  | [] => []
  | b::bs => (compareWith seen b).toList ++ differences (seen ++ [b]) bs

def rank : admission.Field → Nat
  | .AliasTarget => 0
  | .AliasKind | .AliasOpens | .AliasDeclarations => 1
  | .Declarations => 2
  | .Opens => 3
  | .Kind | .Parameters | .Output | .Branches => 4

def selected (cs : List admission.Conflict) : Option admission.Conflict :=
  [0,1,2,3,4].findSome? fun n => cs.find? (fun c => rank c.field == n)

def Class (t : admission.written.Shapes) (tag index value : Usize) :=
  Ownership.Entry t.table tag index value

inductive Reading (t : admission.written.Shapes) (id : graph.Instance)
    (a : graph.Algorithm) : Form → Prop where
  | user {p r} :
    (a.kind = .Inferred ∨ a.kind = .Written ∨ a.kind = .Branch) →
    Class t 2#usize a.parameters p → Class t 1#usize a.output r →
    Reading t id a (.rows p r)
  | family {s} : a.kind = .Family → Class t 4#usize id s → Reading t id a (.family s)
  | link {s q ref runtime} : a.kind = .Alias s ref runtime → Class t 0#usize s q →
    Reading t id a (.link q ref)

structure Stored (g : graph.Graph) (t : admission.written.Shapes)
    (i : graph.Instance) (o : Occurrence) : Prop where
  address : i = o.id
  contents : ∃ a, g.bodies.val[i.val]? = some a ∧ a.identity = o.identity ∧
    Class t 3#usize i o.members ∧ Class t 1#usize a.opens o.opens ∧ Reading t i a o.form

def First (seen : List Occurrence) (t : scope.Index graph.Instance) : Prop :=
  ∀ n id, Ownership.Entry t n 0#usize id ↔ (reference seen n).map (·.id) = some id

end RustM4.Written

import Relations.M4.MemberOrder

/-! A bound for the declaration pass. Each direct member costs at
most one entry per table. An assignment has a holder and two pattern
lists, then two bodies, four term nodes and three bundles per target.
Count the interning and insertion actions separately so each action
can spend a unit even when several distinct tables grow. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel

def cost (tree : raw.Tree) : raw.Declaration → Nat
  | .Assignment _ _ id _ =>
    match tree.patterns.val[id.val]? with
    | some v => 4 + 12*v.val.length
    | none => 4
  | _ => 1

def demand (tree : raw.Tree) (ds : List raw.Declaration) : Nat := (ds.map (cost tree)).sum

def total (tree : raw.Tree) (ss : List raw.Scope) : Nat :=
  (ss.map fun s => demand tree s.declarations.val).sum

def writes (r : lower.Region) (tree : raw.Tree) : raw.Declaration → List Nat
  | .Clauses i =>
    match tree.groups.val[i.val]? with
    | some group => targets r group.branches.val
    | none => []
  | _ => []

def edits (r : lower.Region) (tree : raw.Tree) (ds : List raw.Declaration) :=
  ds.flatMap (writes r tree)

def touched (r : lower.Region) (tree : raw.Tree) (ss : List raw.Scope) :=
  ss.flatMap (fun s => edits r tree s.declarations.val)

def Flat (t : Slice U16) : raw.Pattern → Prop
  | .Bind b => Words.Within t b.name
  | _ => False

inductive ValidMember (r : lower.Region) (t : Slice U16) (tree : raw.Tree) (bound : Nat) :
    raw.Declaration → Prop where
  | single {s} {b : raw.Body} {pub marker} :
    Words.Within t s → r.bodies.val + b.val < bound →
    ValidMember r t tree bound (.Property s b pub marker)
  | family {i : raw.Group} {g : raw.Clauses} {head : raw.Clause} {cs} :
    tree.groups.val[i.val]? = some g → g.branches.val = head::cs →
    Words.Within t head.name → (g.grouping = .Ordinary → cs = []) →
    Addresses r bound g.branches.val → ValidMember r t tree bound (.Clauses i)
  | assignment {i j} {p : raw.Patterns} {b : raw.Body} {v} :
    tree.patterns.val[p.val]? = some v → (∀ x ∈ v.val, Flat t x) →
    r.bodies.val + b.val < bound → ValidMember r t tree bound (.Assignment i j p b)

structure Space (g : graph.Graph) (n : Nat) : Prop where
  words : g.names.words.val.length + n ≤ Usize.max
  nodes : g.nodes.val.length + n ≤ Usize.max
  rows : g.rows.val.length + n ≤ Usize.max
  patterns : g.patterns.val.length + n ≤ Usize.max
  members : g.members.val.length + n ≤ Usize.max
  bodies : g.bodies.val.length + n ≤ Usize.max
  identities : g.next_identity.val + n ≤ Usize.max

structure Budget (u : graph.Unit) (g : graph.Graph) (t : Slice U16) (d : raw.Document) : Prop where
  tables : FitsTables u g t d
  slots : FitsBodies (baseOf u g) g.next_identity.val d.tree
  members : ∀ s ∈ d.tree.bodies.val, ∀ p ∈ s.declarations.val,
    ValidMember (baseOf u g) t d.tree (g.bodies.val.length + d.tree.bodies.val.length) p
  separate : (touched (baseOf u g) d.tree d.tree.bodies.val).Nodup
  reserve : Space g (d.tree.nodes.val.length + headCount d + d.tree.bundles.val.length +
    d.tree.patterns.val.length + d.tree.bodies.val.length + total d.tree d.tree.bodies.val)

end RustM4.Lowering

import Relations.M4.Cardinality

/-! A row certificate is an observation of one immutable arena. The
identity of the declaration alone does not identify a usable row map.
Within that arena an index names one vector for the entire observation. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel

def Current (r : exposure.rows.RowInputs) (root : graph.Instance) (a : graph.Algorithm) : Prop :=
  root = r.root ∧ a.identity = r.identity ∧ a.opens = r.opens ∧
  a.output = r.output ∧ a.parameters = r.parameters ∧
  a.kind = .Inferred ∧ a.properties.val = r.properties.val

def First {α : Type} (xs : List (List α)) (i : Nat) (names : List α) : Prop :=
  xs[i]? = some names ∧ names ≠ [] ∧ ∀ j, j < i → xs[j]? = some []

def inOrder (signature : List graph.Name) (needed : graph.Name → Bool) : List graph.Name :=
  signature.filter needed

/-- Each row's set of necessities is independent of traversal order,
duplication in the use graph and the runtime demand path. The signature
supplies the ordering of the selected names. -/
def Required (signature : List graph.Name) (need : Nat → graph.Name → Bool)
    (size : Nat) (xs : List (List graph.Name)) : Prop :=
  signature.Nodup ∧ xs.length = size ∧
  ∀ i, i < size → xs[i]? = some (inOrder signature (need i))

abbrev Columns := graph.Name → List Nat
abbrev Needs := List exposure.Need

def keysOf (xs : Needs) := xs.map fun x => (x.owner,x.name)

def refers (flow : exposure.Flow) (root : graph.Instance) (row : Nat)
    (n : graph.Name) : Bool :=
  match flow.row_slots.val[row]? with
  | none => false
  | some slot =>
    match flow.sets.val[slot.val]? with
    | none => false
    | some s => decide ((root,n) ∈ keysOf s.needs.val)

def ValidRows (flow : exposure.Flow) : Prop :=
  ∀ slot ∈ flow.row_slots.val, ∃ s, flow.sets.val[slot.val]? = some s ∧
    (keysOf s.needs.val).Nodup

def written (r : exposure.rows.RowInputs) (spell : graph.Name → KatLang.Ident) :
    KatLang.RootRowInputs :=
  r.names.val.map (fun v => v.val.map spell)

end RustM4.Rows

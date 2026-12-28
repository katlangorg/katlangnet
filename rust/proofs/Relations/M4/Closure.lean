import Relations.M4.Ancestry
import Relations.M4.Ownership

/-! Exposure is the least closed set of (slot,owner,name) facts.
A cycle needs a seed. In particular a cycle of transparent reads cannot
justify either a new name or a change of binding identity. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership

abbrev Need := exposure.Need
abbrev Slot := exposure.Slot
abbrev Flow := exposure.Flow
abbrev Port := exposure.Set
abbrev Job := Slot × Need
abbrev Map := scope.Index Usize

structure Network where
  levels : Levels
  paths : Site
  ports : List Port
  keys : Map
  rows : List Slot

def Known (t : Map) (n : Need) (k : Usize) := Entry t n.owner n.name k

def Holds (ps : List Port) (i : Slot) (n : Need) : Prop :=
  ∃ p, ps[i.val]? = some p ∧ n ∈ p.needs.val

def Permitted (d : Network) (i : Slot) (n : Need) : Prop :=
  ∃ p, d.ports[i.val]? = some p ∧ allowed d.paths d.levels p.filter n = true

def Reads (d : Network) (i j : Slot) : Prop :=
  ∃ p, d.ports[i.val]? = some p ∧ j ∈ p.readers.val

inductive Reaches (d : Network) : Slot → Need → Prop where
  | seed {i n} : Holds d.ports i n → Reaches d i n
  | transfer {i j n} : Reaches d i n → Reads d i j → Permitted d j n → Reaches d j n

def Fixed (d : Network) (f : Flow) : Prop :=
  ∀ i n, Holds f.sets.val i n ↔ Reaches d i n

structure Routed (d : Network) : Prop where
  ancestry : Tree d.levels d.paths
  captured : ∀ i ∈ d.rows, i.val < d.ports.length
  filters : ∀ i : Slot, ∀ p, d.ports[i.val]? = some p → ValidFilter d.levels p.filter
  readers : ∀ i j, Reads d i j → j.val < d.ports.length
  keysOf : ∀ i n, Holds d.ports i n → ∃ k, Known d.keys n k
  distinct : ∀ a b k, Known d.keys a k → Known d.keys b k → a = b

end RustM4.Access

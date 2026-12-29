import Proofs.M4.ShellBudget

/-! A group index is held by a pending scope until the parser
finishes that scope. At publication the index moves into a declaration.
Keep both lists, including rights suspended under nested callbacks. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

def posted : raw.Declaration → List Nat
  | .Clauses i => [i.val]
  | _ => []

def filed (s : raw.Scope) := s.declarations.val.flatMap posted

def published (a : raw.Tree) := a.bodies.val.flatMap filed

def Legible (t : Units) (g : raw.Clauses) := ∀ c ∈ g.branches.val,
  Words.Within t c.name ∧ c.parameters.val < Usize.max

def Editing (t : Units) (gs : List raw.Clauses) (j : Nat) :=
  ∃ g, gs[j]? = some g ∧ Legible t g ∧ g.grouping = .Conditional

def Complete (t : Units) (gs : List raw.Clauses) (j : Nat) :=
  ∃ g head cs, gs[j]? = some g ∧ Legible t g ∧ g.branches.val = head :: cs ∧
    (g.grouping = .Ordinary → cs = [])

def Word (t : Units) : raw.Declaration → Prop
  | .Property spelling .. => Words.Within t spelling
  | _ => True

structure Contents (t : Units) (a : raw.Tree) (ids : List Nat) : Prop where
  distinct : (ids ++ published a).Nodup
  editing : ∀ j ∈ ids, Editing t a.groups.val j
  complete : ∀ j ∈ published a, Complete t a.groups.val j
  words : ∀ s ∈ a.bodies.val, ∀ x ∈ s.declarations.val, Word t x

abbrev Directory := List Table

def order (ts : Directory) (i : Nat) := match ts[i]? with
  | some tab => tab.order.val.map (fun i : raw.Group => i.val)
  | none => []

def Indexed (tab : Table) := ∀ x ∈ tab.symbols.val, ∀ j, x.group = some j → j ∈ tab.order.val

def SortedSlots (ts : Directory) := ∀ tab ∈ ts, Indexed tab

def key : Action → List Nat
  | .Body (.Scope k) => [k.table.val]
  | _ => []

def levels (xs : List Action) := xs.flatMap key

def active (ts : Directory) (xs : List Action) := (levels xs).flatMap (order ts)

def Next (t : Units) (ts : Directory) (xs : List Action) : Action → Prop
  | .Body (.Scope k) => k.table.val < ts.length ∧ k.table.val ∉ levels xs
  | .Body (.Property _ spelling ..) => Words.Within t spelling
  | .Body (.Head h) => h.parameters.val < Usize.max ∧ h.table.val ∈ levels xs
  | .Body (.Clause c) => c.start.parameters.val < Usize.max ∧ c.group.val ∈ active ts xs
  | _ => True

def Scheduled (t : Units) (ts : Directory) : List Action → Prop
  | [] => True
  | x :: xs => Next t ts xs x ∧ Scheduled t ts xs

structure Account (t : Units) (a : raw.Tree) (ts : Directory) (xs : List Action) : Prop where
  slots : SortedSlots ts
  tasks : Scheduled t ts xs
  written : Contents t a (active ts xs)

def State (t : Units) (a : raw.Tree) (ts : Directory) (s : Stack) :=
  ∃ xs, Machine.Pending s xs ∧ Account t a ts xs

def Before (t : Units) (a : raw.Tree) (ts : Directory) (s : Stack) (x : Action) :=
  ∃ xs, Machine.Pending s xs ∧ Account t a ts (x :: xs)

end RustM4.ParserRoom.Registry

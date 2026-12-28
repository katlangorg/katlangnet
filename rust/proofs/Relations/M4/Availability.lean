import Relations.M4.Patterns
import Relations.M4.Levels

/-! A closed consumer may use only parameter bindings in its lexical
environment. The list of missing names uses first occurrence in the
target's patterns, including the contents of nested groups. -/

namespace RustM4.Roles

open Aeneas.Std katlang_kernel Ownership

def closed : graph.Definition → Bool
  | .Written | .Branch => true
  | _ => false

def supplied : KatLang.OwnedDeclaration → Bool
  | .parameter _ => true
  | _ => false

def absent (spell : Spell) (levels : List KatLang.OwnerLevel) (n : graph.Name) : Bool :=
  !supplied (KatLang.selectOwnedDeclaration levels (spell n))

def available : Option scope.Declaration → Bool
  | some (.Parameter _ _) => true
  | _ => false

def lacking (spell : Spell) (levels : List KatLang.OwnerLevel) (ps : List graph.Pattern) :=
  (Patterns.binders ps).filter (absent spell levels)

structure Group (g : graph.Graph) (id : graph.Patterns) (xs : List graph.Pattern) : Prop where
  located : ∃ v, g.patterns.val[id.val]? = some v ∧ Patterns.Expansion g v.val xs
  bound : xs.length < Usize.max

/-- Each inspected binder costs one read, including a repeated binder.
The first unsupplied name ends the search. -/
def inspections (spell : Spell) (levels : List KatLang.OwnerLevel) : List graph.Pattern → Nat
  | [] => 0
  | p :: ps =>
    match Patterns.capture p with
    | none => inspections spell levels ps
    | some n => if absent spell levels n then 1 else inspections spell levels ps + 1

structure Bill (m t : budget.Meter) (reads : Nat) : Prop where
  fixed : t = {m with reads := t.reads, failure := t.failure}
  count : t.reads.val = m.reads.val + min reads (m.max_reads.val - m.reads.val)
  stop : t.failure = if m.max_reads.val - m.reads.val < reads then some (.Reads m.max_reads)
    else none

end RustM4.Roles

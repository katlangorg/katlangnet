import Relations.M4.Ownership

/-! A lexical stack is determined by the static parent links. A strict
rank on those links suffices, independent of the order of allocations.
The declaration sets come from the stored keys, including all names,
independent of which name is subsequently requested. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

abbrev Spell := graph.Name → KatLang.Ident

def column (key : catalog.Key) (owner : Usize) : Option graph.Name :=
  match key.symbols.val, key.coefficients.val with
  | [i,n], [] => if i = owner then some n else none
  | _, _ => none

def names {α : Type} (t : scope.Index α) (owner : Usize) (spell : Spell) : List KatLang.Ident :=
  (t.keys.keys.val.filterMap (fun key => column key owner)).map spell

def liftLevel (s : scope.Scopes) (spell : Spell) (mode : scope.Chain) (id : graph.Instance)
    (level : scope.Level) : KatLang.OwnerLevel :=
  { parameters :=
      match mode, level.ingress with
      | .OpenHead, some .Root => []
      | _, _ => names s.captures level.signature spell ++ names s.inferred id spell
    properties := names s.properties id spell }

structure Ranked (s : scope.Scopes) (height : graph.Instance → Nat) : Prop where
  link : ∀ (i : graph.Instance) (a : scope.Level), s.levels.val[i.val]? = some a → ∀ p, a.parent = some p →
    p.val < s.levels.val.length ∧ height p < height i

inductive Parents (s : scope.Scopes) (spell : Spell) (mode : scope.Chain) :
    Option graph.Instance → List KatLang.OwnerLevel → Prop where
  | done : Parents s spell mode none []
  | next {i : graph.Instance} {a : scope.Level} {rest} : s.levels.val[i.val]? = some a → Parents s spell mode a.parent rest →
      Parents s spell mode (some i) (liftLevel s spell mode i a :: rest)

end RustM4.Ownership

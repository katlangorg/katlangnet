import Generated.KatlangKernel
import KatLang

/-! Binding identity and level order. A chain is read out of a source
arena, never out of the result of a lookup. Ancestors are followed by
handle. Only a callable chain omits root parameters. A signature can be
shared by many owners without making any two of their binders identical. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def Entry {α : Type} (table : scope.Index α) (a b : Usize) (v : α) : Prop :=
  ∃ (i : Nat) (k : catalog.Key), table.keys.keys.val[i]? = some k ∧
    k.symbols.val = [a,b] ∧ k.coefficients.val = [] ∧ table.entries.val[i]? = some v

def Exact {α : Type} (table : scope.Index α) (a b : Usize) (answer : Option α) : Prop :=
  ∀ v, answer = some v ↔ Entry table a b v

structure Row where
  id : graph.Instance
  data : scope.Level
  formal : Option scope.Binding
  inferred : Option scope.Binding
  member : Option graph.Member
  core : KatLang.OwnerLevel

def parameter (mode : scope.Chain) (r : Row) : Option scope.Binding :=
  match mode, r.data.ingress with
  | .OpenHead, some .Root => none
  | _, _ => r.formal.or r.inferred

structure Represents (s : scope.Scopes) (n : graph.Name) (word : KatLang.Ident)
    (mode : scope.Chain) (r : Row) : Prop where
  read : s.levels.val[r.id.val]? = some r.data
  declared : Exact s.captures r.data.signature n r.formal
  promoted : Exact s.inferred r.id n r.inferred
  bound : Exact s.properties r.id n r.member
  param : (r.core.parameters.contains word) = (parameter mode r).isSome
  prop : (r.core.properties.contains word) = r.member.isSome

inductive Chain (s : scope.Scopes) (n : graph.Name) (word : KatLang.Ident)
    (mode : scope.Chain) : Option graph.Instance → List Row → Prop where
  | endOf : Chain s n word mode none []
  | cons {r rs} : Represents s n word mode r → Chain s n word mode r.data.parent rs →
      Chain s n word mode (some r.id) (r :: rs)

/-- Reading the level chosen by the canonical judgment also recovers the
particular pattern or property there. The suffix index is relative to the
supplied offset, which changes by one on every caller-to-parent step. -/
def project (rs : List Row) (mode : scope.Chain) (base : Nat) :
    KatLang.OwnedDeclaration → Option scope.Declaration
  | .none => none
  | .parameter j => do
    let r ← rs[j-base]?
    let b ← parameter mode r
    return .Parameter r.id b
  | .property j => do
    let r ← rs[j-base]?
    let m ← r.member
    return .Property r.id m

def judgment (rs : List Row) (mode : scope.Chain) (word : KatLang.Ident) :=
  project rs mode 0 (KatLang.selectOwnedDeclaration (rs.map Row.core) word)

end RustM4.Ownership

import Relations.M4.PublicationOrder
import KatLang

namespace RustM4.Access

open Aeneas.Std katlang_kernel
namespace NSD
abbrev Located := KatLang.NavigationSourceDomain.Located
abbrev Pair := KatLang.NavigationSourceDomain.Requirement
abbrev Reader := KatLang.NavigationSourceDomain.Stack
abbrev Reason := KatLang.NavigationSourceDomain.NeverPassingRead
abbrev Site := KatLang.NavigationSourceDomain.NeverPassingSite
end NSD

abbrev Spell := graph.Name → KatLang.Ident

def member (spell : Spell) (r : Requirement) : NSD.Pair := (spell r.name, r.depth.val)

def declaredAt (l : NSD.Located) : List NSD.Pair :=
  match l.prop with
  | none => []
  | some p => KatLang.NavigationSourceDomain.declared l.stack p

def outsideReader (reader : Path) (r : Requirement) : Bool :=
  (distance r.owner reader).isNone

def charge (inner : NSD.Reader) (spell : Spell) (reader : Path) (r : Requirement) : List NSD.Pair :=
  match distance r.owner reader with
  | none => []
  | some pos => if pos < inner.length then [] else [(spell r.name,pos-inner.length)]

/-- The selected member's declaration and reader can have different
paths. Only the identity of the physical owner relates their positions. -/
def Rebased (declaring reader : Path) (l : NSD.Located) :=
  ∀ (k : Nat) (i : graph.Instance), declaring[k]? = some (some i) →
    l.map[k]?.join = distance i reader

structure Mapped (l : NSD.Located) (spell : Spell) (reader : Path) (rs : List Requirement) : Prop where
  names : declaredAt l = rs.map (member spell)
  offsets : ∀ r ∈ rs, l.map[r.depth.val]?.join = distance r.owner reader

def deny (spell : Spell) (l : NSD.Located) (whereAt : NSD.Site)
    (level : List String) (property : graph.Name) (r : Requirement) : NSD.Reason :=
  ⟨whereAt,level,spell property,.requirement ((l.stack[r.depth.val]?).bind (·.self)) (spell r.name)⟩

end RustM4.Access

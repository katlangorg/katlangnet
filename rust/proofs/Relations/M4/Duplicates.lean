import Relations.M4.Errors
import Relations.M4.Ownership

/-! A duplicate is identified by its second position within one
declaration level, including an unread enclosing level. The occurrence
rather than the text alone identifies the original reporting span. -/

namespace RustM4.Duplicate

open Aeneas.Std katlang_kernel

structure Site where
  id : graph.Member
  word : graph.Name

def Reads (g : graph.Graph) (id : graph.Member) (x : Site) : Prop :=
  id = x.id ∧ ∃ p, g.members.val[id.val]? = some p ∧ p.name = x.word

def second : List Site → List graph.Name → Option Site
  | [],_ => none
  | p::xs,seen => if p.word ∈ seen then some p else second xs (p.word::seen)

def Present (t : scope.Index graph.Member) (owner : graph.Instance) (seen : List graph.Name) : Prop :=
  ∀ n, n ∈ seen ↔ ∃ m, Ownership.Entry t owner n m

def candidate (xs : List Site) := (second xs []).map (·.id)

def Faithful (spell : graph.Name → KatLang.Ident) (names : List graph.Name) : Prop :=
  ∀ a ∈ names, ∀ b ∈ names, spell a = spell b → a = b

end RustM4.Duplicate

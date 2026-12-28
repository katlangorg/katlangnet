import Relations.M4.RoleSequence
import Relations.M4.RoleTarget
import Relations.M4.RoleBudget
import Relations.M4.Cardinality
import Relations.M4.Availability

namespace RustM4.Roles

open Aeneas.Std katlang_kernel Ownership «structure» signature

def saved (answers : List (Option Answer)) (k : Key) : Option graph.Patterns :=
  (answers[k.val]?.join).map (·.patterns)

/-- D2 reads written patterns throughout a single inference operation,
including its provisional bodies. A materialized clause starts a new
operation and inherits the earlier answers. The closed-list gate asks
for the selected answer in either case. -/
inductive Head (s : signature.System) (answers : List (Option Answer)) :
    graph.Instance → Option graph.Patterns → Option graph.Patterns → Prop
  | absent {i : graph.Instance} (hit : s.signatures.val[i.val]? = some .Absent) :
      Head s answers i none none
  | family {i : graph.Instance} {id} (hit : s.signatures.val[i.val]? = some (.Family id)) :
      Head s answers i none none
  | external {i : graph.Instance} {ps}
      (hit : s.signatures.val[i.val]? = some (.Known (.External ps))) :
      Head s answers i (some ps) (some ps)
  | localHead {i : graph.Instance} {k : Key} {e : Equation}
      (hit : s.signatures.val[i.val]? = some (.Known (.Equation k)))
      (atK : s.equations.val[k.val]? = some e) :
      Head s answers i (saved answers k)
        (if s.earlier.val ≤ k.val then some e.own else saved answers k)

def Requirement (g : graph.Graph) (ps : Option graph.Patterns) (required : Bool) : Prop :=
  match ps with
  | none => required = false
  | some i => ∃ v, g.patterns.val[i.val]? = some v ∧ required = Cardinality.required v.val

def Check (g : graph.Graph) (env : scope.Scopes) (spell : Spell)
    (m : Inputs) (n : graph.Node) (i : graph.Instance) (ps : graph.Patterns) : Prop :=
  m.gate n = some (i,ps) ∧ ∃ levels xs, Parents env spell .Lexical (some i) levels ∧
    Group g ps xs ∧ m.supplied (i,ps) = (lacking spell levels xs).isEmpty ∧
    m.cost (i,ps) = inspections spell levels xs

def Query (s : signature.Selection) (g : graph.Graph) (refs : References)
    (spell : Spell) (m : Inputs) (n : graph.Node) : Prop :=
  match original refs n with
  | none => m.gate n = none ∧ m.required n = false
  | some site => ∃ a : graph.Algorithm, g.bodies.val[site.owner.val]? = some a ∧
    match callee g refs n with
    | none => m.gate n = none ∧ m.required n = false
    | some id => ∃ ps early needed,
      Head s.system s.answers.val id ps early ∧
      Requirement g early (m.required n) ∧ Requirement g ps needed ∧
      if closed a.kind && needed then
        ∃ p, ps = some p ∧ Check g refs.scopes spell m n site.owner p
      else m.gate n = none

structure Queries (s : signature.Selection) (g : graph.Graph) (refs : References)
    (spell : Spell) (m : Inputs) : Prop where
  marker : ∀ {i}, Present g refs i → Mark g refs i (m.marker i)
  head : ∀ {i}, Present g refs i → Query s g refs spell m i
  guard : ∀ {i}, Present g refs i → Guarded s.system g refs i (m.guard i)

end RustM4.Roles

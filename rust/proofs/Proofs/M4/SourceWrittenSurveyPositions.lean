import Proofs.M4.SourceWrittenSurveyFrame

/-! The two reference tables use the same scopes and facts. For a
position in the selected graph, rewriting preserves the source and the
bare callee. Finishing the selection preserves the recorded use. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership SourceFinalSurvey
open SourceRecording (prefix_read)
open SourceScheduledRewriting (Holds)

variable {b : Analysis} {x : Run b} {n : graph.Node} {c d : signature.Selection}

abbrev refs (b : Analysis) : Roles.References := ⟨b.scopes,b.facts,b.map⟩
abbrev priorRefs (x : Run b) : Roles.References := ⟨b.scopes,b.facts,x.map⟩

theorem written_same {p q : overlay.Map} (holds : Holds p q)
    (low : n.val < p.places.val.length) : Roles.written q n = Roles.written p n := by
  obtain ⟨y,hit,same,_⟩ := holds n.val _ (List.getElem?_eq_getElem low)
  simp [Roles.written,List.getElem?_eq_getElem low,hit,same]

theorem callee_same (z : Returned x) (low : n.val < x.picked.nodes.val.length) :
    Roles.callee b.program (refs b) n = Roles.callee x.picked (priorRefs x) n := by
  have pos := (z.view.before low).place
  have found := prefix_read z.view.more.nodes (List.getElem?_eq_getElem low)
  have old := written_same (n := n) z.holds pos
  simp only [Roles.callee,Roles.member,Roles.observation,Roles.invoked,old,
    found,List.getElem?_eq_getElem low,z.stable.members]

theorem KeptRows.read (k : KeptRows c d) {u : signature.Use}
    (hit : c.system.uses.val[n.val]? = some u) :
    ∃ v, d.system.uses.val[n.val]? = some v ∧ v.role = u.role ∧ v.callee = u.callee := by
  have eq := congrArg (fun xs => xs[n.val]?) k.alike.uses
  simp only [List.getElem?_map,hit,Option.map_some,Option.map_eq_some_iff,Prod.mk.injEq] at eq
  exact eq

def Applies (b : Analysis) (i : graph.Instance) (l : scope.Level) : Prop :=
  b.scopes.levels.val[i.val]? = some l ∧ i ∈ b.scopes.order.val ∧
  Lifting.blocked b.selection l.region = false ∧
  ∃ a, b.program.bodies.val[i.val]? = some a ∧ Roles.closed a.kind = true ∧ a.assignment = none

end RustM4.Configured.SourceWrittenSurvey

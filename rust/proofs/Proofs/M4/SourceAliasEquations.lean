import Relations.M4.Completion
import Proofs.M4.SourceAliasTrace
import Proofs.M4.SourceAliasLoop

/-! Recover the survey on the equation owners from the two
publications and the actual sequence of role writes. The initial
walk still sees every written assignment. Its physical row can
disappear only in the alias case. -/

namespace RustM4.Configured.AliasTrace

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {s : signature.Selection} {refs : Roles.References}
  {m : Roles.Inputs} {id : graph.Instance} {l : scope.Level} {b : graph.Algorithm}
  {out : List graph.Node} {reads : List Roles.Read}

private theorem sameRows {xs ys} (first : RowsAt g id xs) (second : RowsAt g id ys) :
    xs = ys := by
  obtain ⟨_,u,⟨_,r,rfl⟩⟩ := first
  obtain ⟨_,v,⟨_,t,rfl⟩⟩ := second
  cases Option.some.inj (u.symm.trans v)
  cases Option.some.inj (r.symm.trans t)
  rfl

/-- Identify the physical inputs to the row walk. For an alias, start
before either publication, with no restriction on the number of rows. -/
def Origin (id : graph.Instance) (l : scope.Level) (final : overlay.Map)
    (g : graph.Graph) (b : graph.Algorithm) (out : List graph.Node) : Prop :=
  match b.kind with
  | .Alias _ _ _ => ∃ path : Visits id l final b, RowsAt path.source id out
  | _ => containsRows g b.output out

def Walks (s : signature.Selection) (g : graph.Graph) (refs : Roles.References)
    (m : Roles.Inputs) : Prop :=
  ∀ (k : signature.Key) eq, s.system.equations.val[k.val]? = some eq →
    ∃ b l recorded,
      g.bodies.val[eq.owner.val]? = some b ∧
      refs.scopes.levels.val[eq.owner.val]? = some l ∧
      s.system.rows.val[eq.owner.val]? = some recorded ∧
      (b.assignment = none → refs.facts.recovered.entries.val = [] →
        ∃ out reads, Origin eq.owner l refs.map g b out ∧
          Roles.Uses g refs m eq.owner l out l.written.val reads ∧
          recorded.val = reads.map Prod.fst ∧ Logged g refs s.system reads) ∧
      (l.region.val = 0 →
        eq.reads.val = Equations.assemble s.system.signatures.val s.system.uses.val recorded.val [])

/-- The target of a surviving alias is addressable. It is the rewrite
of the detected output, including when both passes changed its index. -/
theorem source_equation_survey (empty : containsRows g 0#usize [])
    (aligned : refs.map.places.val.length = g.nodes.val.length)
    (safe : ∀ p ∈ refs.map.places.val, p.rewritten.val < g.nodes.val.length)
    (walks : Walks s g refs m) : Completion.Survey s g refs m := by
  intro k eq lookup
  obtain ⟨a,level,recRow,read,scopeRead,record,walk,eager⟩ := walks k eq lookup
  refine ⟨a,level,recRow,read,scopeRead,record,?_,eager⟩
  intro plain clear
  obtain ⟨ns,xs,origin,uses,rows,log⟩ := walk plain clear
  have slots := source_logged_slots log
  unfold Origin at origin
  cases kind : a.kind with
  | Alias target ref live =>
    rw [kind] at origin
    obtain ⟨path,contents⟩ := origin
    obtain ⟨zero,raw,p,q,rawRows,filtered,first,second,moved⟩ := source_alias_trace path kind
    have single := sameRows contents rawRows
    have rawBound := (List.getElem?_eq_some_iff.mp first).choose
    rw [aligned] at rawBound
    have valid := safe q (List.mem_of_getElem? second)
    rw [moved] at valid
    refine ⟨[],xs,by rw [zero]; exact empty,?_,rows,slots⟩
    exact ⟨rfl,valid,⟨raw,p,q,filtered,rawBound,first,second,moved⟩,
      source_roles_length uses (by rw [single]; rfl)⟩
  | _ =>
    rw [kind] at origin
    exact ⟨ns,xs,origin,uses,rows,slots⟩

end RustM4.Configured.AliasTrace

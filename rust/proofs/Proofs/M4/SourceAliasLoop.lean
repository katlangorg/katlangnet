import Proofs.M4.SourceAliasSlots
import Proofs.M4.RoleSequence

/-! The selection stores its rows before the final overlay is published.
Transfer the observed fields of a read between these two graphs.
Only the written origin of the visited node matters to the lookup. -/

namespace RustM4.Configured.AliasTrace

open Aeneas.Std katlang_kernel

variable {g h : graph.Graph} {refs later : Roles.References} {m : Roles.Inputs}
  {n : graph.Node} {reads : List Roles.Read} {z : signature.System}

/-- Keep the physical entries the consumer reads. Other nodes and the
detected and rewritten fields of a place need not agree. -/
structure Retained (g : graph.Graph) (refs : Roles.References)
    (h : graph.Graph) (later : Roles.References) (reads : List Roles.Read) : Prop where
  nodes : ∀ p ∈ reads, g.nodes.val[p.1.val]? = h.nodes.val[p.1.val]?
  written : ∀ p ∈ reads, Roles.written refs.map p.1 = Roles.written later.map p.1
  table : refs.facts.references = later.facts.references
  directive : refs.facts.prelude.directive = later.facts.prelude.directive
  members : g.members = h.members
  summaries : refs.facts.summaries = later.facts.summaries

theorem source_roles_callee (stable : Retained g refs h later reads)
    (p : Roles.Read) (mem : p ∈ reads) :
    Roles.callee g refs p.1 = Roles.callee h later p.1 := by
  have observed : Roles.observation refs p.1 = Roles.observation later p.1 := by
    unfold Roles.observation
    rw [stable.written p mem,stable.table]
  have selected : Roles.member g refs p.1 = Roles.member h later p.1 := by
    unfold Roles.member
    rw [stable.nodes p mem,observed]
  have endpoint : Roles.invoked g refs = Roles.invoked h later := by
    funext member
    unfold Roles.invoked
    rw [stable.members,stable.summaries]
  unfold Roles.callee
  rw [selected,stable.directive,endpoint]

/-- Later passes need preserve just the role and callee projections
of the consumer's slots. They may change other fields or other slots. -/
def Kept (before after : signature.System) (reads : List Roles.Read) : Prop :=
  ∀ p ∈ reads, ∀ u, before.uses.val[p.1.val]? = some u →
    ∃ v, after.uses.val[p.1.val]? = some v ∧ v.role = u.role ∧ v.callee = u.callee

def Logged (h : graph.Graph) (later : Roles.References)
    (final : signature.System) (reads : List Roles.Read) : Prop :=
  ∃ g refs m initial endAt xs, Roles.Weave g refs m initial xs endAt ∧
    Retained g refs h later reads ∧
    (∀ p ∈ reads, p ∈ xs) ∧
    (∀ p ∈ reads, ∀ k, (p.1,k) ∈ xs → k = p.2) ∧
    Kept endAt final reads

/-- Use the return of the extracted references pass. Each key supplies
its own row, without assuming the row or role part of the survey. -/
theorem source_equation_writes {s t : signature.Selection} {clock after : budget.Meter}
    {id : graph.Instance} {k : signature.Key} {eq : signature.Equation}
    (answers : Roles.Answers s g refs m)
    (reading : Roles.Reading g refs m s.system id k eq reads)
    (funds : Roles.Funded m s.gates clock)
    (run : signature.equations.Selection.references s g refs.scopes refs.facts refs.map id clock =
      .ok (t,after))
    (stable : Retained g refs h later reads)
    (agree : ∀ p ∈ reads, ∀ mode, (p.1,mode) ∈ reads → mode = p.2)
    (kept : Kept t.system z reads) :
    Logged h later z reads ∧
      (∃ o, t.system.rows.val[id.val]? = some o ∧ o.val = reads.map Prod.fst) ∧
      (∃ v, t.system.equations.val[k.val]? = some {eq with reads := v} ∧
        v.val = Equations.assemble s.system.signatures.val t.system.uses.val (reads.map Prod.fst) []) := by
  obtain ⟨u,b,call,⟨log,_,row,equation,_⟩,_⟩ := Roles.fill answers reading funds
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans run))
  exact ⟨⟨g,refs,m,_,_,reads,log,stable,fun _ x => x,agree,kept⟩,row,equation⟩

theorem source_logged_slots (log : Logged h later z reads) :
    ∀ p ∈ reads, ∃ v, z.uses.val[p.1.val]? = some v ∧ v.role = p.2 ∧
      ∀ e, h.nodes.val[p.1.val]? = some e → Roles.bare e.term = true →
        v.callee = Roles.callee h later p.1 := by
  obtain ⟨_,_,_,_,_,_,writes,stable,seen,agree,kept⟩ := log
  intro p mem
  obtain ⟨v,atV,role,callee⟩ := source_role_slots writes seen agree kept p mem
  exact ⟨v,atV,role,fun e here bare =>
    (callee e ((stable.nodes p mem).trans here) bare).trans (source_roles_callee stable p mem)⟩

end RustM4.Configured.AliasTrace

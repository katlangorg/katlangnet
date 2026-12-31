import Proofs.M4.RoleAt
import Proofs.M4.Index
import Relations.M4.DotRoles

/-! Address safety for the last pending-region scan. A direct reference
can be redirected by the recovery index. Keep both possible handles
and do not require that the source has distinct property names. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Ownership signature

def Located (g : graph.Graph) (f : «structure».Facts) (k : graph.Member) : Prop :=
  ∃ p, g.members.val[k.val]? = some p ∧ p.body.val < f.summaries.val.length

structure Recoveries (g : graph.Graph) (f : «structure».Facts) : Prop where
  table : Aligned f.recovered
  targets : ∀ i j k, Entry f.recovered i j k → Located g f k

structure Address (g : graph.Graph) (r : roles.References) (n : graph.Node) : Prop where
  node : n.val < g.nodes.val.length
  place : n.val < r.map.places.val.length
  source : ∀ i, Roles.written r.map n = some i → i.val < r.facts.references.val.length
  member : ∀ k, Roles.member g r n = some k → Located g r.facts k

variable {g : graph.Graph} {r : roles.References} {n : graph.Node}

private theorem recovered {f : «structure».Facts} {k : graph.Member}
    (table : Recoveries g f) (valid : Located g f k) :
    ∃ j, «structure».Facts.recovered_member f g k = .ok j ∧ Located g f j := by
  obtain ⟨p,read,safe⟩ := valid
  rw [«structure».Facts.recovered_member,scope.Index.len,bind_ok]
  split
  · obtain ⟨o,run,found⟩ := indexed table.table p.owner p.name
    simp only [(Admit.property_iff g k p).mpr read,bind_ok,run]
    cases o with
    | none => exact ⟨k,rfl,p,read,safe⟩
    | some j => exact ⟨j,rfl,table.targets _ _ _ ((found j).mp rfl)⟩
  exact ⟨k,rfl,p,read,safe⟩

theorem member_read (table : Recoveries g r.facts) (safe : Address g r n) :
    ∃ o, roles.References.member r g n = .ok o ∧
      ∀ k, o = some k → Located g r.facts k := by
  have read := List.getElem?_eq_getElem safe.node
  rw [roles.References.member,Roles.source safe.place,bind_ok]
  cases place : Roles.written r.map n with
  | none => exact ⟨none,rfl,by simp⟩
  | some i =>
    have get := List.getElem?_eq_getElem (safe.source i place)
    generalize val : g.nodes.val[n.val]'safe.node = e at read
    generalize atR : r.facts.references.val[i.val]'(safe.source i place) = ref at get
    have access := safe.member
    simp [Roles.member,Roles.observation,read,place,get] at access
    simp only [Roles.reference get,(Admit.expr_iff g _ _).mpr read,bind_ok]
    by_cases direct : ∃ w k, e.term = .Read w ∧ ref.resolution = .Direct k
    · obtain ⟨w,k,term,res⟩ := direct
      obtain ⟨j,call,hit⟩ := recovered table (access k (by simp [Roles.declared,term,res]))
      exact ⟨some j,by simp [term,res,call],by rintro _ h; cases h; exact hit⟩
    refine ⟨Roles.declared e.term ref,?_,access⟩
    cases t : e.term <;> try rfl
    · simp only [Roles.declared]
      cases h : ref.resolution <;> first | rfl | exact False.elim (direct ⟨_,_,t,h⟩)
    · simp only [Roles.declared]
      cases ref.route <;> rfl

theorem undecided_read (table : Recoveries g r.facts) (safe : Address g r n) :
    ∃ b, roles.References.undecided r g n = .ok b := by
  obtain ⟨o,read,found⟩ := member_read table safe
  rw [roles.References.undecided,read,bind_ok]
  cases o with
  | none => exact ⟨_,rfl⟩
  | some k =>
    obtain ⟨p,property,body⟩ := found k rfl
    dsimp only
    split
    · rw [(Admit.property_iff g k p).mpr property,bind_ok,
        Lookup.summary (List.getElem?_eq_getElem body),bind_ok]
      cases r.facts.summaries.val[p.body.val].endpoint <;> exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩

theorem Address.route (safe : Address g r n) :
    roles.References.route r n = .ok (Roles.route r n) := by
  rw [roles.References.route,Roles.source safe.place,bind_ok]
  cases h : Roles.written r.map n with
  | none => simp [Roles.route,Roles.observation,h]
  | some i =>
    have get := List.getElem?_eq_getElem (safe.source i h)
    simp [Roles.route,Roles.observation,h,get,Roles.reference get]

/-- A call tests its function. The stored fallback of a dot is queried
only on the extension route, including in a callable slot. -/
def Consults (g : graph.Graph) (r : roles.References) (n : graph.Node) : Prop :=
  ∃ e, g.nodes.val[n.val]? = some e ∧
    match e.term with
    | .Read _ => Address g r n
    | .Call callee _ => Address g r callee
    | .Dot _ _ _ _ fallback => Address g r n ∧
        ∀ miss, Roles.route r n = .Extension miss → Address g r fallback
    | _ => True

theorem role_read (table : Recoveries g r.facts) (safe : Consults g r n)
    (slot : signature.Role) :
    ∃ b, roles.References.waits r g n slot = .ok b := by
  obtain ⟨e,read,valid⟩ := safe
  rw [roles.References.waits.eq_def,(Admit.expr_iff g _ _).mpr read,bind_ok]
  cases t : e.term <;> try exact ⟨_,rfl⟩
  case Read =>
    rw [t] at valid
    cases slot <;> first | exact ⟨_,rfl⟩ | exact undecided_read table valid
  case Call =>
    rw [t] at valid
    exact undecided_read table valid
  case Dot _ _ _ args fallback =>
    rw [t] at valid
    obtain ⟨head,more⟩ := valid
    have answer := undecided_read table head
    simp only [head.route,bind_ok]
    cases atN : Roles.route r n
    case Extension k => exact undecided_read table (more k atN)
    all_goals cases slot <;> first
      | exact answer
      | cases args <;> first | exact ⟨_,rfl⟩ | exact answer

end RustM4.Configured.Schedule

import Proofs.M4.SourceWrittenSurveyLength

/-! Transport the actual role inputs. A marked call follows a written
reference, possibly through graces. A guard follows earlier receivers.
Both chains read the original nodes even after new nodes have been
appended. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership SourceFinalSurvey Roles
open SourceRecording (prefix_read)

variable {b : Analysis} {x : Run b} {n : graph.Node} {c d : signature.Selection}
  {m : Inputs} {spell : Spell}

structure Bridge (x : Run b) extends Returned x where
  tags : ∀ (i : graph.Instance) a z, x.picked.bodies.val[i.val]? = some a →
    b.program.bodies.val[i.val]? = some z →
    closed a.kind = closed z.kind ∧ contract a.kind = contract z.kind
  count : ∀ (i : graph.Instance) a, x.picked.bodies.val[i.val]? = some a → closed a.kind = true →
    (output b.program i).length = (output x.picked i).length

theorem bridge (x : Run b) (f : Inputs) (unique : b.facts.recovered.entries.val = []) : Bridge x := by
  have p := (survey_step% returned_frame pass) x f unique
  refine ⟨returned_frame x f unique,?_,?_⟩
  · intro i a z old now
    by_cases h : Observed a.kind
    · obtain ⟨_,hit,kind,_⟩ := Publication.protected_body x f unique old h
      cases Option.some.inj (hit.symm.trans now)
      rw [kind]
      exact ⟨rfl,rfl⟩
    rcases p.kinds i.val a z old now with same | ⟨_,_,_,same⟩
    · rw [same]; exact ⟨rfl,rfl⟩
    simp [Observed] at h
    rw [same,h.1,h.2]
    exact ⟨rfl,rfl⟩
  · intro i a old shut
    obtain ⟨_,_,_,count⟩ := Publication.protected_body x f unique old (.inl shut)
    exact count

namespace Bridge

private theorem source (z : Bridge x) (low : n.val < x.picked.nodes.val.length) :
    written b.map n = written x.map n :=
  written_same z.holds (z.view.before low).place

theorem obs (z : Bridge x) (low : n.val < x.picked.nodes.val.length) :
    observation (refs b) n = observation (priorRefs x) n := by
  simp only [observation,z.source low]

theorem site (z : Bridge x) (low : n.val < x.picked.nodes.val.length) :
    original (refs b) n = original (priorRefs x) n := by
  simp only [original,z.source low]

theorem member_eq (z : Bridge x) (low : n.val < x.picked.nodes.val.length) :
    member b.program (refs b) n = member x.picked (priorRefs x) n := by
  have old := List.getElem?_eq_getElem low
  simp only [Roles.member,z.obs low,prefix_read z.view.more.nodes old,old]

private theorem plain (z : Bridge x) {i e} (p : Plain x.picked n i e) : Plain b.program n i e := by
  induction p with
  | here read endAt => exact .here (prefix_read z.view.more.nodes read) endAt
  | grace read link _ ih => exact .grace (prefix_read z.view.more.nodes read) link ih

private theorem target (z : Bridge x) {i} (p : Invoked x.picked b.facts n i) :
    Invoked b.program b.facts n i := by
  obtain ⟨j,e,h,hit⟩ := p
  refine ⟨j,e,z.plain h,?_⟩
  cases how : e.term <;> simp only [how,reaches] at hit ⊢
  case Call =>
    obtain ⟨_,_,path,sel⟩ := hit
    exact ⟨_,_,z.plain path,sel⟩
  case Dot =>
    obtain ⟨r,read,rule⟩ := hit
    refine ⟨r,read,?_⟩
    cases how : r.route <;> simp only [how] at rule ⊢ <;> try exact rule
    rename_i miss
    cases miss
    case May => exact rule
    obtain ⟨_,_,path,sel⟩ := rule
    exact ⟨_,_,z.plain path,sel⟩
  all_goals exact hit

private theorem marker (z : Bridge x) (low : n.val < x.picked.nodes.val.length) {choice}
    (h : Roles.Mark x.picked (priorRefs x) n choice) : Roles.Mark b.program (refs b) n choice := by
  unfold Roles.Mark at h ⊢
  rw [show (refs b).map = b.map from rfl,z.source low]
  rw [show (priorRefs x).map = x.map from rfl] at h
  cases root : written x.map n <;> simp only [root] at h
  case none => exact h
  case some i =>
    obtain ⟨e,r,f,read,ref,mark,what⟩ := h
    refine ⟨e,r,f,prefix_read z.view.more.nodes read,ref,?_,?_⟩
    · rw [z.member_eq low]
      by_cases flag : (bare e.term && r.lowered.isNone &&
          (Roles.member x.picked (priorRefs x) n).isSome) = true <;>
        simp only [flag,↓reduceIte] at mark ⊢
      · obtain ⟨_,_,path,hit⟩ := mark
        exact ⟨_,_,z.plain path,hit⟩
      exact z.target mark
    cases f with
    | none => exact what
    | some j =>
      obtain ⟨ns,decl,⟨a,t,get,atT,space⟩,carrier,sel⟩ := what
      refine ⟨ns,decl,⟨a,t,prefix_read z.view.more.nodes get,atT,?_⟩,carrier,?_⟩
      · rw [z.stable.members]
        exact space
      unfold outputMarker
      rw [z.stable.members]
      exact sel

private theorem forward {k} (z : Bridge x)
    (h : Guarded b.selection.system x.picked (priorRefs x) n k) :
    Guarded b.selection.system b.program (refs b) n k := by
  induction h with
  | inserted p raw => exact .inserted (z.view.after p.node) ((z.source p.node).trans raw)
  | link p stored t found => exact .link (z.view.after p.node) ((z.obs p.node).trans stored) t found
  | last p stored t absent read stop =>
    exact .last (z.view.after p.node) ((z.obs p.node).trans stored) t absent (prefix_read z.view.more.nodes read) stop
  | earlier p stored t absent read more _ ih =>
    exact .earlier (z.view.after p.node) ((z.obs p.node).trans stored) t absent
      (prefix_read z.view.more.nodes read) more ih

private theorem required {p v} (z : Bridge x) (h : Requirement b.program p v) :
    Requirement x.picked p v := by
  unfold Requirement at h
  rw [z.patterns] at h
  exact h

private theorem supply {i p} (z : Bridge x)
    (h : Check b.program b.scopes spell m n i p) : Check x.picked b.scopes spell m n i p := by
  obtain ⟨hit,ls,xs,parents,⟨⟨v,read,tree⟩,small⟩,answer,cost⟩ := h
  rw [z.patterns] at read
  refine ⟨hit,ls,xs,parents,⟨⟨v,read,?_⟩,small⟩,answer,cost⟩
  generalize v.val = ps at tree ⊢
  clear answer cost small
  induction tree with
  | empty => exact .empty
  | node contents _ _ ih rest =>
    unfold Patterns.Contents at contents
    rw [z.patterns] at contents
    exact .node contents ih rest

end Bridge

/-- Only these selection fields are read by a head or guard query. -/
structure Columns (c d : signature.Selection) : Prop where
  signatures : d.system.signatures = c.system.signatures
  earlier : d.system.earlier = c.system.earlier
  equations : d.system.equations = c.system.equations
  answers : d.answers = c.answers

theorem History.columns {g r ids} (h : History g r c d ids) : Columns c d := by
  induction h with
  | done => exact ⟨rfl,rfl,rfl,rfl⟩
  | skip _ _ ih => exact ih
  | visit _ _ _ _ _ _ change _ ih =>
    rw [change.frame] at ih
    exact ⟨ih.signatures,ih.earlier,ih.equations,ih.answers⟩

private theorem Columns.head (same : Columns c d) {i p q}
    (h : Head d.system d.answers.val i p q) : Head c.system c.answers.val i p q := by
  rw [same.answers] at h
  cases h with
  | absent hit => rw [same.signatures] at hit; exact .absent hit
  | family hit => rw [same.signatures] at hit; exact .family hit
  | external hit => rw [same.signatures] at hit; exact .external hit
  | localHead hit atK =>
    rw [same.signatures] at hit
    rw [same.equations] at atK
    rw [same.earlier]
    exact .localHead hit atK

private theorem Columns.path (same : Columns c d) {g r k} (h : Guarded d.system g r n k) :
    Guarded c.system g r n k := by
  have catalog {ns} (t : Catalog d.system ns) : Catalog c.system ns := by
    obtain ⟨input,link⟩ := t
    rw [same.signatures] at input
    rw [same.signatures,same.equations] at link
    exact ⟨input,link⟩
  have eq (ns) : witness d.system ns = witness c.system ns := by
    simp only [witness,same.signatures,same.equations]
  induction h with
  | inserted p raw => exact .inserted p raw
  | link p stored t found => rw [eq] at found; exact .link p stored (catalog t) found
  | last p stored t absent read stop =>
    rw [eq] at absent
    exact .last p stored (catalog t) absent read stop
  | earlier p stored t absent read more _ ih =>
    rw [eq] at absent
    exact .earlier p stored (catalog t) absent read more ih

theorem Bridge.answers (z : Bridge x) (same : Columns c b.selection) (inj : Function.Injective spell)
    (queriesAt : Roles.Queries b.selection b.program (refs b) spell m) :
    Roles.Answers c x.picked (priorRefs x) m := by
  have ground := (source_settled_facts x.mapped.toSettled x.clean).ground
  obtain ⟨old,made⟩ := queries (x.prefix (extended x.tables.1)) (prior x) x.tables.2 spell
  refine Roles.answers ⟨ground.properties,ground.captures,ground.inferred⟩ inj ⟨?_,?_,?_⟩
  · intro i valid
    have now := z.view.after valid.node
    have before := made.marker valid
    have eq := Result.ok_injective ((mark now (queriesAt.marker now)).symm.trans
      (mark now (z.marker valid.node before)))
    rw [eq]
    exact before
  · intro i valid
    have h := queriesAt.head (z.view.after valid.node)
    unfold Query at h ⊢
    rw [z.site valid.node,callee_same z.toReturned valid.node] at h
    cases how : original (priorRefs x) i <;> simp only [how] at h
    case none => exact h
    case some site =>
      obtain ⟨a,hit,h⟩ := h
      have low := (List.getElem?_eq_some_iff.mp hit).choose
      rw [z.stable.fixed.length] at low
      have get := List.getElem?_eq_getElem low
      refine ⟨_,get,?_⟩
      cases call : callee x.picked (priorRefs x) i <;> simp only [call] at h
      case none => exact h
      case some =>
        obtain ⟨p,q,d,head,one,two,gate⟩ := h
        refine ⟨p,q,d,same.head head,z.required one,z.required two,?_⟩
        rw [(z.tags site.owner _ a get hit).1]
        split
        · rename_i yes
          rw [ite_eq_left yes] at gate
          obtain ⟨v,pick,test⟩ := gate
          exact ⟨v,pick,z.supply test⟩
        rename_i no
        rwa [ite_eq_right no] at gate
  · intro i valid
    have before := made.guard valid
    have now := queriesAt.guard (z.view.after valid.node)
    have eq := Result.ok_injective ((guarded now).symm.trans (guarded (z.forward before)))
    rw [eq]
    exact same.path before

end RustM4.Configured.SourceWrittenSurvey

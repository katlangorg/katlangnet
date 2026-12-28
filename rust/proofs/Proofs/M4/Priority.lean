import Relations.M4.Priority
import Proofs.M4.Errors

/-! A trace describes exactly the prefix visited. Later answers need
neither to succeed nor even to exist at a prior refusal. -/

namespace RustM4.Admit

open Aeneas.Std katlang_kernel RustM2

theorem priority (s : Stage) : tested s = judged s := by
  have visit (e : KatLang.Expr) :
      ∃ a b c, KatLang.hostTokenViolation? e = a ∧ KatLang.declarationViolation? e = b ∧
        KatLang.duplicateNameViolation? e = c := ⟨_,_,_,rfl,rfl,rfl⟩
  obtain ⟨a,b,c,one,two,three⟩ := visit (submitted s)
  cases s <;> simp only [tested,judged,submitted,bodyTest,KatLang.checkProgramAdmission,
    KatLang.checkAlgorithmAdmission] at *
  all_goals cases a <;> cases b <;> cases c <;> simp [one,two,three] <;> rfl

theorem part (e : host.Entry) : admission.part e = .ok (start e) := by cases e <;> rfl

theorem property_iff (g : graph.Graph) (i : graph.Member) (p : graph.Property) :
    graph.Graph.property g i = .ok p ↔ g.members.val[i.val]? = some p := by
  simp only [graph.Graph.property,fetch,deref_val,bind_ok]
  cases g.members.val[i.val]? <;> simp

theorem body_iff (g : graph.Graph) (i : graph.Instance) (a : graph.Algorithm) :
    graph.Graph.body g i = .ok a ↔ g.bodies.val[i.val]? = some a := by
  simp only [graph.Graph.body,fetch,deref_val,bind_ok]
  cases g.bodies.val[i.val]? <;> simp

theorem expr_iff (g : graph.Graph) (i : graph.Node) (x : graph.Expression) :
    graph.Graph.expr g i = .ok x ↔ g.nodes.val[i.val]? = some x := by
  simp only [graph.Graph.expr,fetch,deref_val,bind_ok]
  cases g.nodes.val[i.val]? <;> simp

theorem ranked (f : admission.Field) :
    ∃ k, admission.Field.rank f = .ok k ∧ (k < 2#usize ↔ aliasPart f = true) := by
  cases f <;> simp [admission.Field.rank,aliasPart,UScalar.lt_equiv]

variable {g : graph.Graph} {acc : Slice host.Access} {entry : host.Entry}
  {ps : Slice graph.Parent} {r : admission.Verdict}

inductive Checked (g : graph.Graph) (acc : Slice host.Access) (entry : host.Entry)
    (ps : Slice graph.Parent) : admission.Verdict → Prop where
  | provenance {v} : admission.provenance.verify g ps = .ok (some v) →
    Checked g acc entry ps (.Refused ⟨v,none⟩)
  | declaration {s c loc} : admission.provenance.verify g ps = .ok none →
    admission.order.declarations g (start entry) = .ok s →
    admission.declarations.conflict g acc s = .ok (some c) →
    blame g c = some loc →
    Checked g acc entry ps (.Refused ⟨.Declaration c,loc⟩)
  | duplicate {s i p} : admission.provenance.verify g ps = .ok none →
    admission.order.declarations g (start entry) = .ok s →
    admission.declarations.conflict g acc s = .ok none →
    s.duplicate = some i → g.members.val[i.val]? = some p →
    Checked g acc entry ps (.Refused ⟨.Duplicate i,p.site⟩)
  | validation {s r} : admission.provenance.verify g ps = .ok none →
    admission.order.declarations g (start entry) = .ok s →
    admission.declarations.conflict g acc s = .ok none →
    s.duplicate = none → admission.validation.check g s (start entry) = .ok r →
    Checked g acc entry ps r

private theorem byDeclaration {s c loc} (verified : admission.provenance.verify g ps = .ok none)
    (scan : admission.order.declarations g (start entry) = .ok s)
    (conflict : admission.declarations.conflict g acc s = .ok (some c))
    (site : blame g c = some loc) :
    admission.identified g acc entry ps = .ok (.Refused ⟨.Declaration c,loc⟩) := by
  obtain ⟨k,read,isAlias⟩ := ranked c.field
  simp only [admission.identified,verified,bind_ok,part,scan,conflict,read,isAlias]
  simp only [blame] at site
  split
  next yes =>
    rw [ite_eq_left yes] at site
    cases get : g.bodies.val[c.next.val]? with
    | none => simp [get] at site
    | some a =>
      rw [(body_iff g _ _).mpr get,bind_ok]
      cases ha : a.kind <;> simp [get,ha] at site
      case Alias target _ _ =>
        cases atT : g.nodes.val[target.val]? with
        | none => simp [atT] at site
        | some x =>
          have same : x.site = loc := by simpa [atT] using site
          simp [same,(expr_iff _ _ _).mpr atT]
      all_goals rw [←site]
  next no =>
    simp [no] at site
    rw [←site]

theorem Checked.run (trace : Checked g acc entry ps r) :
    admission.identified g acc entry ps = .ok r := by
  cases trace with
  | provenance v => simp [admission.identified,v,admission.refuse]
  | declaration v d c b => exact byDeclaration v d c b
  | duplicate v d c m p => simp [admission.identified,v,part,d,c,m,member p]
  | validation v d c m check => simp [admission.identified,v,part,d,c,m,check]

theorem traced (h : admission.identified g acc entry ps = .ok r) :
    Checked g acc entry ps r := by
  rw [admission.identified] at h
  obtain ⟨o,verify,h⟩ := returned h
  cases o with
  | some v =>
    cases Result.ok_injective (show Result.ok (admission.Verdict.Refused ⟨v,none⟩) = _ from h)
    exact .provenance verify
  | none =>
    simp only [part,bind_ok] at h
    obtain ⟨s,scan,h⟩ := returned h
    obtain ⟨bad,conflict,h⟩ := returned h
    cases bad with
    | none =>
      cases rep : s.duplicate with
      | none => exact .validation verify scan conflict rep (by simpa only [rep] using h)
      | some i =>
        simp only [rep] at h
        obtain ⟨p,read,h⟩ := returned h
        cases Result.ok_injective h
        exact .duplicate verify scan conflict rep ((property_iff _ _ _).mp read)
    | some c =>
      obtain ⟨k,read,isAlias⟩ := ranked c.field
      simp only [read,bind_ok,isAlias] at h
      split at h
      next yes =>
        obtain ⟨a,lookup,h⟩ := returned h
        have body := (body_iff _ _ _).mp lookup
        cases ha : a.kind <;> simp only [ha] at h
        all_goals try
          cases Result.ok_injective h
          exact .declaration verify scan conflict (by simp [blame,yes,body,ha])
        obtain ⟨x,seen,h⟩ := returned h
        cases Result.ok_injective h
        exact .declaration verify scan conflict
          (by simp [blame,yes,body,ha,(expr_iff _ _ _).mp seen])
      next no =>
        cases Result.ok_injective h
        exact .declaration verify scan conflict (by simp [blame,no])

theorem checked_iff :
    admission.identified g acc entry ps = .ok r ↔ Checked g acc entry ps r :=
  ⟨traced,Checked.run⟩

end RustM4.Admit

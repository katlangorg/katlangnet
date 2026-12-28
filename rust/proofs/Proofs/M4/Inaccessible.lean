import Proofs.M4.StaticAccess

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {l : NSD.Located} {spell : Spell} {reader : Path} {rs : List Requirement}
variable {e : exposure.Exposure} {i : graph.Instance} {m : graph.Member} {v : Published}

private theorem first {it : Iter Requirement} (rest : Rest it rs)
    (chain : Valid e.levels (some i) reader) :
    exposure.checks.Exposure.impossible_loop it e.complete e.members e.provisional e.rows e.levels e.solved i =
      .ok (rs.find? (outsideReader reader)) := by
  induction rs generalizing it with
  | nil => rw [exposure.checks.Exposure.impossible_loop,exhausted rest];simp
  | cons r rs ih =>
    obtain ⟨j,get,after⟩ := more rest
    obtain ⟨k,read,eq⟩ := depth chain r.owner
    rw [exposure.checks.Exposure.impossible_loop,get,bind_ok]
    cases k <;> simp [exposure.Exposure.reachable,read,outsideReader,←eq,ih after]

theorem impossible (chain : Valid e.levels (some i) reader)
    (read : e.members.val[m.val]? = some v) :
    exposure.checks.Exposure.impossible e i m = .ok (v.val.find? (outsideReader reader)) := by
  have rest : Rest ⟨alloc.vec.Vec.deref v,0⟩ v.val := by simp [Rest]
  simp [exposure.checks.Exposure.impossible,fetch,read,core.slice.Slice.iter,first rest chain]

theorem refusal {g : graph.Graph} {p : graph.Property}
    (chain : Valid e.levels (some i) reader) (read : e.members.val[m.val]? = some v)
    (address : g.members.val[m.val]? = some p)
    (agreement : Mapped l spell reader v.val) (label : l.name = some (spell p.name))
    (n receiver : graph.Node) (opening : Bool) (atSite : NSD.Site) (level : List String) :
    ∃ r : Option Requirement, exposure.checks.Exposure.denial e g i m n receiver opening =
      .ok (r.map (fun x => ⟨n,receiver,p.name,some m,some x,opening⟩)) ∧
      KatLang.NavigationSourceDomain.NeverPassingRead.of? atSite level (.access l) =
        r.map (deny spell l atSite level p.name) ∧
      r = v.val.find? (outsideReader reader) := by
  have prop : graph.Graph.property g m = .ok p := by simp [graph.Graph.property,fetch,address]
  refine ⟨v.val.find? (outsideReader reader),?_,?_,rfl⟩
  · rw [exposure.checks.Exposure.denial,impossible chain read,bind_ok]
    cases v.val.find? (outsideReader reader) <;> simp [prop]
  · rw [KatLang.NavigationSourceDomain.NeverPassingRead.of?,agreement.failure,label]
    cases v.val.find? (outsideReader reader) <;> rfl

theorem branch (atSite : NSD.Site) (level : List String) (m : KatLang.Ident) :
    KatLang.NavigationSourceDomain.NeverPassingRead.of? atSite level (.branchOnly m) =
      some ⟨atSite,level,m,.branchOnly⟩ := rfl

end RustM4.Access

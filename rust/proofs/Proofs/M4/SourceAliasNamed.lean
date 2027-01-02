import Proofs.M4.SourceAliasSurvey
import Proofs.M4.SourceRunsChecks
import Proofs.M4.SourceRunsWritten

/-! Inspect a direct read on the returned graph. Follow its written
origin and prelude member to the endpoint, independently of the callee
stored in the use. -/

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns.Alias

open Aeneas.Std Result katlang_kernel Configured.AliasSurvey Look

def direct (r : structure.Resolution) : Result graph.Member :=
  match r with
  | .Direct m => ok m
  | _ => fail .panic

def endpoint (r : structure.Endpoint) : Result graph.Instance :=
  match r with
  | .Body i => ok i
  | _ => fail .panic

def callable (role : signature.Role) : Result Unit :=
  match role with
  | .Callable => ok ()
  | _ => fail .panic

def named (a : Analysis) (n : graph.Node) : Result Unit := do
  empty a.facts.recovered.entries
  let e ← nth a.program.nodes n
  let _ ← read e.term
  let p ← nth a.map.places n
  let raw ← written p.origin
  let r ← nth a.facts.references raw
  let m ← direct r.resolution
  massert (¬ m = a.facts.prelude.directive)
  let d ← nth a.program.members m
  let s ← nth a.facts.summaries d.body
  let i ← endpoint s.endpoint
  let _ ← nth a.program.bodies i
  let u ← nth a.selection.system.uses n
  callable u.role
  let j ← given u.callee
  massert (j = i)

theorem named_ok {a : Analysis} {n : graph.Node} {v : Unit} (h : named a n = ok v) : Named a n := by
  simp only [named,bind_iff,empty_iff,nth_iff,massert_iff,given_iff] at h
  obtain ⟨_,unambig,e,node,x,term,p,place,raw,origin,r,obs,m,res,_,other,d,prop,s,summ,
    i,last,_,body,u,usage,_,role,j,callee,same⟩ := h
  subst j
  have t := read_ok term
  have orig := written_ok origin
  have sel : r.resolution = .Direct m := by
    unfold direct at res
    split at res
    · cases Result.ok_injective res; assumption
    · exact absurd res fail_not_ok
  have endAt : s.endpoint = .Body i := by
    unfold endpoint at last
    split at last
    · cases Result.ok_injective last; assumption
    · exact absurd last fail_not_ok
  have observed : Roles.observation (refs a) n = some r := by
    simp [Roles.observation,Roles.written,place,orig,obs]
  have selected : Roles.member a.program (refs a) n = some m := by
    simp [Roles.member,Roles.declared,node,observed,t,sel]
  have invoked : Roles.invoked a.program (refs a) m = some i := by
    simp [Roles.invoked,Roles.endpoint,prop,summ,endAt]
  have found : Roles.callee a.program (refs a) n = some i := by
    simp [Roles.callee,selected,show m ≠ (refs a).facts.prelude.directive from other,invoked]
  have head : Roles.first a.program (refs a) n = some i := by
    simp [Roles.first,observed,Roles.selected,sel,invoked]
  refine ⟨e,x,u,node,t,?_,usage,?_,callee.trans found.symm,by rw [callee]; rfl⟩
  · have length := (List.getElem?_eq_some_iff.mp body).1
    have present : ∃ q, a.program.members.val[m.val]? = some q ∧
        q.body.val < a.facts.summaries.val.length :=
      ⟨d,prop,(List.getElem?_eq_some_iff.mp summ).1⟩
    refine ⟨unambig,(List.getElem?_eq_some_iff.mp node).1,
      (List.getElem?_eq_some_iff.mp place).1,?_,?_,?_,?_,?_⟩
    · intro k source
      simp [Roles.written,place,orig] at source
      cases source
      exact (List.getElem?_eq_some_iff.mp obs).1
    · intro k get
      cases Option.some.inj (selected.symm.trans get)
      exact present
    · intro k get
      cases Option.some.inj (found.symm.trans get)
      exact length
    · intro z k get pick
      cases Option.some.inj (observed.symm.trans get)
      simp [Roles.selected,sel] at pick
      cases pick
      exact present
    · intro k get
      cases Option.some.inj (head.symm.trans get)
      exact length
  · unfold callable at role
    split at role
    · assumption
    · exact absurd role fail_not_ok

end RustM4.SourceRuns.Alias

copy_runs RustM4.SourceRuns.Alias.named

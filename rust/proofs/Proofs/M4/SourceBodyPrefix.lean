import Proofs.M4.Reverse

/-! Separate the install meter from the occurrence meter. Even if
the visit stops, both holder and owner publications still run. -/

namespace RustM4.Applied

open Aeneas.Std katlang_kernel RustM2

variable {env : scope.Scopes} {s : signature.Selection} {i : graph.Instance}
variable {a z : State} {xs : Vec graph.Node}

/-- The trace retains the actual install, order prefix, publication
calls and final meter, whether or not the pass reached the first row. -/
theorem body_prefix (order : s.system.rows.val[i.val]? = some xs)
    (worked : rewrite.Rewrites.body a.log a.program a.map env s i a.meter =
      .ok (z.log,z.program,z.map,z.meter)) :
    ∃ r h t log g k l it, rewrite.Rewrites.install a.log a.program s i a.meter = .ok (r,h,t) ∧
      (if core.option.Option.is_some t.failure then
        Result.ok {r with stopped := some (i,some (alloc.vec.Vec.len xs))} else .ok r) = .ok log ∧
      Prefix env s i ⟨h,a.map,t,log⟩ xs.val.reverse {z with program := g} ∧
      scope.Scopes.level env i = .ok l ∧ Rest it l.written.val ∧
      rewrite.Rewrites.body_loop2 it g z.map i i = .ok k ∧
      overlay.Map.publish z.map k i = .ok z.program := by
  rw [rewrite.Rewrites.body] at worked
  obtain ⟨⟨r,h,t⟩,install,worked⟩ := returned worked
  simp only [uncurry_apply_pair,fetch,deref_val,order,bind_ok] at worked
  obtain ⟨log,prepare,worked⟩ := returned worked
  obtain ⟨⟨r',g,m,u,v,w,f,c,d,e,b,o,p⟩,scan,worked⟩ := returned worked
  simp only [uncurry_apply_pair] at worked
  obtain ⟨level,here,worked⟩ := returned worked
  obtain ⟨it,start,worked⟩ := returned worked
  obtain ⟨k,holders,worked⟩ := returned worked
  obtain ⟨last,publish,worked⟩ := returned worked
  have done := Result.ok_injective worked
  simp only [Prod.mk.injEq] at done
  obtain ⟨logEq,graphEq,mapEq,meterEq⟩ := done
  subst r' last m
  have pending : Rest it level.written.val := by
    unfold core.slice.Slice.iter at start
    cases Result.ok_injective start
    simpa only [deref_val] using rest_start level.written.deref
  refine ⟨r,h,t,log,g,k,level,it,install,prepare,?_,here,pending,holders,publish⟩
  have path : visit ⟨h,a.map,t,log⟩ env s i xs (alloc.vec.Vec.len xs) =
      .ok (finished {z with program := g}) := by
    simp only [finished,← meterEq]
    exact scan
  have walked := visited_prefix (j := alloc.vec.Vec.len xs)
    (a := ⟨h,a.map,t,log⟩) (z := {z with program := g}) (by simp) path
  simpa using walked

theorem body (order : s.system.rows.val[i.val]? = some xs)
    (worked : rewrite.Rewrites.body a.log a.program a.map env s i a.meter =
      .ok (z.log,z.program,z.map,z.meter)) (ok : z.meter.failure = none) :
    ∃ r h t g, rewrite.Rewrites.install a.log a.program s i a.meter = .ok (r,h,t) ∧
      t.failure = none ∧ Visits env s i ⟨h,a.map,t,r⟩ xs.val.reverse {z with program := g} := by
  obtain ⟨r,h,t,log,g,_,_,_,install,prepare,trail,_⟩ := body_prefix (a := a) (z := z) order worked
  have complete := trail.complete ok
  have clear : t.failure = none := complete.1
  simp only [core.option.Option.is_some,clear] at prepare
  cases Result.ok_injective prepare
  exact ⟨r,h,t,g,install,clear,complete.2⟩

end RustM4.Applied

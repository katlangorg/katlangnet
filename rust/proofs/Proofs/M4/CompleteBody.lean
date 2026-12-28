import Proofs.M4.Reverse

namespace RustM4.Applied

open Aeneas.Std katlang_kernel RustM2 Lifting

variable {env : scope.Scopes} {s : signature.Selection} {i : graph.Instance}
variable {a z : State} {xs : Vec graph.Node} {facts : Facts}

theorem body (order : s.system.rows.val[i.val]? = some xs)
    (worked : rewrite.Rewrites.body a.log a.program a.map env s i a.meter =
      .ok (z.log,z.program,z.map,z.meter)) (ok : z.meter.failure = none) :
    ∃ r h g, rewrite.Rewrites.install a.log a.program s i = .ok (r,h) ∧
      Visits env s i ⟨h,a.map,a.meter,r⟩ xs.val.reverse {z with program := g} := by
  rw [rewrite.Rewrites.body] at worked
  obtain ⟨⟨r,h⟩,install,worked⟩ := returned worked
  simp [fetch,order] at worked
  obtain ⟨⟨r',g,m,u⟩,scan,worked⟩ := returned worked
  obtain ⟨_,_,worked⟩ := returned worked
  obtain ⟨_,_,worked⟩ := returned worked
  obtain ⟨_,_,worked⟩ := returned worked
  obtain ⟨_,_,worked⟩ := returned worked
  have endOfBody := Result.ok_injective worked
  simp only [Prod.mk.injEq] at endOfBody
  obtain ⟨leq,_,meq,beq⟩ := endOfBody
  subst r' m u
  refine ⟨r,h,g,install,?_⟩
  have visitAll := reverse (env := env) (s := s) (i := i) (a := ⟨h,a.map,a.meter,r⟩)
    (z := {z with program := g}) (xs := xs) (j := alloc.vec.Vec.len xs) (by simp) scan ok
  simpa using visitAll

theorem performed {ids} (sequence : Process env facts s a ids z)
    (ok : z.meter.failure = none) :
    a.meter.failure = none ∧
    ∀ owner ∈ ids, ∀ items, s.system.rows.val[owner.val]? = some items →
      ∃ (l : scope.Level), env.levels.val[owner.val]? = some l ∧
        (blocked s l.region = true ∨
          (blocked s l.region = false ∧ ∃ (before after : State),
            Visits env s owner before items.val.reverse after)) := by
  induction sequence with
  | nil => exact ⟨ok,by simp⟩
  | skipped found refusal _ ih =>
    obtain ⟨clean,earlier⟩ := ih ok
    refine ⟨clean,?_⟩
    intro owner mem items order
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,found,.inl refusal⟩
    exact earlier owner tail items order
  | @cons a i rest z spent r g m b u level found clear spend worked _ _ ih =>
    obtain ⟨clean,earlier⟩ := ih ok
    constructor
    · by_contra error
      have impossible := (failed spend).2 error
      have success := (failed spend).1
      simp [impossible,error] at success
    intro owner member items order
    rcases List.mem_cons.mp member with rfl | inRest
    · obtain ⟨l,h,t,_,visits⟩ := body (a := {a with meter := spent}) (z := ⟨g,m,b,r⟩)
        (env := env) order worked clean
      exact ⟨level,found,.inr ⟨clear,_,_,visits⟩⟩
    exact earlier owner inRest items order

private theorem length {us vs p original} (h : Marked s original p us vs) :
    us.length = vs.length := by
  induction h with
  | endAt => rfl
  | next _ ih => simp [ih]

theorem performed_use {t original out g g' u u' m m'}
    (done : rewrite.apply g u env facts t m = .ok (out,g',u',m'))
    (ready : out.complete = true) (sealed : Sealed s t original)
    (owner : i ∈ s.system.order.val) (order : s.system.rows.val[i.val]? = some xs)
    {n : graph.Node} (inOrder : n ∈ xs.val) :
    ∃ level, env.levels.val[i.val]? = some level ∧
      (blocked t level.region = true ∨
      (blocked t level.region = false ∧ ∃ (before after : State) (actual : signature.Use),
      s.system.uses.val[n.val]? = some actual ∧
      t.system.uses.val[n.val]? = some {actual with demand := requested s original n} ∧
      rewrite.Rewrites.occurrence before.log before.program before.map env t (i,n) before.meter =
        .ok (after.log,after.program,after.map,after.meter) ∧
      Stage env t i n (requested s original n) after.log after.meter)) := by
  obtain ⟨ok,_,_,_,_,_,_,seq,_⟩ := all done ready
  have bodies : t.system.order = s.system.order := congrArg (·.system.order) sealed.1
  have rows : t.system.rows = s.system.rows := congrArg (·.system.rows) sealed.1
  obtain ⟨l,atI,action⟩ := (performed seq ok).2 i (by rwa [bodies]) xs (by rwa [rows])
  refine ⟨l,atI,?_⟩
  rcases action with denial|⟨clear,p,q,v⟩
  · exact .inl denial
  refine .inr ⟨clear,?_⟩
  obtain ⟨b,e,_,found,call⟩ := used v (n := n) (by simpa using inOrder)
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  rw [←length sealed.2] at lt
  have read := List.getElem?_eq_getElem lt
  exact ⟨b,e,_,read,trace sealed read,call,selected_use sealed read call⟩

end RustM4.Applied

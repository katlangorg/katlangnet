import Proofs.M4.ScopeRegion
import Proofs.M4.QueueMembers
import Proofs.M4.QueueBranches

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {a : graph.Algorithm}
variable {p : prelude.Prelude} {e : scope.Entry} {l outer : scope.Level}
variable {w : Work}

theorem shared (g : graph.Graph) (p : prelude.Prelude) (w : Work) (e : scope.Entry)
    (level : s.levels.val[e.body.val]? = some l) (taken : l.ingress ≠ none) :
    scope.Builder.enter ⟨s,w,p⟩ g e = .ok ⟨s,w,p⟩ := by
  cases h : l.ingress with
  | none => exact (taken h).elim
  | some _ =>
    simp [scope.Builder.enter,scope.Scopes.level,fetch,level,h,core.option.Option.is_some]

private theorem proceed {α β} {x : Result α} {f : α → Result β} {y : Result β}
    (i : α) (h : x = .ok i) (body : f i = y) : Aeneas.Std.bind x f = y := by
  rw [h,bind_ok,body]

def family (a : graph.Algorithm) : Bool :=
  match a.kind with
  | .Family => true
  | _ => false

def queued (s : scope.Scopes) (g : graph.Graph) (p : prelude.Prelude)
    (w : Work) (e : scope.Entry) (a : graph.Algorithm) : Result scope.Builder :=
  if family a then scope.Builder.branches ⟨s,w,p⟩ g e.body e.parent
  else do
    let x ← scope.Builder.rows ⟨s,w,p⟩ e.body
    let y ← scope.Builder.properties x g e.body
    scope.Builder.opens y g e.body a.opens

set_option maxHeartbeats 850000 in
theorem enroll {t u : scope.Scopes} {cs : Vec graph.Instance} {listed : scope.Scopes}
    (level : s.levels.val[e.body.val]? = some l) (fresh : l.ingress = none)
    (read : g.bodies.val[e.body.val]? = some a)
    (install : scope.Scopes.register s g e.body (some (lexical p e a)) e.ingress e.signature = .ok t)
    (record : scope.Scopes.enlist t e.body = .ok listed)
    (sites : listed.sites = t.sites)
    (setup : scope.deferred.Scopes.enter_region listed g e.body (container t e) = .ok u)
    (place : u.levels.val[(container t e).val]? = some outer)
    (add : alloc.vec.Vec.push outer.children e.body = .ok cs) (w : Work) :
    scope.Builder.enter ⟨s,w,p⟩ g e =
      queued (locate u (container t e) {outer with children := cs}) g p w e a := by
  have found : scope.Scopes.level s e.body = .ok l := by simp [scope.Scopes.level,fetch,level]
  have body := (Admit.body_iff g _ _).mpr read
  have no : core.option.Option.is_some l.ingress = false := by simp [fresh]
  have target : (if core.option.Option.is_some a.module then Result.ok (p,p.owner)
      else Result.ok (p,e.parent)) = .ok (p,lexical p e a) := by
    cases stamp : a.module <;> simp [stamp,lexical]
  simp only [scope.Builder.enter,found,bind_ok,no, Bool.false_eq_true,↓reduceIte,
    body,target]
  simp [install,record]
  apply proceed (container t e)
  · cases step : e.ingress <;> simp [container,step]
    rename_i n
    cases h : t.sites.val[n.val]? with
    | none => simp [scope.Scopes.site,fetch,sites,h]
    | some x => cases x <;> simp [scope.Scopes.site,fetch,sites,h]
  have wrote := edit place
  rw [setup,bind_ok,wrote,bind_ok]
  cases kind : a.kind <;> simp [add,family,queued,kind]

end RustM4.Ownership

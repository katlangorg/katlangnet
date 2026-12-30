import Proofs.M4.FlagDirective

/-! A directive can only occur at a call. A reader can only occur at
a read, parameter or dot. At most one registration or initial push
is therefore needed per occurrence, even for an indirect load. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred Configured.Absent

def Routed (g : graph.Graph) : Option scope.Ingress → Prop
  | some (.Member m) =>
    ∃ p, g.members.val[m.val]? = some p ∧ p.owner.val < g.bodies.val.length
  | some (.Arm parent _) => parent.val < g.bodies.val.length
  | _ => True

structure Routes (g : graph.Graph) (s : scope.Scopes) : Prop where
  size : s.levels.val.length = g.bodies.val.length
  entries : ∀ l ∈ s.levels.val, Routed g l.ingress
  sites : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
    n.val < g.nodes.val.length ∧ r.owner.val < g.bodies.val.length

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Node} {c : Clause}
  {sites held : Nat} {d : graph.Name}

theorem site_choice (s : scope.Scopes) (n : graph.Node) :
    scope.Scopes.site s n = .ok (s.sites.val[n.val]?.join) := by
  simp only [scope.Scopes.site,fetch,deref_val,bind_ok]
  cases s.sites.val[n.val]? <;> rfl

theorem Routes.level (h : Routes g s) {r} (atSite : s.sites.val[n.val]? = some (some r)) :
    ∃ l, scope.Scopes.level s r.owner = .ok l ∧ Routed g l.ingress := by
  obtain ⟨l,get⟩ := element ((h.sites n r atSite).2.trans_eq h.size.symm)
  exact ⟨l,by simp [scope.Scopes.level,fetch,get],h.entries l (List.mem_of_getElem? get)⟩

private theorem load_site {e : graph.Expression} {l : scope.Level} {r row}
    (links : Edges g) (safe : Readable g) (seed : Seeded c sites held)
    (room : sites < Usize.max) (atSite : scope.Scopes.site s n = .ok (some r))
    (level : scope.Scopes.level s r.owner = .ok l) (route : Routed g l.ingress)
    (expr : graph.Graph.expr g n = .ok e) (hit : modules.directive g d n = .ok (some row)) :
    ∃ v t, Clause.seed c g s n d = .ok (t,{s with unused := v}) ∧ Seeded t (sites+1) held := by
  have call : ∃ f args, e.term = .Call f args := by
    rw [modules.directive,expr,bind_ok] at hit
    cases term : e.term <;> simp [term] at hit
    exact ⟨_,_,rfl⟩
  obtain ⟨f,args,term⟩ := call
  obtain ⟨v,used⟩ := mark_used s l.region
  obtain ⟨stack,push,ok⟩ := seed.push room n
  simp only [Clause.seed,atSite,level,hit,bind_ok,core.option.Option.is_some,Option.isSome,
    ↓reduceIte,expr,term]
  cases via : l.ingress with
  | none => exact ⟨v,_,by simp [used,push],ok⟩
  | some i =>
    rw [via] at route
    cases i
    case Member m =>
      obtain ⟨p,member,owner⟩ := route
      obtain ⟨a,get⟩ := element owner
      obtain ⟨direct,check⟩ := holding links safe d member
      simp only [(Admit.property_iff ..).mpr member,(Admit.body_iff ..).mpr get,
        bind_ok,check]
      cases a.pending
      · exact ⟨v,_,by simp [used,push],ok⟩
      cases direct
      · exact ⟨v,_,by simp [used,push],ok⟩
      exact ⟨s.unused,_,by simp [push],ok⟩
    all_goals exact ⟨v,_,by simp [used,push],ok⟩

theorem Seeded.site (links : Edges g) (safe : Readable g) (routes : Routes g s)
    (seed : Seeded c sites held) (room : sites < Usize.max) (n : graph.Node) (d : graph.Name) :
    ∃ v t, Clause.seed c g s n d = .ok (t,{s with unused := v}) ∧ Seeded t (sites+1) held := by
  have spare := seed.more (Nat.le_succ _) (Nat.le_refl _)
  have miss (h : scope.Scopes.site s n = .ok Option.none) :
      Clause.seed c g s n d = .ok (c,s) := by rw [Clause.seed,h,bind_ok]
  cases address : s.sites.val[n.val]? with
  | none => exact ⟨s.unused,c,miss (by rw [site_choice,address];rfl),spare⟩
  | some opt =>
    cases opt with
    | none => exact ⟨s.unused,c,miss (by rw [site_choice,address];rfl),spare⟩
    | some r =>
      have atSite : scope.Scopes.site s n = .ok (some r) := by rw [site_choice,address];rfl
      obtain ⟨l,level,route⟩ := routes.level address
      have inside := (routes.sites n r address).1
      obtain ⟨e,get⟩ := element inside
      have expr := (Admit.expr_iff ..).mpr get
      obtain ⟨choice,load⟩ := decide_load d safe inside
      cases choice with
      | some _ => exact load_site links safe seed room atSite level route expr load
      | none =>
        simp only [Clause.seed,atSite,level,load,bind_ok,core.option.Option.is_some,
          Option.isSome,Bool.false_eq_true,↓reduceIte,uncurry_apply_pair,expr]
        cases e.term
        case Read word | Parameter word | Dot _ word _ _ _ =>
          obtain ⟨t,put,next⟩ := seed.register room l.region word n
          exact ⟨s.unused,t,by simp [put],next⟩
        all_goals exact ⟨s.unused,c,rfl,spare⟩

end RustM4.FixedMiss

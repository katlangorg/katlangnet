import Proofs.M4.IngressRegister
import Proofs.M4.RootSlot

namespace RustM4.Ownership.Enrollment

open Aeneas.Std katlang_kernel Access.Root

variable {g : graph.Graph} {s t u : scope.Scopes} {root owner : graph.Instance}
  {e : scope.Entry}

/-- Before the first entry the root slot is still vacant. After
that entry the head and the ingress are permanent. -/
def Entering (s : scope.Scopes) (root : graph.Instance) (e : scope.Entry) :=
  RootIndex s root ∨ (Aligned s.captures ∧ s.order.val = [] ∧ e.body = root ∧ e.ingress = .Root ∧
    ∃ l, s.levels.val[root.val]? = some l ∧ l.ingress = none)

theorem occupied (prior : Entering s root e) {l : scope.Level}
    (read : s.levels.val[e.body.val]? = some l) (taken : l.ingress ≠ none) :
    RootIndex s root := by
  rcases prior with earlier|⟨_,_,eq,_,x,atId,blank⟩
  · exact earlier
  rw [eq] at read
  cases Option.some.inj (read.symm.trans atId)
  exact (taken blank).elim

theorem enlisted (prior : Entering s root e) {l : scope.Level} {parent : graph.Instance}
    (read : s.levels.val[e.body.val]? = some l) (vacant : l.ingress = none)
    (registered : scope.Scopes.register s g e.body (some parent) e.ingress e.signature = .ok t)
    (placed : scope.Scopes.enlist t e.body = .ok u) : RootIndex u root := by
  unfold scope.Scopes.enlist at placed
  obtain ⟨v,push,placed⟩ := returned placed
  obtain ⟨serial,_,placed⟩ := returned placed
  obtain ⟨⟨a,back⟩,atId,placed⟩ := returned placed
  cases Result.ok_injective placed
  suffices before : RootIndex {t with order := v} root from before.edit atId _ rfl
  change alloc.vec.Vec.push t.order e.body = .ok v at push
  have app := appended push
  have index := (registration registered).1
  rcases prior with ⟨⟨⟨rest,order,once⟩,x,slot,entry⟩,ok⟩|⟨ok,empty,body,how,_⟩
  · have ne : e.body ≠ root := by
      intro eq
      rw [eq] at read
      cases Option.some.inj (read.symm.trans slot)
      simp [vacant] at entry
    obtain ⟨kept,same⟩ := other_level registered ne
    refine ⟨⟨⟨rest ++ [e.body],?_,?_⟩,x,same.trans slot,entry⟩,index ok⟩
    · change v.val = _
      rw [app,kept,order,List.cons_append]
    · simp [once,Ne.symm ne]
  obtain ⟨same,x,slot,entry⟩ := at_owner registered
  rw [body] at slot app
  exact ⟨⟨⟨[],by change v.val = _; rw [app,same,empty];rfl,by simp⟩,x,slot,by rw [entry,how]⟩,
    index ok⟩

theorem region (prior : RootIndex s root) {container : graph.Instance}
    (run : scope.deferred.Scopes.enter_region s g owner container = .ok t) : RootIndex t root := by
  unfold scope.deferred.Scopes.enter_region at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨u,i⟩,changeAt,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  obtain ⟨⟨l,back⟩,atId,run⟩ := returned run
  cases Result.ok_injective run
  suffices kept : RootIndex u root from kept.edit atId _ rfl
  split at changeAt
  · obtain ⟨_,_,changeAt⟩ := returned changeAt
    obtain ⟨_,_,changeAt⟩ := returned changeAt
    cases Result.ok_injective changeAt
    exact prior.same rfl rfl rfl
  obtain ⟨_,_,changeAt⟩ := returned changeAt
  cases Result.ok_injective changeAt
  exact prior

end RustM4.Ownership.Enrollment

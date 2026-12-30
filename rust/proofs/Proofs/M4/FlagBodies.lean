import Proofs.M4.FlagUnmarked

/-! A popped mark frees a stack position. Returning to a parent
may reuse it only on a first visit. The first-visit count also
bounds every insertion in the reached-key table. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

def Advances (g : graph.Graph) (used due k : Nat) (call : Result (Clause × scope.Scopes)) :=
  ∃ t s xs a b j, call = .ok (t,s) ∧ Routes g s ∧ Queue g t xs a b ∧ Unmarked s j ∧
    a + j ≤ used + k ∧ b ≤ due + 1 ∧ b + j ≤ due + k

variable {g : graph.Graph} {s : scope.Scopes} {c : Clause} {xs : List Mark}
  {used due k : Nat} {call : Result (Clause × scope.Scopes)}

theorem Advances.skip (routes : Routes g s) (q : Queue g c xs used due)
    (marks : Unmarked s k) (run : call = .ok (c,s)) : Advances g used due k call :=
  ⟨_,_,_,_,_,_,run,routes,q,marks,le_rfl,Nat.le_succ _,le_rfl⟩

theorem Advances.fresh (routes : Routes g s) (q : Queue g c xs (used+1) (due+1))
    (positive : 0 < k) (marks : Unmarked s (k-1)) (run : call = .ok (c,s)) :
    Advances g used due k call :=
  ⟨_,_,_,_,_,_,run,routes,q,marks,by omega,le_rfl,by omega⟩

theorem Queue.body (routes : Routes g s) (q : Queue g c xs used due) (marks : Unmarked s k)
    (room : due < Usize.max) (space : used + k ≤ Usize.max)
    {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    Advances g used due k (Clause.body c g s i) := by
  obtain ⟨l,level⟩ := Configured.Absent.element (low.trans_eq routes.size.symm)
  have get : scope.Scopes.level s i = .ok l := by simp [scope.Scopes.level,fetch,level]
  rw [Clause.body,get,bind_ok]
  by_cases zero : l.region = 0#usize
  · exact .skip routes q marks (by simp [zero])
  cases bit : l.reaches with
  | true => exact .skip routes q marks (by simp [zero])
  | false =>
    let v := {l with reaches := true}
    let u := locate s i v
    have now : scope.Scopes.level u i = .ok v := by
      simp [scope.Scopes.level,fetch,entered s v (low.trans_eq routes.size.symm),u]
    have same := routes.edit level v rfl
    obtain ⟨pos,rest⟩ := marks.body level bit
    have done : Advances g used due k (.ok (c,u)) :=
      .fresh same (q.more (Nat.le_succ _) (Nat.le_succ _)) pos rest rfl
    have route := routes.entries l (List.mem_of_getElem? level)
    simp only [zero,↓reduceIte,Bool.false_eq_true,Ownership.edit level,bind_ok,
      uncurry_apply_pair,show locate s i {l with reaches := true} = u from rfl,now]
    have ingress : v.ingress = l.ingress := rfl
    rw [ingress]
    cases via : l.ingress with
    | none => exact done
    | some how =>
      rw [via] at route
      cases how
      case Member m =>
        obtain ⟨p,member,owner⟩ := route
        obtain ⟨t,w,ys,forward,paid⟩ := q.forward room.le (by omega) u l.region p.name
        obtain ⟨_,push,ok⟩ := paid.push (x := .Body p.owner) room owner
        exact .fresh (same.unused w) ok pos (rest.unused w)
          (by simp [(Admit.property_iff ..).mpr member,forward,push]; simp [u])
      case Arm parent _ =>
        obtain ⟨_,push,ok⟩ := q.push (x := .Body parent) room route
        exact .fresh same (ok.more (Nat.le_succ _) le_rfl) pos rest (by simp [push,u])
      case Block n | Inline n =>
        obtain ⟨_,push,ok⟩ := q.push (x := .Expression n) room trivial
        exact .fresh same (ok.more (Nat.le_succ _) le_rfl) pos rest (by simp [push,u])
      all_goals exact done

end RustM4.FixedMiss

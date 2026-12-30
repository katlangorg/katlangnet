import Proofs.M4.DeferredPermission
import Proofs.M4.TerminalNotices
import Proofs.M4.ClassificationTrace

/-! Only an accepted root can set the flag checked by
materialization.requested. The pending body may still be refused
when selected. -/

namespace RustM4.Clauses.Permission

open Aeneas.Std katlang_kernel

theorem identified {d g s access u h}
    (call : materialization.Deferred.identify d g s access = .ok (u,h)) :
    u.admitted = d.admitted := by
  rw [materialization.Deferred.identify] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

theorem before_publish {l a} (call : passes l = .ok a) :
    a.deferred.admitted = l.deferred.admitted := by
  rw [passes] at call
  obtain ⟨⟨x,_,_⟩,opened,call⟩ := returned call
  obtain ⟨y,solve,call⟩ := returned call
  obtain ⟨⟨d,_⟩,choice,call⟩ := returned call
  have keep : d.admitted = y.deferred.admitted := by
    split at choice
    · obtain ⟨_,_,id⟩ := returned choice
      exact identified id
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective choice)
    rfl
  have fixed : d.admitted = l.deferred.admitted :=
    keep.trans ((resolved solve).trans (congrArg materialization.Deferred.admitted (initial opened)))
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,classified,call⟩ := returned call
  obtain ⟨_,_,_,_,_,rfl,_⟩ := Applied.classified classified
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,limit,call⟩ := returned call
  have replace {b c} (run : check_limits b = .ok c) : c.deferred = b.deferred := by
    obtain ⟨_,checked⟩ := Configured.limit_result b
    cases Result.ok_injective (run.symm.trans checked)
    rfl
  have last : _ = l.deferred.admitted :=
    (congrArg materialization.Deferred.admitted (replace limit)).trans fixed
  split at call
  · cases Result.ok_injective call
    exact last
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact last

theorem published {a b} (call : publish a = .ok b) (initial : a.deferred.admitted = false)
    (fresh : a.admission = none) : b.deferred.admitted = true ↔ b.admission = some .Admitted := by
  obtain ⟨flag,read,valid⟩ := Route.decision a
  cases flag
  · rw [publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at call
    cases Result.ok_injective call
    simp [initial,fresh]
  cases root : a.root with
  | none =>
    rw [publish,read,bind_ok,ite_eq_left rfl,root] at call
    cases Result.ok_injective call
    simp [initial,fresh]
  | some i =>
    obtain ⟨v,g,d,_,rfl,yes,no⟩ := Route.on_root call (valid.mp rfl) root
    by_cases ok : v = .Admitted
    · simp [ok,yes ok]
    simp [no ok,initial,ok]

theorem permission {t cap profile ops policy inputs a}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (regular : ¬Loading.Over t inputs) :
    a.deferred.admitted = true ↔ a.admission = some .Admitted := by
  rw [Route.normal regular] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,load,run⟩ := returned run
  rw [katlang_kernel.complete] at run
  obtain ⟨_,check,run⟩ := returned run
  exact published run ((before_publish check).trans (acquired load))
    (Route.retains check).2.2.2.2.2

end RustM4.Clauses.Permission

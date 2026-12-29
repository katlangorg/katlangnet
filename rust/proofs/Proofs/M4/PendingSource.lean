import Proofs.M4.PendingSteps
import Proofs.M4.ClauseResult
import Proofs.M4.RootReservation
import Proofs.WholeSource

/-! Initial acquisition creates the pending table. The user-editable
resource table supplies responses only. It cannot supply prior verdicts.
This discharges the history premise of the selection result on the actual
configured entry, including syntax errors and early budget exits. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source modules.acquire

private theorem empty {g s table l g'} (run : Loader.new g s table = .ok (l,g')) :
    Fresh l.state := by
  rw [Loader.new] at run
  obtain ⟨_,_,run⟩ := returned run
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  simp only [walk.Pending.new,Modules.new,bind_ok] at run
  cases Result.ok_injective run
  simp [Fresh]

theorem initial {g root p s inputs n m g' result}
    (call : modules.acquire.load g root p s inputs n = .ok (m,g',result)) : Fresh m := by
  unfold modules.acquire.load at call
  cases inputs with
  | none =>
    simp only [Modules.new,bind_ok] at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    simp [Fresh]
  | some =>
    obtain ⟨⟨_,_⟩,start,call⟩ := returned call
    cases root with
    | none => cases Result.ok_injective call; exact empty start
    | some =>
      obtain ⟨_,scan,call⟩ := returned call
      obtain ⟨⟨_,_,_⟩,work,call⟩ := returned call
      cases Result.ok_injective call
      refine executed ?_ work
      rw [Cache.discovered scan]
      exact empty start

private theorem acquired {t d p ops policy inputs l}
    (run : katlang_kernel.acquire t d p ops policy inputs = .ok l) : Fresh l.modules := by
  rw [katlang_kernel.acquire] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,load,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact initial load

private theorem published {a b} (pub : publish a = .ok b) (initials : Fresh a.modules) :
    Fresh b.modules := by
  obtain ⟨flag,read,iff⟩ := Route.decision a
  cases flag
  · rw [publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at pub
    cases Result.ok_injective pub
    exact initials
  cases root : a.root with
  | none =>
    rw [publish,read,bind_ok,ite_eq_left rfl,root] at pub
    cases Result.ok_injective pub
    exact initials
  | some id =>
    obtain ⟨_,_,_,_,rfl,_⟩ := Route.on_root pub (iff.mp rfl) root
    exact initials

theorem fresh {t cap profile ops policy inputs a}
    (run : with_modules t cap profile ops policy inputs = .ok a) : Fresh a.modules := by
  by_cases over : Loading.Over t inputs
  · simp [Fresh,(Route.refused_root run over).pending]
  rw [Route.normal over] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,load,run⟩ := returned run
  rw [katlang_kernel.complete] at run
  obtain ⟨_,pass,pub⟩ := returned run
  apply published pub
  rw [(Route.retains pass).2.2.1]
  exact acquired load

theorem selection {t cap profile ops policy table a}
    (run : with_modules t cap profile ops policy (some table) = .ok a)
    (body : graph.Instance) :
    Completion.SelectedBody a body table ↔ Progress a body table := by
  refine ⟨required,sufficient ?_⟩
  intro x mem _
  simp [fresh run x mem]

theorem over {t cap profile ops policy table a}
    (run : with_modules t cap profile ops policy (some table) = .ok a)
    (large : Loading.Over t (some table)) (body : graph.Instance) :
    Completion.SelectedBody a body table := by
  apply unrequested
  cases found : request a body with
  | none => rfl
  | some =>
    have inside := (pending found).1
    simp [(Route.refused_root run large).pending] at inside

end RustM4.Clauses

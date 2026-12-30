import Proofs.M4.SourceKeyFamily
import Proofs.M4.SourceKeyMembers
import Proofs.M4.SourceKeyLists
import Proofs.M4.SourceKeyTerms

/-! The submitted part determines exactly which class or classes the
tracker adds. A head reuses the value of its earlier pattern group. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys

variable {g : graph.Graph} {s : admission.written.Shapes} {acc : Slice host.Access}

open Structural Completion ParentGraph

variable {t : admission.written.Shapes}

private theorem body {i : graph.Instance} (empty : acc.val = []) (ok : Sound g acc s)
    (call : admission.written.Shapes.visit s g acc (.Body i) = .ok t) :
    Sound g acc t ∧ Includes s t ∧ AvailablePart g t (.Body i) := by
  rw [admission.written.Shapes.visit] at call
  obtain ⟨k,build,call⟩ := returned call
  obtain ⟨u,putKey,call⟩ := returned call
  obtain ⟨a,get,call⟩ := returned call
  obtain ⟨sound,keep,known⟩ := put ok (declarations empty build) putKey
  by_cases kind : a.kind = .Family
  · simp only [kind,bind_ok,ite_true] at call
    obtain ⟨_,make,call⟩ := returned call
    obtain ⟨valid,extend,last⟩ := put sound (family sound.catalog make) call
    exact ⟨valid,keep.thenStep extend,extend.keep known,fun _ _ _ => last⟩
  have eq : u = t := by
    cases how : a.kind <;> simp [how] at kind <;> simpa [how] using call
  subst t
  refine ⟨sound,keep,known,?_⟩
  intro b read yes
  cases Option.some.inj (((Admit.body_iff g _ _).mp get).symm.trans read)
  exact (kind yes).elim

theorem visit {p : Part} {d : Network} {i : graph.Node} (active : Active g i d)
    (here : p ∈ d.nodes) (empty : acc.val = []) (ok : Sound g acc s)
    (ready : Scheduled g s (d.children p))
    (call : admission.written.Shapes.visit s g acc p = .ok t) :
    Sound g acc t ∧ Includes s t ∧ AvailablePart g t p := by
  obtain ⟨_,read,same⟩ := active.direct p here
  cases read with
  | body => exact body empty ok call
  | level =>
    rw [admission.written.Shapes.visit] at call
    cases Result.ok_injective call
    exact ⟨ok,.same _,True.intro⟩
  | @head q =>
    rw [admission.written.Shapes.visit] at call
    cases Result.ok_injective call
    exact ⟨ok,.same _,ready (bare (.Patterns q)) (by simp [same,available,bare])⟩
  | expr =>
    rw [admission.written.Shapes.visit] at call
    obtain ⟨_,build,putKey⟩ := returned call
    exact put ok (expression ok.catalog build) putKey
  | @rows idx xs _ get =>
    have source : graph.Graph.bundle_items g idx = .ok (alloc.vec.Vec.deref xs) := by
      simp [graph.Graph.bundle_items,fetch,get]
    simp only [admission.written.Shapes.visit,newKey,source,bind_ok,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
    obtain ⟨_,build,putKey⟩ := returned call
    refine put ok ?_ putKey
    intro l mark
    have tail := rest_start (alloc.vec.Vec.deref xs)
    rw [deref_val] at tail
    obtain ⟨words,nums⟩ := entries tail ok.catalog mark build
    simp [description,fields,get,words,nums,blank]
  | @patterns idx xs get =>
    have source : graph.Graph.items g idx = .ok (alloc.vec.Vec.deref xs) := by
      simp [graph.Graph.items,fetch,get]
    simp only [admission.written.Shapes.visit,newKey,source,bind_ok,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
    obtain ⟨_,build,putKey⟩ := returned call
    refine put ok ?_ putKey
    intro l mark
    have tail := rest_start (alloc.vec.Vec.deref xs)
    rw [deref_val] at tail
    obtain ⟨words,nums⟩ := patterns tail ok.catalog mark build
    simp [description,fields,get,words,nums,blank]

end RustM4.SourceAdmission.Tracker

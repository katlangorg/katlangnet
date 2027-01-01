import Proofs.M4.SourceSelectingGuards

/-! Before a unit is chosen, its reads of other units get their answers. No
read is added, and every guard that stays is a registered equation. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement SourceChoosing

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {W : graph.Instance → Nat} {c d : signature.Selection} {ks : List signature.Key}

/-- A read that names stored things only. -/
private def Sane (g : graph.Graph) (n : Nat) (r : signature.Read) : Prop := r.reference.val < g.nodes.val.length ∧
  r.identity.val < g.bodies.val.length ∧ Aimed g n r.target ∧ Below n r.guard

private theorem selects_runs (w : World g s f t R) (good : Good g c) {k : signature.Key}
    (low : k.val < c.system.equations.val.length) (i : Usize) : signature.Selection.selects c s k i ⦃ _b => True ⦄ := by
  unfold signature.Selection.selects signature.System.current
  simp only [bind_ok]
  split
  · step with equation_fit good.system low as ⟨e,read,owner,_⟩
    step with level_low w owner as ⟨v,_⟩
  · exact returns rfl trivial

private theorem import_runs (w : World g s f t R) (good : Good g c) (i : Usize) {r : signature.Read}
    (ok : Sane g c.system.equations.val.length r) :
    signature.select.Selection.import c s i r ⦃ o => ∀ x, o = some x → Sane g c.system.equations.val.length x ⦄ := by
  obtain ⟨reference,identity,target,guard⟩ := r
  obtain ⟨node,body,aim,low⟩ := ok
  dsimp only at node body aim low
  have guarded : ∀ (x : signature.Target), Aimed g c.system.equations.val.length x → (match guard with
      | none => Result.ok (some (⟨reference,identity,x,guard⟩ : signature.Read))
      | some k => do
        let b1 ← signature.Selection.selects c s k i
        if b1 then Result.ok (some (⟨reference,identity,x,guard⟩ : signature.Read))
        else do
          let b2 ← signature.Selection.value c (signature.Role.Guarded k)
          if b2 then Result.ok (some (⟨reference,identity,x,none⟩ : signature.Read)) else Result.ok none)
        ⦃ o => ∀ x, o = some x → Sane g c.system.equations.val.length x ⦄ := by
    intro x aim
    cases guard with
    | none => exact returns rfl fun y eq => by cases eq; exact ⟨node,body,aim,.none'⟩
    | some k =>
      step with selects_runs w good (low k rfl) i as ⟨b⟩
      cases b with
      | true => exact returns rfl fun y eq => by cases eq; exact ⟨node,body,aim,low⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        step with value_good good (.Guarded k) as ⟨b⟩
        cases b with
        | true => exact returns rfl fun y eq => by cases eq; exact ⟨node,body,aim,.none'⟩
        | false => exact returns rfl fun y eq => by cases eq
  unfold signature.select.Selection.import
  cases target with
  | External ps => cases guard <;> exact guarded _ aim
  | Equation k =>
    dsimp only
    step with selects_runs w good (show k.val < _ from aim) i as ⟨b⟩
    cases b with
    | true => cases guard <;> exact guarded _ aim
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      step with answer_good good k as ⟨o,stored⟩
      cases o with
      | none => exact returns rfl fun y eq => by cases eq
      | some a => cases guard <;> exact guarded (.External a.patterns) (stored a rfl).2

private theorem inner_runs (w : World g s f t R) (good : Good g c) (i : Usize) :
    ∀ (xs : List signature.Read) (it : Iter signature.Read) (l : alloc.vec.Vec signature.Read), Rest it xs →
      (∀ r ∈ xs, Sane g c.system.equations.val.length r) → (∀ r ∈ l.val, Sane g c.system.equations.val.length r) →
      l.val.length + xs.length ≤ Usize.max →
      signature.select.Selection.boundaries_loop0_loop0 it c.finished c.system c.plans c.forms c.bundles c.gates
        c.cycles c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted s i l
        ⦃ o => (∀ r ∈ o.val, Sane g c.system.equations.val.length r) ∧ o.val.length ≤ l.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it l rest _ sane _
    rw [signature.select.Selection.boundaries_loop0_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨sane,by omega⟩
  | cons r xs ih =>
    intro it l rest all sane fit
    obtain ⟨j,next,tail⟩ := more rest
    rw [signature.select.Selection.boundaries_loop0_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    simp only [List.length_cons] at fit ⊢
    step with import_runs (c := c) w good i (all r (by simp)) as ⟨o,fixed⟩
    cases o with
    | none =>
      refine WP.spec_mono (ih j l tail (fun r h => all r (by simp [h])) sane (by omega)) ?_
      rintro o ⟨ok,few⟩
      exact ⟨ok,by omega⟩
    | some x =>
      obtain ⟨v,push,grown⟩ := RustM2.push l x (by omega)
      simp only [push,bind_ok]
      have size : v.val.length = l.val.length + 1 := by rw [grown]; simp
      refine WP.spec_mono (ih j v tail (fun r h => all r (by simp [h])) (fun r h => ?_) (by omega)) ?_
      · rw [grown,List.mem_append,List.mem_singleton] at h
        rcases h with old | rfl
        · exact sane r old
        · exact fixed r rfl
      · rintro o ⟨ok,few⟩
        exact ⟨ok,by omega⟩

/-- What the boundaries of a unit leave. -/
structure Bordered (g : graph.Graph) (N : Nat) (ks : List signature.Key) (c d : signature.Selection) : Prop where
  good : Good g d
  near : Near c d
  uses : d.system.uses = c.system.uses
  rows : d.system.rows = c.system.rows
  gates : d.gates = c.gates
  reads : reads d.system ≤ reads c.system
  guided : Guided N d.system ks

private theorem borders_runs (w : World g s f t R) (i : Usize) : ∀ (xs : List signature.Key) (it : Iter signature.Key)
    (c : signature.Selection), Rest it xs → Good g c → (∀ k ∈ xs, k ∈ ks ∧ k.val < c.system.equations.val.length) →
      Guided c.system.equations.val.length c.system ks →
      signature.select.Selection.boundaries_loop0 it c s i
        ⦃ d => Bordered g c.system.equations.val.length ks c d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest good _ guided
    rw [signature.select.Selection.boundaries_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨good,.refl c,rfl,rfl,rfl,le_refl _,guided⟩
  | cons k xs ih =>
    intro it c rest good low guided
    obtain ⟨j,next,tail⟩ := more rest
    obtain ⟨mem,small⟩ := low k (by simp)
    rw [signature.select.Selection.boundaries_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with equation_fit good.system small as ⟨e,read,owner,own,sane⟩
    simp only [core.slice.Slice.iter,bind_ok]
    step with inner_runs w good i e.reads.val ⟨alloc.vec.Vec.deref e.reads,0⟩ (alloc.vec.Vec.new signature.Read)
      (by simpa using rest_start (alloc.vec.Vec.deref e.reads))
      (fun r hr => ⟨(sane r hr).1,(sane r hr).2.1,(sane r hr).2.2,guided k mem e read r hr⟩) (by simp)
      (by have := e.reads.property; simp) as ⟨l,fine,few⟩
    step with edit_fit good.system small as ⟨e',back,read',edit⟩
    cases Option.some.inj (read.symm.trans read')
    obtain ⟨fits,list,frame,sum⟩ := edit {e with reads := l} rfl rfl
      (fun r hr => ⟨(fine r hr).1,(fine r hr).2.1,(fine r hr).2.2.1⟩)
    have size : (back {e with reads := l}).equations.val.length = c.system.equations.val.length := by
      rw [list]; simp
    have here : Near c {c with system := back {e with reads := l}} := by
      refine ⟨by rw [frame],?_⟩
      · change (back _).equations.val.map _ = _
        rw [list,List.map_set]
        apply List.ext_getElem?
        intro n
        rw [List.getElem?_set]
        split
        · rename_i eq
          subst eq
          obtain ⟨_,at_k⟩ := List.getElem?_eq_some_iff.mp read
          simp [small,at_k]
        · rfl
    have next := ih j {c with system := back {e with reads := l}} tail ⟨fits,good.answers,good.gates⟩
      (fun k hk => by
        obtain ⟨one,two⟩ := low k (by simp [hk])
        exact ⟨one,by rw [size]; exact two⟩)
      (by
        rw [size]
        exact guided.set list fun _ r hr => (fine r hr).2.2.2)
    refine WP.spec_mono next ?_
    intro d out
    rw [size] at out
    have bound := out.reads
    dsimp only at bound sum
    have few' : l.val.length ≤ e.reads.val.length := by simpa using few
    exact ⟨out.good,here.trans out.near,by rw [out.uses,frame],by rw [out.rows,frame],out.gates,by omega,out.guided⟩

/-- The boundaries of a unit keep the bounds of the selection. -/
theorem boundaries_runs (w : World g s f t R) (good : Good g c) {keys : Slice signature.Key}
    (low : ∀ k ∈ keys.val, k ∈ ks ∧ k.val < c.system.equations.val.length)
    (guided : Guided c.system.equations.val.length c.system ks) (i : Usize) :
    signature.select.Selection.boundaries c s keys i ⦃ d => Bordered g c.system.equations.val.length ks c d ⦄ := by
  unfold signature.select.Selection.boundaries
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact borders_runs w i keys.val _ c (by simpa using rest_start keys) good low guided

end RustM4.Configured.SourceSelecting

import Proofs.M4.ImportOccurrences

/-! When a selected clause joins its modules to a unit, the loader asks
whether a cached target already reaches that unit. The search returns for
every module state whose import lists agree with the splice log. Each
round takes one job. A unit met for the first time adds its direct
imports, repeated ones included. Count the jobs, the splices whose owner
is still to be met and the units already met. The total never exceeds
`Usize.max`, because the log is strictly shorter and a new unit gives up
its own splices. So no push and no insertion fails. The first two counts
alone fall on every round. Cycles are allowed, and the start and the goal
may be unit zero or handles without a source. The theorem says that the
search returns, not what its answer means. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel RustM2 modules.source

namespace SourceCycleReturn

/-- The splices whose owner the search has not met. -/
private def unseen (m : Modules) (us : List graph.Unit) : Nat :=
  m.splices.val.countP fun e => decide (e.owner ∉ us)

/-- A new owner gives up at least one splice for each of its direct imports. -/
private theorem released (m : Modules) {us : List graph.Unit} {v : graph.Unit}
    (new : v ∉ us) : (direct m v).length + unseen m (v::us) ≤ unseen m us := by
  unfold direct unseen
  rw [List.length_filterMap_eq_countP]
  generalize m.splices.val = es
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons]
    by_cases own : e.owner = v
    · have met : e.owner ∈ v::us := own ▸ List.mem_cons_self
      have held : e.owner ∉ us := own ▸ new
      simp only [met,held,not_true_eq_false,not_false_eq_true,decide_false,decide_true,
        Bool.false_eq_true,ite_false,ite_true]
      generalize Option.isSome _ = joined
      cases joined <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    · have same : (e.owner ∉ v::us) ↔ e.owner ∉ us := by simp [own]
      simp only [own,same,ite_false,Option.isSome_none,Bool.false_eq_true]
      omega

/-- Unit zero and an absent handle have no source to expand. -/
private theorem answer (m : Modules) (u : graph.Unit) :
    ∃ o, Modules.source m u = .ok o ∧ ∀ s, o = some s → Recorded m u s := by
  unfold Modules.source
  split
  · exact ⟨none,rfl,by simp⟩
  · rename_i root
    exact ⟨m.sources.val[u.val - 1]?,by simp [lift,RustM4.fetch,RustM3.sub_val],
      fun s read => ⟨root,read⟩⟩

/-- Every import becomes a job, in order and with its repetitions. -/
private theorem pushes {it : Iter graph.Unit} {us xs : List graph.Unit}
    {work : walk.Pending graph.Unit} (tail : Rest it us) (jobs : Stack work xs)
    (room : us.length + xs.length ≤ Usize.max) :
    ∃ next, modules.acquire.reaches_loop0_loop0 it work = .ok next ∧
      Stack next (us.reverse ++ xs) := by
  induction us generalizing it work xs with
  | nil =>
    rw [modules.acquire.reaches_loop0_loop0,exhausted tail,bind_ok]
    exact ⟨work,rfl,jobs⟩
  | cons u us ih =>
    simp only [List.length_cons] at room
    obtain ⟨_,step,rest⟩ := more tail
    obtain ⟨_,push,longer⟩ := jobs.push u (by omega)
    obtain ⟨next,run,done⟩ := ih rest longer (by simp only [List.length_cons]; omega)
    rw [modules.acquire.reaches_loop0_loop0,step,bind_ok]
    refine ⟨next,?_,by simpa using done⟩
    simpa only [uncurry_apply_pair,push,bind_ok] using run

/-- The visited units are a subset of the table, so a fresh key is a new owner. -/
private theorem returns {m : Modules} (imports : ExactImports m) (goal : graph.Unit)
    {work : walk.Pending graph.Unit} {seen : scope.Index Unit} {xs us : List graph.Unit}
    (jobs : Stack work xs) (table : Ownership.Aligned seen)
    (known : ∀ v ∈ us, ∃ y, Ownership.Entry seen v 0#usize y)
    (room : xs.length + unseen m us + seen.entries.val.length ≤ Usize.max) :
    ∃ b, modules.acquire.reaches_loop0 m goal work seen false = .ok b := by
  induction fuel : xs.length + unseen m us using Nat.strong_induction_on
    generalizing work seen xs us with
  | _ n ih =>
    subst fuel
    rw [modules.acquire.reaches_loop0,ite_eq_right Bool.false_ne_true]
    cases xs with
    | nil =>
      rw [jobs.nil,bind_ok]
      exact ⟨false,rfl⟩
    | cons v xs =>
      simp only [List.length_cons] at room ih
      obtain ⟨_,pop,jobs⟩ := jobs.pop
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      by_cases hit : v = goal
      · refine ⟨true,?_⟩
        rw [ite_eq_left hit,modules.acquire.reaches_loop0]
        rfl
      obtain ⟨fresh,after,step,table',new,post⟩ :=
        Ownership.insert table v 0#usize () (by omega)
      rw [ite_eq_right hit,step,bind_ok]
      simp only [uncurry_apply_pair]
      cases fresh with
      | false =>
        obtain rfl : after = seen := by simpa using post
        exact ih _ (by omega) jobs table known (by omega) rfl
      | true =>
        obtain ⟨entries,meaning⟩ : after.entries.val = seen.entries.val ++ [()] ∧
            ∀ i j y, Ownership.Entry after i j y ↔
              Ownership.Entry seen i j y ∨ (i = v ∧ j = 0#usize ∧ y = ()) := by simpa using post
        have less := released m (fun mem => new.mp rfl (known v mem))
        have size : after.entries.val.length = seen.entries.val.length + 1 := by simp [entries]
        have met : ∀ a ∈ v::us, ∃ y, Ownership.Entry after a 0#usize y := by
          intro a mem
          rcases List.mem_cons.mp mem with rfl|old
          · exact ⟨(),(meaning _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
          · exact (known a old).imp fun _ had => (meaning _ _ _).mpr (.inl had)
        obtain ⟨o,read,found⟩ := answer m v
        simp only [ite_true,read,bind_ok]
        cases o with
        | none => exact ih _ (by omega) jobs table' met (by omega) rfl
        | some s =>
          have list := congrArg List.length (imports v s (found s rfl))
          obtain ⟨_,push,jobs⟩ := pushes (rest_start (alloc.vec.Vec.deref s.imports)) jobs
            (by rw [deref_val]; omega)
          simp only [core.slice.Slice.iter,bind_ok,push]
          refine ih _ ?_ jobs table' met ?_ rfl <;>
            simp only [List.length_append,List.length_reverse,deref_val] <;> omega

end SourceCycleReturn

theorem source_cycle_return (m : modules.source.Modules) (u goal : graph.Unit)
    (imports : ExactImports m) (room : m.splices.val.length < Usize.max) :
    ∃ b, modules.acquire.reaches m u goal = .ok b := by
  obtain ⟨_,begin,idle⟩ := Stack.fresh graph.Unit
  obtain ⟨_,init,table,blank,_⟩ := Ownership.empty Unit
  obtain ⟨_,push,jobs⟩ := idle.push u (by simp only [List.length_nil]; omega)
  unfold modules.acquire.reaches
  rw [begin,bind_ok,init,bind_ok,push,bind_ok]
  refine SourceCycleReturn.returns imports goal jobs table (us := []) (by simp) ?_
  have charges := List.countP_le_length (l := m.splices.val)
    (p := fun e => decide (e.owner ∉ ([] : List graph.Unit)))
  simp only [SourceCycleReturn.unseen,blank,List.length_cons,List.length_nil]
  omega

end RustM4.SourceImage.Imported

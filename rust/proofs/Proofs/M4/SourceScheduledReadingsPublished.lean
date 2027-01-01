import Proofs.M4.SourceScheduledReadingsRanks
import Proofs.M4.ExposureRoute
import Proofs.M4.Sort

/-! Every published requirement was found on the path of its member. So its
owner is a stored body. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel RustM2
open Access Access.Root

variable {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts} {map : overlay.Map}
  {l : exposure.levels.Levels} {site owner : graph.Instance} {root : Option graph.Instance}
  {m t : budget.Meter} {e : exposure.Exposure}

private abbrev Housed (l : exposure.levels.Levels) (v : Vec exposure.Requirement) : Prop :=
  ∀ r ∈ v.val, r.owner.val < l.links.val.length

private theorem depth_low : ∀ (i : Option graph.Instance) (d : Usize),
    Returns (fun o => ∀ k, o = some k → owner.val < l.links.val.length)
      (exposure.levels.Levels.depth_loop i l owner d) := by
  apply exposure.levels.Levels.depth_loop.fixpoint_induct l owner
    (motive := fun loop => ∀ i d, Returns (fun o : Option Usize => ∀ k, o = some k →
      owner.val < l.links.val.length) (loop i d))
  · frame_admissible
  intro loop ih i d o run
  cases i with
  | none =>
    cases Result.ok_injective run
    intro k eq
    cases eq
  | some i =>
    dsimp only at run
    simp only [fetch,deref_val,bind_ok] at run
    cases read : l.links.val[i.val]? with
    | none =>
      rw [read] at run
      cases Result.ok_injective run
      intro k eq
      cases eq
    | some y =>
      rw [read] at run
      dsimp only at run
      obtain ⟨d1,_,run⟩ := returned run
      split at run
      · next same =>
        intro _ _
        exact same ▸ (List.getElem?_eq_some_iff.mp read).1
      · obtain ⟨d2,_,run⟩ := returned run
        exact ih _ _ _ run

private theorem required_loop_low : ∀ (it : core.slice.iter.Iter exposure.Need)
    (v : Vec exposure.Requirement), Housed l v →
      Returns (Housed l) (exposure.settle.required_loop it l site v) := by
  apply exposure.settle.required_loop.fixpoint_induct l site
    (motive := fun loop => ∀ it v, Housed l v → Returns (Housed l) (loop it v))
  · frame_admissible
  intro loop ih it v low z run
  obtain ⟨⟨o,jt⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact low
  | some need =>
    obtain ⟨o1,found,run⟩ := returned run
    cases o1 with
    | none => exact ih _ _ low _ run
    | some d =>
      dsimp only at run
      obtain ⟨w,put,run⟩ := returned run
      refine ih _ _ ?_ _ run
      intro r mem
      rw [Host.pushedAny put] at mem
      rcases List.mem_append.mp mem with old | new
      · exact low r old
      · cases List.mem_singleton.mp new
        exact depth_low _ _ _ found d rfl

private theorem member_low {f : exposure.Flow} {i : graph.Member} :
    Returns (Housed f.levels) (exposure.settle.Flow.member f g i) := by
  intro z run
  rw [exposure.settle.Flow.member] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  rw [exposure.settle.required] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨w,made,run⟩ := returned run
  obtain ⟨u,again,_,perm⟩ := sort g w
  cases Result.ok_injective (again.symm.trans run)
  intro r mem
  exact required_loop_low _ _ (fun _ hit => by cases hit) w made r (perm.mem_iff.mp mem)

private theorem classify_low {f : exposure.Flow} :
    Returns (fun z => ∀ v ∈ z.val, Housed f.levels v) (exposure.settle.Flow.classify f g) := by
  have loops : ∀ (v : Vec graph.HostLevel) (i : Usize) (n : graph.Names)
      (v1 : Vec graph.Expression) (v2 : Vec (Vec graph.Node)) (v3 : Vec (Vec graph.Link))
      (v4 : Vec (Vec graph.Pattern)) (v5 : Vec graph.Algorithm) (v6 : Vec graph.Property)
      (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter graph.Property))
      (r : Vec (Vec exposure.Requirement)), (∀ v ∈ r.val, Housed f.levels v) →
        Returns (fun z => ∀ v ∈ z.val, Housed f.levels v)
          (exposure.settle.Flow.classify_loop it f v i n v1 v2 v3 v4 v5 v6 r) := by
    intro v i n v1 v2 v3 v4 v5 v6
    apply exposure.settle.Flow.classify_loop.fixpoint_induct f v i n v1 v2 v3 v4 v5 v6
      (motive := fun loop => ∀ it r, (∀ v ∈ r.val, Housed f.levels v) →
        Returns (fun z => ∀ v ∈ z.val, Housed f.levels v) (loop it r))
    · frame_admissible
    intro loop ih it r low z run
    obtain ⟨⟨o,jt⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact low
    | some y =>
      obtain ⟨i1,_⟩ := y
      obtain ⟨w,made,run⟩ := returned run
      obtain ⟨r1,put,run⟩ := returned run
      refine ih _ _ ?_ _ run
      intro v mem
      rw [Host.pushedAny put] at mem
      rcases List.mem_append.mp mem with old | new
      · exact low v old
      · cases List.mem_singleton.mp new
        exact member_low _ made
  intro z run
  rw [exposure.settle.Flow.classify] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact loops _ _ _ _ _ _ _ _ _ _ _ (by simp) z run

/-- The requirements of a complete derivation name stored bodies. -/
theorem derived_owners {b : Bool} (run : exposure.derive g s facts map root b m = .ok (e,t))
    (full : e.complete = true) (count : e.levels.links.val.length = g.bodies.val.length) :
    Owners g e := by
  obtain ⟨_,_,_,_,_,_,emitted,_,same,_⟩ := (derived run full).2.actual
  intro v hit r mem
  rw [← count,← same]
  exact classify_low _ emitted v hit r mem

/-- The meter after a complete derivation is the meter of its flow. -/
theorem derived_clock {b : Bool} (run : exposure.derive g s facts map root b m = .ok (e,t))
    (full : e.complete = true) : ∃ new start final, exposure.Flow.new g s m = .ok new ∧
      exposure.collect.Flow.collect new g s facts map root = .ok start ∧
        exposure.settle.Flow.solve start = .ok final ∧ final.clock = t := by
  obtain ⟨new,start,final,one,two,three,_,_,_,same⟩ := (derived run full).2.actual
  exact ⟨new,start,final,one,two,three,same⟩

end RustM4.Configured.SourceScheduledReadings

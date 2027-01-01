import Proofs.M4.SourceSealingMarkers
import Proofs.M4.SourceSealingSurvey

/-! Closing, sealing and marking in a row, from the state that a replay leaves. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel SourceChoosing SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {W : graph.Instance → Nat} {n b : Nat} {c d : signature.Selection}

/-- A plan with the lists of an equation after closing has the lists of one before it. -/
private theorem Drawn.near (near : Near c d) {x : signature.seal.Plan} (h : Drawn d x) : Drawn c x := by
  obtain ⟨e,mem,own,parameters⟩ := h
  have hit : (e.owner,e.own,e.link) ∈ d.system.equations.val.map (fun e => (e.owner,e.own,e.link)) :=
    List.mem_map_of_mem mem
  rw [near.2] at hit
  obtain ⟨e',mem',same⟩ := List.mem_map.mp hit
  have same : e'.own = e.own := congrArg (fun x => x.2.1) same
  have answers : d.answers = c.answers := by rw [near.1]
  exact ⟨e',mem',own.trans same.symm,by rw [same,← answers]; exact parameters⟩

/-- After a replay, closing, sealing and marking return for every meter. Every algorithm that a list
of the scopes names has a level. -/
theorem source_concluded (r : Replayed g s f t R W n b c)
    (listed : ∀ i ∈ s.order.val, i.val < s.levels.val.length) (m : budget.Meter) :
    sealing c g s f t m ⦃ d u => Concluded g t R W n b c m d u ⦄ := by
  obtain ⟨⟨c1,m1⟩,run,closed⟩ := finishes (close_runs r.world r.lists r.planted r.good r.sole r.filed r.once
    r.stored r.room r.fit r.space m)
  have closed : Passed g t R W c m (n + 536870912) b c1 m1 := closed
  have near := closed.near
  have answers : c1.answers = c.answers := by rw [near.1]
  have plans : c1.plans = c.plans := by rw [near.1]
  have order : c1.system.order = c.system.order := by rw [near.1]
  have owners : c1.system.equations.val.map (fun e => e.owner) = c.system.equations.val.map fun e => e.owner := by
    have same := congrArg (List.map Prod.fst) near.2
    simpa only [List.map_map,Function.comp_def] using same
  have few : c1.answers.val.length ≤ c1.system.equations.val.length := by
    have same := congrArg List.length owners
    simp only [List.length_map] at same
    rw [answers,same,r.answers]
  unfold sealing
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  refine via _ (source_sealed_plans r.world r.lists closed.good few (by rw [plans]; exact r.plans)
    (source_closed_uses run r.neat) m1) ?_
  rintro ⟨c2,m2⟩ hc
  have hc : Sealed g c1 m1 c2 m2 := hc
  have rows : c2.system.rows = c1.system.rows := by rw [hc.frame]
  have equations : c2.system.equations = c1.system.equations := by rw [hc.frame]
  have gates : c2.gates = c1.gates := by rw [hc.frame]
  have filed : Filed g t R W c2.system := by
    intro i v h
    rw [rows] at h
    exact closed.filed i v h
  simp only [uncurry_apply_pair]
  obtain ⟨⟨d,u⟩,go,flagged⟩ := finishes (source_marked_uses r.world r.lists r.planted hc.good filed
    (by rw [hc.frame]; dsimp only; rw [order]; exact r.stored)
    (by rw [equations,owners]; exact r.alone) listed m2)
  have flagged : Flagged c2 d ∧ Later m2 u := flagged
  refine returns go ?_
  obtain ⟨flag,later⟩ := flagged
  have equations' : d.system.equations = c1.system.equations := by rw [flag.1]; exact equations
  have rows' : d.system.rows = c2.system.rows := by rw [flag.1]
  have gates' : d.gates = c1.gates := by rw [flag.1]; exact gates
  have plans' : d.plans = c2.plans := by rw [flag.1]
  refine ⟨?_,?_,?_,?_,flag.good hc.good,?_,⟨?_,?_⟩,?_,flag.neat hc.neat,
    closed.later.trans (hc.later.trans later)⟩
  · rw [flag.1,hc.frame,near.1]
  · rw [equations']; exact near.2
  · rw [plans',← plans]; exact hc.older
  · intro x h
    rw [plans'] at h
    rcases hc.drawn x h with old | new
    · exact .inl (by rwa [← plans])
    · exact .inr (new.near near)
  · intro i v h
    rw [rows'] at h
    exact filed i v h
  · rw [gates']; exact closed.room.gates
  · have same : reads d.system = reads c1.system := by unfold reads; rw [equations']
    rw [same]; exact closed.room.reads
  · rw [plans']; exact hc.plans

end RustM4.Configured.SourceSealing

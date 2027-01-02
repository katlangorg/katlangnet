import Proofs.M4.SourceKeepingStages
import Proofs.M4.SourceReplayingStages

/-! A plan that keeps the list of its equation names the list of a body of the detected program. So
a rewrite that pays nothing for a list takes one that a body had before. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open SourceReplaying (Assured Awaited Grouping decided_finished reopened_fields waiting_runs clean_iff
  prepare_runs)
open SourceScheduledSettlement SourceAdmission.SourceBranches
open SourceSealing SourceChoosing

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {W D : graph.Instance → Nat} {T : Nat} {c d : signature.Selection}
  {m n u : budget.Meter} {l : Loaded} {a b : Analysis} {y : «structure».solve.Layers}
  {e o : reports.Reports}

private theorem drawn_lists (grouping : Grouping) (x : Awaited g s f t R W D T m)
    (start : signature.Selection.empty = .ok c) (clean : m.failure = none)
    (run : katlang_kernel.signature.complete g s f t c m = .ok (h,d,u)) (done : d.finished = true) :
    ∀ p ∈ d.plans.val, p.own = p.parameters → ∃ y ∈ g.bodies.val, p.parameters = y.parameters := by
  unfold katlang_kernel.signature.complete at run
  obtain ⟨c1,one,run⟩ := returned run
  obtain ⟨_,_,_,idle,_⟩ := reopened_fields one
  split at run
  swap
  · cases Result.ok_injective run
    rw [idle] at done
    cases done
  have go : core.option.Option.is_some m.failure = false := by rw [clean]; rfl
  simp only [go,Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨y,h1,u1⟩,two,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨d1,three,run⟩ := returned run
  obtain ⟨⟨h2,d2,u2⟩,rest,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  cases Result.ok_injective run
  have fine : u.failure = none := (clean_iff _).mp done
  change ∀ p ∈ d2.plans.val, _
  split at rest
  swap
  · rename_i bad
    cases Result.ok_injective rest
    exact absurd ((clean_iff _).mpr fine) bad
  rename_i paid
  have paid := (clean_iff _).mp paid
  obtain ⟨⟨e,k,v⟩,choose,rest⟩ := returned rest
  simp only [uncurry_apply_pair] at rest
  obtain ⟨⟨_,_,_⟩,again,adds,later,wait,_⟩ := finishes (waiting_runs x start clean one two three paid)
  cases Result.ok_injective (again.symm.trans choose)
  have bodies : k.bodies = g.bodies := by rw [adds.program]
  have low : ∀ q ∈ e.system.equations.val, ∃ y ∈ g.bodies.val, q.own = y.parameters := by
    intro q hit
    obtain ⟨y,read,_,eq⟩ := wait.taken.registered.own q hit
    exact ⟨y,List.mem_of_getElem? (bodies ▸ read),eq⟩
  have plain : ∀ p ∈ e.plans.val, ∃ y ∈ g.bodies.val, p.parameters = y.parameters := by
    intro p hit
    obtain ⟨q,mem,eq⟩ := wait.plans p hit
    obtain ⟨y,at_,same⟩ := low q mem
    exact ⟨y,at_,eq.trans same⟩
  obtain ⟨b,_,rest⟩ := returned rest
  split at rest
  · cases Result.ok_injective rest
    exact fun p hit _ => plain p hit
  split at rest
  swap
  · cases Result.ok_injective rest
    exact fun p hit _ => plain p hit
  obtain ⟨ns,Q,ready⟩ := wait.poised grouping v (by rw [later.max_storage]; exact x.limit)
    (by rw [later.max_work]; exact x.work)
  obtain ⟨⟨_,_,_⟩,again,r⟩ := finishes (prepare_runs ready)
  cases Result.ok_injective (again.symm.trans rest)
  intro p hit same
  rcases r.drawn p hit with old | ⟨q,mem,own,_⟩
  · exact plain p old
  · obtain ⟨y,at_,eq⟩ := low q mem
    exact ⟨y,at_,same.symm.trans (own.trans eq)⟩

/-- A plan that keeps the list of its equation names the list of a detected body. -/
theorem Reached.unpaid (R : Reached l a b y m g t h c n e o) (q : Assured) (done : c.finished = true) :
    ∀ p ∈ c.plans.val, p.own = p.parameters → ∃ x ∈ g.bodies.val, p.parameters = x.parameters := by
  obtain ⟨clean,_,_,_,_,_,x,_⟩ := decided_finished q R.chosen done
  obtain ⟨empty,run⟩ := R.chosen.selects
  exact drawn_lists q.grouping x empty clean run done

end RustM4.Configured.SourceKeeping

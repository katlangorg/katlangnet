import Proofs.M4.SourceScheduledSettlementInputs
import Proofs.M4.SourceScheduledSettlementNoted

/-! Detection settles the inputs of one body. It counts the votes of the
body's level, excludes the names that no read asks for, and promotes the
chosen names. Each table grows by at most one entry for every recorded
expression of the level. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

theorem detect_runs (q : Ground g s d) (w : Weighed g s) (h : Kept g past cap top k f c)
    {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    (one : s.inferred.entries.val.length + span s i ≤ Usize.max)
    (two : s.excluded.entries.val.length + span s i ≤ Usize.max) :
    «structure».inputs.Facts.detect f g s i c
      ⦃ u t z => Kept g past cap top k u z ∧ Noted s t (span s i) ⦄ := by
  obtain ⟨h,fuel⟩ := h
  unfold «structure».inputs.Facts.detect
  refine via _ (summary_runs h inside) (fun x _ => ?_)
  split
  · exact returns (x := (f,s,c)) rfl ⟨⟨h,fuel⟩,.start q _⟩
  refine via _ (votes_runs q w h inside) (fun v ok => ?_)
  obtain ⟨a,b,tally⟩ := ok
  refine via _ (iter_runs v.values) (fun it pending => ?_)
  refine via _ (exclude_loop v.values.val it s c pending q.excluded
    (by have := tally.values; omega)) (fun ⟨t,z⟩ ok => ?_)
  obtain ⟨y,rfl,good,few,deps,answers⟩ := ok
  simp only [uncurry_apply_pair]
  refine via _ (unknown_runs v) (fun undecided _ => ?_)
  refine via _ (chosen_runs tally) (fun inputs ok => ?_)
  obtain ⟨stored,small⟩ := ok
  refine via (fun _ => True) (returns rfl trivial) (fun complete _ => ?_)
  obtain ⟨⟨x,back⟩,edit,_,sum,write⟩ := finishes (edit_runs h inside)
  rw [edit,bind_ok]
  simp only [uncurry_apply_pair]
  refine via (fun r => r.1.dependencies = c.dependencies ∧ Quiet r.1 c ∧ r.2 = x) ?_
    (fun ⟨z',x'⟩ ok => ?_)
  · split
    · exact returns rfl ⟨deps,answers,rfl⟩
    · refine via (fun r => r.dependencies = c.dependencies ∧ Quiet r c) ?_
        (fun r ok => returns rfl ⟨ok.1,ok.2,rfl⟩)
      split
      · exact returns rfl ⟨deps,answers⟩
      · exact returns rfl ⟨deps,answers⟩
  obtain ⟨deps,answers,rfl⟩ := ok
  dsimp only at deps answers
  simp only [uncurry_apply_pair]
  refine via (fun _ => True) (returns rfl trivial) (fun bare _ => ?_)
  have ok : ∀ r : Bool, Summed g {x' with
      inputs := inputs, undecided := undecided, complete := complete, has_input := r} := fun r =>
    ⟨sum.row,sum.link,sum.endpoint,sum.surface,sum.direct,sum.target,sum.wait,sum.providers,stored⟩
  obtain ⟨held,offers⟩ := write _ (ok (decide ¬bare = true))
  have again := edit_back h inside edit {x' with
    inputs := inputs, undecided := undecided, complete := complete, has_input := decide ¬bare = true}
  have few' := tally.values
  refine via (fun t => ∃ x, t = {s with inferred := x, excluded := y} ∧ Aligned x ∧
    x.entries.val.length ≤ s.inferred.entries.val.length + inputs.val.length) ?_ (fun t ok => ?_)
  · unfold «structure».inputs.Facts.publish_inputs
    refine via _ (summary_runs held inside) (fun r read => ?_)
    obtain rfl := Option.some.inj (read.1.symm.trans again)
    refine via _ (iter_runs inputs) (fun it pending => ?_)
    exact publish_loop (i := i) inputs.val it {s with excluded := y} pending stored q.inferred
      (by dsimp only; omega)
  obtain ⟨x,rfl,ok,count⟩ := ok
  exact returns rfl ⟨⟨held,(fuel.move offers).keep deps answers⟩,rfl,ok,good,
    by dsimp only; omega,by dsimp only; omega⟩

end RustM4.Configured.SourceScheduledSettlement

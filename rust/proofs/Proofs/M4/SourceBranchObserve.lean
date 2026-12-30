import Proofs.M4.SourceBranchFrame

/-! Agreement changes participation in the reference array and the
per-name exclusions. Both the formation and observation runs preserve
the summary of every branch, including a return on a failed meter. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {domain : graph.Graph} {f t : «structure».Facts}

private theorem excluded {a g s i n c b u} (h : BranchRows domain f)
    (run : agreement.Cover.exclude_open a g s f i n c = .ok (b,t,u)) : BranchRows domain t := by
  rw [agreement.Cover.exclude_open] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  obtain ⟨absent,_,run⟩ := returned run
  by_cases found : core.option.Option.is_some absent = true
  · simp only [ite_eq_left found] at run
    cases Result.ok_injective run; exact h
  simp only [ite_eq_right found] at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some _ =>
    obtain ⟨empty,_,run⟩ := returned run
    cases empty with
    | false => cases Result.ok_injective run; exact h
    | true =>
      obtain ⟨⟨_,_⟩,write,run⟩ := returned run
      cases Result.ok_injective run
      exact h.same rfl

private theorem parent (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes) (n : graph.Name) :
    ∀ o x c b, BranchRows domain x →
      Returns (fun p => BranchRows domain p.2.1) (agreement.Cover.rule_out_loop o a g s x n c b) := by
  apply agreement.Cover.rule_out_loop.fixpoint_induct a g s n
    (motive := fun loop => ∀ o x c b, BranchRows domain x →
      Returns (fun p => BranchRows domain p.2.1) (loop o x c b))
  · frame_admissible
  · intro loop ih o x c b h p run
    dsimp only at run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some i =>
      obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact ih _ _ _ _ (excluded h step) _ run

theorem BranchRows.rule_out {a g s id n c b u} (h : BranchRows domain f)
    (run : agreement.Cover.rule_out a g s f id n c = .ok (b,t,u)) : BranchRows domain t :=
  parent a g s n (some id) f c false h (b,t,u) run

set_option maxHeartbeats 1300000 in
theorem BranchRows.edge {a g s i n c b u} (h : BranchRows domain f)
    (run : agreement.Cover.edge a g s f i n c = .ok (b,t,u)) : BranchRows domain t := by
  rw [agreement.Cover.edge] at run
  obtain ⟨e,_,run⟩ := returned run
  generalize e.term = term at run
  cases term <;> try (cases Result.ok_injective run; exact h)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,mark,run⟩ := returned run
  have indexed : BranchRows domain x := by
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨_,_,mark⟩ := returned mark
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨_,_,mark⟩ := returned mark
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨⟨_,_⟩,write,mark⟩ := returned mark
    cases Result.ok_injective mark
    exact h.reference write _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact indexed
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact indexed.reference write _
  cases Result.ok_injective run
  exact indexed

set_option maxHeartbeats 2300000 in
private theorem occurrences (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) (formation : Bool) :
    ∀ x m flag i, BranchRows domain x →
      Returns (fun p => BranchRows domain p.2.1) (agreement.Cover.apply_loop a g s x id m formation flag i) := by
  apply agreement.Cover.apply_loop.fixpoint_induct a g s id formation
    (motive := fun loop => ∀ x m flag i, BranchRows domain x →
      Returns (fun p => BranchRows domain p.2.1) (loop x m flag i))
  · frame_admissible
  · intro loop ih x m flag i h p run
    dsimp only at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some n =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨e,_,run⟩ := returned run
      obtain ⟨⟨y,_,_,_⟩,read,run⟩ := returned run
      have hy : BranchRows domain y := by
        generalize e.term = term at read
        cases term <;> try (cases Result.ok_injective read; exact h)
        obtain ⟨⟨_,_⟩,_,read⟩ := returned read
        obtain ⟨⟨_,_,_⟩,look,read⟩ := returned read
        cases Result.ok_injective read
        split at look
        · obtain ⟨⟨_,_,_⟩,rule,look⟩ := returned look
          obtain ⟨_,_,look⟩ := returned look
          cases Result.ok_injective look
          exact h.rule_out rule
        cases Result.ok_injective look; exact h
      obtain ⟨⟨z,_,_⟩,step,run⟩ := returned run
      have hz : BranchRows domain z := by
        split at step
        case isFalse => cases Result.ok_injective step; exact hy
        obtain ⟨_,_,step⟩ := returned step
        split at step
        case isFalse => cases Result.ok_injective step; exact hy
        obtain ⟨_,_,step⟩ := returned step
        split at step
        case isFalse => cases Result.ok_injective step; exact hy
        obtain ⟨⟨_,_,_⟩,edge,step⟩ := returned step
        obtain ⟨_,_,step⟩ := returned step
        cases Result.ok_injective step
        exact hy.edge edge
      obtain ⟨⟨ok,_⟩,_,run⟩ := returned run
      cases ok with
      | false => cases Result.ok_injective run; exact hz
      | true => exact ih _ _ _ _ hz _ run

theorem BranchRows.apply_cover {a g s id m b c u} (h : BranchRows domain f)
    (run : agreement.Cover.apply a g s f id m b = .ok (c,t,u)) : BranchRows domain t :=
  occurrences a g s id b f m false _ h (c,t,u) run

private theorem levels (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (formation : Bool) (a : agreement.Cover) :
    ∀ it x m flag, BranchRows domain x → Returns (fun p => BranchRows domain p.2.1)
      (agreement.observe_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m formation a flag) := by
  apply agreement.observe_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 formation a
    (motive := fun loop => ∀ it x m flag, BranchRows domain x →
      Returns (fun p => BranchRows domain p.2.1) (loop it x m flag))
  · frame_admissible
  · intro loop ih it x m flag h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨⟨ok,_,_⟩,step,run⟩ := returned run
      cases ok <;> exact ih j _ _ _ (h.apply_cover step) _ run

theorem BranchRows.observed (g : graph.Graph) (s : scope.Scopes) (x : Facts)
    (m : budget.Meter) (b : Bool) :
    BranchRows domain x → Returns (fun p => BranchRows domain p.2.1) (agreement.observe g s x m b) := by
  intro h p run
  rw [agreement.observe] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  dsimp only at run
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨cover,meter⟩,_,run⟩ := returned run
  change (if core.option.Option.is_none meter.failure then (do
    let iter ← core.slice.Slice.iter s.order.deref
    agreement.observe_loop1 iter g s.levels s.order s.earlier s.start s.regions s.unused
      s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads x meter
      b cover false)
    else Result.ok (false,x,meter)) = Result.ok p at run
  by_cases clear : core.option.Option.is_none meter.failure = true
  · simp only [ite_eq_left clear] at run
    obtain ⟨_,_,run⟩ := returned run
    exact levels g _ _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h _ run
  simp only [ite_eq_right clear] at run
  cases Result.ok_injective run
  exact h

end RustM4.SourceAdmission

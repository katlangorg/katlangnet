import Proofs.M4.SourceScheduledResolutionBegun
import Proofs.M4.AgreedKeys

/-! Agreement writes the table of excluded names and two bits of a reference.
So it keeps the built-in definitions and every summary. -/

namespace RustM4.Configured.SourceScheduledResolution.Native

open Aeneas.Std katlang_kernel Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {z : scope.Scopes} {p : prelude.Prelude} {f t x : «structure».Facts}

/-- Two tables with the same built-in definitions and the same summaries. -/
def Alike (f t : «structure».Facts) : Prop := t.prelude = f.prelude ∧ t.summaries = f.summaries

theorem Alike.same (h : Alike f t) (s : Same z p f) : Same z p t :=
  ⟨h.1.trans s.1,fun i y hit => s.2 i y (by rw [← h.2]; exact hit)⟩

private theorem Alike.refer {i r back} (h : Alike f x) (run : Facts.at x i = .ok (r,back))
    (v : Reference) : Alike f (back v) := by
  have step := References.write (show References x x from rfl) run v
  rw [show back v = _ from step]
  exact h

private theorem excluded {a g s i n c b u} (h : Alike f x)
    (run : agreement.Cover.exclude_open a g s x i n c = .ok (b,t,u)) : Alike f t := by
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
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases Result.ok_injective run
      exact h

private theorem parent (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes) (n : graph.Name) :
    ∀ o x c b, Alike f x →
      Returns (fun p => Alike f p.2.1) (agreement.Cover.rule_out_loop o a g s x n c b) := by
  apply agreement.Cover.rule_out_loop.fixpoint_induct a g s n
    (motive := fun loop => ∀ o x c b, Alike f x →
      Returns (fun p => Alike f p.2.1) (loop o x c b))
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

set_option maxHeartbeats 1300000 in
private theorem Alike.edge {a g s i n c b u} (h : Alike f x)
    (run : agreement.Cover.edge a g s x i n c = .ok (b,t,u)) : Alike f t := by
  rw [agreement.Cover.edge] at run
  obtain ⟨e,_,run⟩ := returned run
  generalize e.term = term at run
  cases term <;> try (cases Result.ok_injective run; exact h)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,mark,run⟩ := returned run
  have indexed : Alike f y := by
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
    exact h.refer write _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact indexed
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact indexed.refer write _
  cases Result.ok_injective run
  exact indexed

set_option maxHeartbeats 1300000 in
private theorem applied (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) (o : Bool) : ∀ x m b i, Alike f x →
    Returns (fun p => Alike f p.2.1) (agreement.Cover.apply_loop a g s x id m o b i) := by
  apply agreement.Cover.apply_loop.fixpoint_induct a g s id o
    (motive := fun loop => ∀ x m b i, Alike f x →
      Returns (fun p => Alike f p.2.1) (loop x m b i))
  · frame_admissible
  intro loop ih x m b i h p run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨n,_,run⟩ := returned run
  cases n with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨e,_,run⟩ := returned run
    obtain ⟨⟨y,_,_,_⟩,named,run⟩ := returned run
    have first : Alike f y := by
      generalize e.term = term at named
      cases term <;> try (cases Result.ok_injective named; exact h)
      obtain ⟨⟨_,_⟩,_,named⟩ := returned named
      obtain ⟨⟨_,_,_⟩,step,named⟩ := returned named
      cases Result.ok_injective named
      split at step
      · obtain ⟨⟨_,_,_⟩,out,step⟩ := returned step
        obtain ⟨_,_,step⟩ := returned step
        cases Result.ok_injective step
        exact parent _ _ _ _ _ _ _ _ h _ out
      cases Result.ok_injective step
      exact h
    obtain ⟨⟨w,_,_⟩,routed,run⟩ := returned run
    have second : Alike f w := by
      split at routed
      · obtain ⟨_,_,routed⟩ := returned routed
        split at routed
        · obtain ⟨_,_,routed⟩ := returned routed
          split at routed
          · obtain ⟨⟨_,_,_⟩,step,routed⟩ := returned routed
            obtain ⟨_,_,routed⟩ := returned routed
            cases Result.ok_injective routed
            exact first.edge step
          cases Result.ok_injective routed; exact first
        cases Result.ok_injective routed; exact first
      cases Result.ok_injective routed; exact first
    obtain ⟨⟨go,_⟩,_,run⟩ := returned run
    cases go with
    | true => exact ih _ _ _ _ second _ run
    | false => cases Result.ok_injective run; exact second

private theorem round (a : agreement.Cover) (g : graph.Graph) (o : Bool)
    (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it x m b, Alike f x →
    Returns (fun p => Alike f p.2.1)
      (agreement.observe_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m o a b) := by
  apply agreement.observe_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 o a
    (motive := fun loop => ∀ it x m b, Alike f x →
      Returns (fun p => Alike f p.2.1) (loop it x m b))
  · frame_admissible
  intro loop ih it x m b h p run
  dsimp only at run
  obtain ⟨⟨n,_⟩,_,run⟩ := returned run
  cases n with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨⟨c,_,_⟩,step,run⟩ := returned run
    have next := applied a g _ n o x m false 0#usize h _ step
    cases c <;> exact ih _ _ _ _ next _ run

/-- One agreement call keeps the built-in definitions and every summary. -/
theorem observed {g : graph.Graph} {s : scope.Scopes} {m u : budget.Meter} {o b : Bool}
    (run : agreement.observe g s f m o = .ok (b,t,u)) : Alike f t := by
  rw [agreement.observe] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · dsimp only at run
    split at run
    · cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      exact round _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨rfl,rfl⟩ _ run
    cases Result.ok_injective run; exact ⟨rfl,rfl⟩
  cases Result.ok_injective run; exact ⟨rfl,rfl⟩

end RustM4.Configured.SourceScheduledResolution.Native

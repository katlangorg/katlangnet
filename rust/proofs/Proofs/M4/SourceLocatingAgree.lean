import Proofs.M4.SourceLocatingSeats
import Proofs.M4.SourceScheduledResolutionAgree

/-! Agreement writes the table of excluded names and two bits of a reference.
So it keeps every stored handle. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {g : graph.Graph} {f t x : «structure».Facts}

/-- Fields outside the recorded handles are free. -/
theorem Lodged.same (h : Lodged g f) (one : t.summaries = f.summaries := by exact rfl)
    (two : t.references = f.references := by exact rfl)
    (three : t.offers.answers = f.offers.answers := by exact rfl) : Lodged g t := by
  constructor
  · rw [one]; exact h.size
  · rw [one]; exact h.kept
  · rw [two]; exact h.levels
  · rw [two]; exact h.heads
  · rw [three]; exact h.answers

private theorem excluded {a s i n c b u} (h : Lodged g x)
    (run : agreement.Cover.exclude_open a g s x i n c = .ok (b,t,u)) : Lodged g t := by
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
      exact h.same

private theorem parent (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes) (n : graph.Name) :
    ∀ o x c b, Lodged g x →
      Returns (fun p => Lodged g p.2.1) (agreement.Cover.rule_out_loop o a g s x n c b) := by
  apply agreement.Cover.rule_out_loop.fixpoint_induct a g s n
    (motive := fun loop => ∀ o x c b, Lodged g x →
      Returns (fun p => Lodged g p.2.1) (loop o x c b))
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
private theorem Lodged.edge {a s i n c b u} (h : Lodged g x)
    (run : agreement.Cover.edge a g s x i n c = .ok (b,t,u)) : Lodged g t := by
  rw [agreement.Cover.edge] at run
  obtain ⟨e,_,run⟩ := returned run
  generalize e.term = term at run
  cases term <;> try (cases Result.ok_injective run; exact h)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,mark,run⟩ := returned run
  have indexed : Lodged g y := by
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
    exact h.mark write _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact indexed
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact indexed.mark write _
  cases Result.ok_injective run
  exact indexed

set_option maxHeartbeats 1300000 in
private theorem applied (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) (o : Bool) : ∀ x m b i, Lodged g x →
    Returns (fun p => Lodged g p.2.1) (agreement.Cover.apply_loop a g s x id m o b i) := by
  apply agreement.Cover.apply_loop.fixpoint_induct a g s id o
    (motive := fun loop => ∀ x m b i, Lodged g x →
      Returns (fun p => Lodged g p.2.1) (loop x m b i))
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
    have first : Lodged g y := by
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
    have second : Lodged g w := by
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
    (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it x m b, Lodged g x →
    Returns (fun p => Lodged g p.2.1)
      (agreement.observe_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m o a b) := by
  apply agreement.observe_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 o a
    (motive := fun loop => ∀ it x m b, Lodged g x →
      Returns (fun p => Lodged g p.2.1) (loop it x m b))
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

/-- One agreement call keeps every stored handle. -/
theorem Lodged.agree {s : scope.Scopes} {m u : budget.Meter} {o b : Bool} (h : Lodged g f)
    (run : agreement.observe g s f m o = .ok (b,t,u)) : Lodged g t := by
  rw [agreement.observe] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · dsimp only at run
    split at run
    · cases Result.ok_injective run; exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      exact round _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ run
    cases Result.ok_injective run; exact h
  cases Result.ok_injective run; exact h

end RustM4.Configured.SourceLocating

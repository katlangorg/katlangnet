import Proofs.M4.RootPromote
import Proofs.M4.FactEdits

/-! An open may be excluded only in the absent table.
Agreement of dot routes writes two participation bits in the
reference array. Neither operation changes provider storage. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

private theorem excluded {a g s i n c b u} (h : Kept base f bound)
    (run : agreement.Cover.exclude_open a g s f i n c = .ok (b,t,u)) : Kept base t bound := by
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
      exact ⟨⟨h.size,h.candidates,h.absent.inserted write,h.branches,h.recovered,h.offered,
        h.provided,h.answers⟩,
        h.prior.declaring,h.prior.offered,h.prior.recovered,h.prior.candidates,h.prior.branches,
        h.prior.posted,h.prior.listed⟩

private theorem parent (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes) (n : graph.Name) :
    ∀ o x c b, Kept base x bound →
      Returns (fun p => Kept base p.2.1 bound) (agreement.Cover.rule_out_loop o a g s x n c b) := by
  apply agreement.Cover.rule_out_loop.fixpoint_induct a g s n
    (motive := fun loop => ∀ o x c b, Kept base x bound →
      Returns (fun p => Kept base p.2.1 bound) (loop o x c b))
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

theorem Kept.rule_out {a g s id n c b u} (h : Kept base f bound)
    (run : agreement.Cover.rule_out a g s f id n c = .ok (b,t,u)) : Kept base t bound :=
  parent a g s n (some id) f c false h (b,t,u) run

set_option maxHeartbeats 1300000 in
theorem Kept.edge {a g s i n c b u} (h : Kept base f bound)
    (run : agreement.Cover.edge a g s f i n c = .ok (b,t,u)) : Kept base t bound := by
  rw [agreement.Cover.edge] at run
  obtain ⟨e,_,run⟩ := returned run
  generalize e.term = term at run
  cases term <;> try (cases Result.ok_injective run; exact h)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,mark,run⟩ := returned run
  have indexed : Kept base x bound := by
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

theorem Keys.rule_out {a g s id n c b u} (h : Keys f bound)
    (run : agreement.Cover.rule_out a g s f id n c = .ok (b,t,u)) : Keys t bound :=
  (h.start.rule_out run).toKeys

theorem Keys.edge {a g s i n c b u} (h : Keys f bound)
    (run : agreement.Cover.edge a g s f i n c = .ok (b,t,u)) : Keys t bound :=
  (h.start.edge run).toKeys

end RustM4.Lookup.Census

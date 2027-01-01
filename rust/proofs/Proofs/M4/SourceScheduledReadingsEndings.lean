import Proofs.M4.SourceScheduledReadingsFalling
import Proofs.M4.SourceScheduledReadingsMoves
import Proofs.M4.SourceScheduledReadingsResolved

/-! The receiver chain of every stored alias ends in a rewritten program. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches
open SourceScheduledRewriting (Falls Elections)
open SourceScheduledChecks (Stood Finite)

variable {g : graph.Graph} {n : graph.Node}

/-- A falling order makes every stored chain finite. -/
theorem finite_of (arena : Schedule.Arena g) (falls : Falls g)
    (low : n.val < g.nodes.val.length) : Finite g n := by
  obtain ⟨rank,down⟩ := falls
  suffices all : ∀ N (n : graph.Node), rank n.val < N → n.val < g.nodes.val.length → Finite g n from
    all _ n (Nat.lt_succ_self _) low
  intro N
  induction N with
  | zero => intro n bad; omega
  | succ N ih =>
    intro n small low
    have read := List.getElem?_eq_getElem low
    refine .intro read fun m k x c dot => ?_
    have less := down _ _ _ _ _ _ read dot
    have ok := arena.terms _ (List.getElem_mem low)
    rw [dot] at ok
    cases ok with
    | ordinary ok => exact ih m (by omega) ok.1

/-- The fact that the walk and the reader need, from the premise that the
rewriting stage already has. -/
theorem rewritten_ends (wide : Usize.max ≠ 4294967295) (elect : Elections) {l : Loaded}
    {a b : Analysis} (h : Stood l a b) (full : b.rewrites.complete = true) :
    Ending b.program := by
  obtain ⟨k,m,g,t,p,n,state⟩ := rewrote h full
  obtain ⟨_,two,three⟩ := clocks state
  have falls := rewritten_falls wide elect state (two.clean (three.clean h.clear)) full
  intro x hit t w kind
  have low := (h.facts.arena.bodies x hit).2.2.2.2.1
  rw [kind] at low
  exact finite_of h.facts.arena falls low

end RustM4.Configured.SourceScheduledReadings

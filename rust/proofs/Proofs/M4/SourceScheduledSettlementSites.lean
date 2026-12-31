import Proofs.M4.SourceScheduledSettlementState

/-! The recorded place of an expression. Its written parents end after
finitely many steps, so the search for the guard of a fallback reference
returns. A read under grace marks adds them to its vote with a checked
addition, which needs one numeric fact about the source: the marks above
the reads of one level fit into a counter. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d : Nat}

/-- The grace marks above an expression count at most `a` and `b`. -/
inductive Marked (g : graph.Graph) (s : scope.Scopes) : graph.Node → Nat → Nat → Prop
  | ends {n : graph.Node} {a b : Nat} (stop : ∀ r m e, s.sites.val[n.val]? = some (some r) →
      r.parent = some m → g.nodes.val[m.val]? = some e → ∀ x l q, e.term ≠ .Grace x l q) :
      Marked g s n a b
  | next {n m : graph.Node} {r : scope.Occurrence} {e : graph.Expression} {x l q} {a b : Nat}
      (read : s.sites.val[n.val]? = some (some r)) (above : r.parent = some m)
      (stored : g.nodes.val[m.val]? = some e) (mark : e.term = .Grace x l q)
      (rest : Marked g s m a b) : Marked g s n (l.val + a) (q.val + b)

/-- All marks above the expressions of one level fit into a counter. -/
def Weighed (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∃ left right : graph.Node → Nat, (∀ n, Marked g s n (left n) (right n)) ∧
    ∀ l ∈ s.levels.val, (l.occurrences.val.map left).sum ≤ Usize.max ∧
      (l.occurrences.val.map right).sum ≤ Usize.max

theorem Rising.parent {n m : graph.Node} {r : scope.Occurrence} (h : Rising g s n)
    (read : s.sites.val[n.val]? = some (some r)) (above : r.parent = some m) : Written g m := by
  cases h with
  | top free =>
    rw [free r read] at above
    cases above
  | up read' above' held _ =>
    cases read.symm.trans read'
    cases above.symm.trans above'
    exact held

theorem site_reads (s : scope.Scopes) (n : graph.Node) :
    scope.Scopes.site s n ⦃ o => o = s.sites.val[n.val]?.join ⦄ := by
  unfold scope.Scopes.site
  simp only [fetch,deref_val,bind_ok]
  cases s.sites.val[n.val]? <;> simp

/-- The guard of a fallback reference is a written expression. -/
theorem fallback_runs (q : Ground g s d) (n : graph.Node) :
    «structure».fallback g s n ⦃ o => ∀ m, o = some m → Written g m ⦄ := by
  have up := q.sites n
  unfold «structure».fallback
  induction up with
  | @top n free =>
    rw [«structure».fallback_loop.eq_def]
    step with site_reads as ⟨o,read⟩
    cases o with
    | none => ends (by simp)
    | some r =>
      have known : s.sites.val[n.val]? = some (some r) := by
        cases site : s.sites.val[n.val]? <;> simp_all
      have none := free r known
      refine via (fun _ => True) (by split <;> ends trivial) (fun b _ => ?_)
      split
      · ends (by simp [none])
      rw [none]
      ends (by simp)
  | @up n m r known above held _ ih =>
    rw [«structure».fallback_loop.eq_def]
    step with site_reads as ⟨o,read⟩
    obtain rfl : o = some r := by rw [read,known]; rfl
    refine via (fun _ => True) (by split <;> ends trivial) (fun b _ => ?_)
    split
    · refine returns rfl fun p hit => ?_
      cases above.symm.trans hit
      exact held
    simp only [above]
    step with expr_runs held as ⟨e⟩
    refine via (fun _ => True) (by split <;> ends trivial) (fun b _ => ?_)
    split
    · exact ih
    ends (by simp)

end RustM4.Configured.SourceScheduledSettlement

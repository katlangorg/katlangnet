import Proofs.M4.BudgetCheck
import Proofs.M4.BudgetRoutes
import Proofs.M4.SourceEnteringFollowed
import Proofs.M4.SourceScheduledSettlementHeights

/-! The text of a loaded clause is a region for the builder. The load ends with a check of the
depth, and a passed check bounds every path below the clause. Old bodies are met only behind a
block or a property, and the builder stops there. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Ownership Structural
open SourceScheduledSettlement (Under Named)

variable {g : graph.Graph} {d : Diagram} {O : graph.Instance → Prop} {body : graph.Instance}

/-- A loaded program and a source are inspected with the same edges and the same prices. -/
theorem sourced (form : Layout g .Loaded d) : Layout g .Source d where
  capacity := form.capacity
  bounded := form.bounded
  arcs := form.arcs
  closed := form.closed
  charges p mem site := by
    obtain ⟨nearest,charge⟩ := form.charges p mem site
    refine ⟨nearest,?_⟩
    generalize d.weight p = w at charge ⊢
    cases charge with
    | body => exact .body
    | level => exact .level
    | rows => exact .rows
    | @expr n e read =>
      have same : frames .Loaded e.term = frames .Source e.term := by cases e.term <;> rfl
      rw [same]
      exact .expr read
    | head read => exact .head read
    | patterns read => exact .patterns read
  bridges p mem e hit := (form.bridges p mem e hit).trans (by cases e.part <;> rfl)

/-- A body as the parser stores it. The body of a family has no rows, no pass has made the body an
alias, and its clauses are as new as the body itself. A member can name an old body, because a
module takes the place of a property that only loads it. That body is no right side of a
deconstruction. -/
structure Unchanged (g : graph.Graph) (O : graph.Instance → Prop) (a : graph.Algorithm) : Prop where
  family : a.kind = .Family → ∀ v, g.rows.val[a.output.val]? = some v → v.val = []
  direct : ∀ m x y, a.kind ≠ .Alias m x y
  members : ∀ m ∈ a.properties.val, ∀ x, g.members.val[m.val]? = some x → O x.body →
    ∀ b, g.bodies.val[x.body.val]? = some b → beforeAssignment b = none
  arms : a.kind = .Family → ∀ x ∈ a.arms.val, ¬O x.body

theorem region_of (form : Layout g .Loaded d) (deep : Under d 300 (.Body body)) (named : Named g)
    (new : ¬O body) (text : ∀ (i : graph.Instance) a, .Body i ∈ d.nodes → ¬O i →
      g.bodies.val[i.val]? = some a → Unchanged g O a) :
    ∃ B N, Region g O B N ∧ B body := by
  have form := sourced form
  refine ⟨fun i => Under d 300 (.Body i) ∧ ¬O i,fun n => Under d 300 (.Expr n),
    ⟨?_,?_,?_,?_,?_,?_,?_⟩,deep,new⟩
  · intro n h
    exact (h.tall form named).weaken (by omega)
  · intro i a ⟨h,_⟩ read v row n mem
    exact ((h.opens form read).entry form row mem).raise (by omega)
  · intro i a ⟨h,new⟩ read v row n mem
    have same := text i a h.1 new read
    by_cases kind : a.kind = .Family
    · rw [same.family kind v row] at mem
      cases mem
    exact ((h.output form read kind same.direct).entry form row mem).raise (by omega)
  · intro i a ⟨h,new⟩ read m mem x get
    by_cases old : O x.body
    · exact .inr ⟨old,(text i a h.1 new read).members m mem x get old⟩
    exact .inl ⟨(h.member form read mem get).raise (by omega),old⟩
  · intro i a ⟨h,new⟩ read kind x mem
    exact ⟨(h.arm form read kind mem).raise (by omega),(text i a h.1 new read).arms kind x mem⟩
  · intro n e i h read term
    by_cases old : O i
    · exact .inr old
    exact .inl ⟨h.block form read term,old⟩
  intro n e xs h read order x mem
  exact h.child form read order mem

/-- A clause that passed the last check of the load is at most 300 frames deep. -/
theorem clause_under (form : Layout g .Loaded d) (here : .Body body ∈ d.nodes) {level : Usize}
    {site : Option graph.Site} (pass : preflight.clause g body level site = .ok none) :
    Under d 300 (.Body body) := by
  have room (limit : Usize) (low : limit.val < Usize.max) :
      (core.num.Usize.saturating_sub limit level).val < Usize.max := by
    rw [RustM3.sub_val]
    omega
  simp only [preflight.clause,lift,bind_ok] at pass
  rcases budget form here (room _ Structural.standard.2.2.2) with ⟨_,first,_⟩ | ⟨err,first,_⟩
  · rw [first,bind_ok] at pass
    rcases budget form here (room _ Structural.standard.2.2.1) with ⟨h,_,tall,low⟩ | ⟨err,last,_⟩
    · rw [RustM3.sub_val,Structural.standard.1] at low
      exact ⟨here,tall.1.raise (by omega)⟩
    simp only [last,bind_ok] at pass
    obtain ⟨_,_,pass⟩ := returned pass
    cases Result.ok_injective pass
  simp only [first,bind_ok] at pass
  obtain ⟨_,_,pass⟩ := returned pass
  cases Result.ok_injective pass

end RustM4.Configured.SourceEntering

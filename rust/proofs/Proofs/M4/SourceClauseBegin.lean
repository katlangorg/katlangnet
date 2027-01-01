import Proofs.M4.SourceGraphGuard
import Proofs.M4.Applied
import Proofs.M4.ClauseFrame
import Proofs.M4.HostMeasure
import Proofs.M4.Index
import Proofs.M4.Reports

/-! A selection begins for every request and every policy, before an
earlier refusal is read. A policy that cancels at once still gets a
meter. The report sink is new, with the whole capacity. An import site
adds at most one entry to its import index for each of the four walks. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

namespace SourceClauseBegin

private theorem chain {α β : Type} {x : Result α} {f : α → Result β}
    (first : ∃ a, x = .ok a) (rest : ∀ a, ∃ b, f a = .ok b) :
    ∃ b, Aeneas.Std.bind x f = .ok b := by
  obtain ⟨a,rfl⟩ := first
  simpa only [bind_ok] using rest a

/-- The limits are computed in every arm. Cancellation and an excessive
source are recorded in the meter. Neither one stops the call. -/
private theorem sized (s : budget.Size) (p : budget.Policy) :
    ∃ m, budget.Meter.sized s p = .ok m := by
  have scales x y : ∃ z, budget.scale x y = .ok z :=
    (HostRules.Cost.scaled x y).imp fun _ => And.left
  unfold budget.Meter.sized budget.min
  repeat' first
    | exact ⟨_,rfl⟩
    | apply scales
    | (refine chain ?_ fun _ => ?_)
    | split

private theorem sink (n : Usize) :
    ∃ s, reports.Reports.with_capacity n = .ok s ∧ Reporting.Summary s [] [] n.val ∧
      Ownership.Aligned s.imports ∧ s.imports.entries.val = [] := by
  obtain ⟨t,make,aligned,blank,_⟩ := Ownership.empty graph.Site
  obtain ⟨s,run,summary⟩ := Reporting.empty n
  refine ⟨s,run,summary,?_⟩
  unfold reports.Reports.with_capacity at run
  rw [make,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨aligned,blank⟩

/-- Each of the `n` walks that are left inserts at most one entry. The
other fields of the sink stay as they were. -/
private theorem anchored (unit : graph.Unit) (site : graph.Site) (n : Nat) :
    ∀ (s : reports.Reports) (tour : Usize), tour.val + n = 4 →
      Ownership.Aligned s.imports → s.imports.entries.val.length ≤ tour.val →
      ∃ t, reports.Reports.anchor_loop s unit site tour = .ok {s with imports := t} ∧
        Ownership.Aligned t ∧ t.entries.val.length ≤ 4 := by
  induction n with
  | zero =>
    intro s tour done aligned small
    refine ⟨s.imports,?_,aligned,by omega⟩
    rw [reports.Reports.anchor_loop,ite_eq_right (by simp [UScalar.lt_equiv]; omega)]
  | succ n ih =>
    intro s tour left aligned small
    have wide := RustM2.room
    obtain ⟨fresh,t,put,valid,_,grown⟩ := Ownership.insert aligned unit tour site (by omega)
    let after := core.num.Usize.saturating_add tour 1#usize
    have next : after.val = tour.val + 1 := RustM3.add_val _ _ (by simp; omega)
    have bound : t.entries.val.length ≤ after.val := by
      cases fresh with
      | false => cases (show t = s.imports from grown); omega
      | true => rw [show t.entries.val = _ from grown.1]; simp; omega
    obtain ⟨u,run,final,four⟩ := ih {s with imports := t} after (by omega) valid bound
    refine ⟨u,?_,final,four⟩
    rw [reports.Reports.anchor_loop,ite_eq_left (by simp [UScalar.lt_equiv]; omega),put]
    simpa only [bind_ok,uncurry_apply_pair,lift] using run

end SourceClauseBegin

open SourceClauseBegin

/-- The request may be unknown or already refused, and the policy may
cancel at once. The program, its modules and its facts are kept. -/
theorem source_clause_begin (a : Analysis) (r : materialization.Request) :
    ∃ b, materialization.begin a r = .ok b ∧
      Origin a.document r.item.body b ∧ b.program = a.program ∧ b.modules = a.modules ∧
      b.deferred = a.deferred ∧ b.facts = a.facts ∧
      Reporting.Summary b.reports [] [] a.document.diagnostics.capacity.val ∧
      Ownership.Aligned b.reports.imports ∧ b.reports.imports.entries.val.length ≤ 4 := by
  obtain ⟨w,rewrites,_⟩ := Applied.start
  obtain ⟨m,meter⟩ := sized ⟨0#usize,0#usize⟩ a.deferred.policy
  obtain ⟨s,start,summary,aligned,blank⟩ := sink a.document.diagnostics.capacity
  obtain ⟨_,cap,_⟩ := Configured.SourceGraphRoom.source_cap m
  unfold materialization.begin budget.Size.none
  simp only [rewrites,meter,cap,start,bind_ok]
  cases r.«import» with
  | none =>
    exact ⟨_,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,summary,aligned,by simp [blank]⟩
  | some site =>
    obtain ⟨t,run,valid,four⟩ := anchored r.item.owner site 4 s 0#usize (by simp) aligned
      (by simp [blank])
    simp only [reports.Reports.anchor,run,bind_ok]
    exact ⟨_,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
      ⟨summary.available,summary.retained,summary.syntaxErrors,summary.errors,summary.total,
        summary.dropped⟩,valid,four⟩

end RustM4.Clauses

import Proofs.M4.Reports
import Proofs.M4.Weights
import Proofs.M4.Iteration
import Proofs.M4.RootReturns

/-! Composition of report writes. The index of import sites and the
refusal flag can change without a new diagnostic. Every other change
in this trace comes from the actual recording function. The trace
includes writes that never reach a display position. -/

namespace RustM4.Reporting

open Aeneas.Std katlang_kernel

abbrev Bag := reports.Reports
abbrev Event := reports.Notice

def fields (s : Bag) :=
  (s.available,s.prefix,s.syntax_errors,s.errors,s.count,s.dropped)

inductive Writes : Bag → Bag → List Event → Prop where
  | keep {s t} : fields s = fields t → Writes s t []
  | add {s t} (n : Event) :
    reports.Reports.record s n.phase n.site n.reason n.severity = .ok t → Writes s t [n]
  | thenDo {s t u xs ys} : Writes s t xs → Writes t u ys → Writes s u (xs ++ ys)

def Adds (s t : Bag) : Prop := ∃ xs, Writes s t xs

variable {s t u : Bag} {xs : List Event}

theorem Adds.refl (s : Bag) : Adds s s := ⟨[],.keep rfl⟩

theorem Adds.trans (a : Adds s t) (b : Adds t u) : Adds s u := by
  obtain ⟨_,one⟩ := a
  obtain ⟨_,two⟩ := b
  exact ⟨_,.thenDo one two⟩

private theorem update {n : Event}
    (call : reports.Reports.record s n.phase n.site n.reason n.severity = .ok t) :
    t.count.val = min Usize.max (s.count.val + 1) := by
  obtain ⟨p,site,reason,level⟩ := n
  cases level <;> simp only [reports.Reports.record,lift,bind_ok,ite_true,
    Bool.false_eq_true,ite_false,ite_self] at call
  all_goals split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    simp [Structural.saturated]
  · split at call <;> cases Result.ok_injective call <;> simp [Structural.saturated]
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    simp [Structural.saturated]
  cases Result.ok_injective call
  simp [Structural.saturated]

theorem Writes.count (h : Writes s t xs) :
    t.count.val = min Usize.max (s.count.val + xs.length) := by
  induction h with
  | @keep a b same =>
    have eq : a.count = b.count := congrArg (fun x => x.2.2.2.2.1) same
    have le : b.count.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt b.count.hBounds
    simp [eq,le]
  | add n call => exact update (n := n) call
  | thenDo _ _ before after =>
    rw [after,before,List.length_append]
    omega

theorem Writes.summary {early late cap} (h : Writes s t xs) (prior : Summary s early late cap)
    (room : s.count.val + xs.length ≤ Usize.max) : Summary t early (late ++ xs) cap := by
  induction h generalizing late with
  | keep same =>
    simp only [fields,Prod.mk.injEq] at same
    obtain ⟨available,kept,raw,errors,total,dropped⟩ := same
    rw [List.append_nil]
    exact ⟨by rw [← available,prior.available],by rw [← kept,prior.retained],
      by rw [← raw,prior.syntaxErrors],by rw [← errors,prior.errors],
      by rw [← total,prior.total],by rw [← dropped,prior.dropped]⟩
  | add n call =>
    obtain ⟨_,written,next⟩ := record _ _ _ _ n prior (by
      rw [prior.total,List.length_singleton] at room
      omega)
    cases Result.ok_injective (call.symm.trans written)
    exact next
  | thenDo first _ left right =>
    rw [List.length_append] at room
    have before := left prior (by omega)
    rw [← List.append_assoc]
    exact right before (by rw [first.count]; omega)

theorem Writes.unsaturated {early late cap} (h : Writes s t xs) (prior : Summary s early late cap)
    (room : t.count.val < Usize.max) : Summary t early (late ++ xs) cap := by
  apply h.summary prior
  have := h.count
  omega

end RustM4.Reporting

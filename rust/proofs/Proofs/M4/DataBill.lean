import Relations.M4.DataEntry
import Proofs.M4.HostSpace

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

variable {g : graph.Graph} {e : host.Entry} {m : Meter}

private theorem paid (w u : Usize) (n k : Nat) (bs : List Bool) :
    debit w u n k bs = .Admitted ↔ bs.length ≤ n ∧ 3 * bs.count true ≤ k := by
  induction bs generalizing n k with
  | nil => simp [debit]
  | cons b bs ih =>
    cases n with
    | zero => simp [debit]
    | succ n =>
      cases b with
      | false => simp [debit,ih]
      | true =>
        by_cases short : k < 3
        · simp [debit,short]
          omega
        · simp [debit,short,ih]
          omega

theorem paid_iff (initial : InitialMeter g m) (bs : List Bool) :
    forecast m bs = .Admitted ↔ FitsBill g bs := by
  unfold forecast FitsBill
  rw [initial.source]
  by_cases stop : 33554432 < nodeUnits g ∨ 134217728 < linkUnits g
  · rw [ite_eq_left stop]
    constructor
    · intro same; cases same
    rintro ⟨nodes,links,_⟩
    omega
  · rw [ite_eq_right stop,paid,initial.empty.1,initial.empty.2,initial.work,initial.storage]
    omega

theorem data_unique (data : DataRoot g (Admit.start e)) {v w : admission.Verdict}
    (one : PlainResult g (Admit.start e) v) (two : PlainResult g (Admit.start e) w) : v = w := by
  obtain ⟨d,m,bs,table,here,init,tape,rfl⟩ := one
  have criterion := plain_iff table here data
  obtain ⟨a,first,got⟩ := (criterion _).mp ⟨d,m,bs,table,here,init,tape,rfl⟩
  obtain ⟨b,second,result⟩ := (criterion _).mp two
  cases Result.ok_injective (first.symm.trans second)
  exact Result.ok_injective (got.symm.trans result)

theorem covered (data : DataRoot g (Admit.start e)) (v : admission.Verdict)
    (charged : PlainResult g (Admit.start e) v) :
    v = .Admitted ↔ FitsData g (Admit.start e) := by
  obtain ⟨d,m,bs,table,here,init,tape,rfl⟩ := charged
  constructor
  · exact fun paid => ⟨d,bs,table,here,tape,(paid_iff init bs).mp paid⟩
  rintro ⟨h,cs,description,atRoot,plan,fits⟩
  have answer : PlainResult g (Admit.start e) .Admitted :=
    ⟨h,m,cs,description,atRoot,init,plan,((paid_iff init cs).mpr fits).symm⟩
  exact data_unique data ⟨d,m,bs,table,here,init,tape,rfl⟩ answer

open ParentGraph
open scoped Classical

/-- Eliminate the charge sequence from the budget test. The answer can
be read from the graph before inspecting the executable traversal. -/
theorem graph_iff (data : DataRoot g (Admit.start e)) :
    FitsData g (Admit.start e) ↔ FitsGraph g (Admit.start e) := by
  let root := Admit.start e
  obtain ⟨_,clock,_,_,init⟩ := Cost.standard g
  have bill {d : Network} {xs : List Part} (table : Admit.Walk.Table g d)
      (here : root ∈ d.nodes) (tour : Tour d [] [root] xs) :
      FitsData g root ↔ nodeUnits g ≤ 33554432 ∧ linkUnits g ≤ 134217728 ∧
        xs.length + 2 * (xs.flatMap (destinations d)).length + 2 ≤
          min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384) ∧
        3 * xs.countP (fun q => decide (Multiple d root q)) ≤ 16777216 := by
    have parts (p) (mem : p ∈ xs) := data _ table here p ((tour.exact p).mp mem)
    obtain ⟨bs,plan,len,keys⟩ := Plain.initial table parts here (data _ table here _ .here) tour
    have actual : PlainResult g root (forecast clock bs) := ⟨d,clock,bs,table,here,init,plan,rfl⟩
    exact (covered data _ actual).symm.trans ((paid_iff init bs).trans
      (by simp only [FitsBill,len,keys,Plain.total]))
  constructor
  · intro fits
    have copy := fits
    obtain ⟨d,_,table,here,_⟩ := copy
    obtain ⟨_,_,seq,_⟩ := Admit.Walk.survey table here
    obtain ⟨xs,tour,_⟩ := seq.visit
    exact ⟨d,xs,table,here,tour,(bill table here tour).mp fits⟩
  rintro ⟨_,_,table,here,tour,small⟩
  exact (bill table here tour).mpr small

end RustM4.HostRules

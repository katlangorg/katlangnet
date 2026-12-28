import Proofs.M4.SingleTier

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Name}
variable {f : Facts} {c : Changes} {w : KatLang.Ident} {mode : scope.Chain}
variable {opt : Option graph.Instance} {rs : List Row}

theorem opened (aligned : Aligned s.properties) (known : Indexed g s) (table : Aligned f.offered)
    (absence : Aligned f.absent) (data : Enumerated f s)
    (index : OpenTables g s f n) (chain : Chain s n w mode opt rs) (prior : Bool)
    (room : c.dependencies.val.length + rs.length ≤ Usize.max)
    (slots : c.answers.val.length + rs.length ≤ Usize.max)
    (funds : c.reads.val + rs.length * scanBound f n ≤ c.allowance.val) :
    ∃ r d, opens.Facts.opened_loop opt f g s n c prior = .ok (r,d) ∧ Opened g s f n rs prior r := by
  induction chain generalizing c prior with
  | endOf =>
    exact ⟨_,c,by rw [opens.Facts.opened_loop];cases prior <;> simp,.endOf prior⟩
  | @cons row rows here _ ih =>
    obtain ⟨summaryAt,read⟩ := data _ _ here.read
    simp only [List.length_cons,Nat.succ_mul] at room slots funds
    have unit : 1 ≤ scanBound f n := by unfold scanBound;omega
    have upper : (charge c).reads.val ≤ c.reads.val + 1 := by
      simp [charge,Structural.saturated]
    have paid : (charge c).reads.val ≤ (charge c).allowance.val := by
      change _ ≤ c.allowance.val
      omega
    have pay : Changes.read c = .ok (true,charge c) := by simp [charged,paid]
    obtain ⟨answer,d,run,cost,fits⟩ := offers (c := charge c) aligned known table absence read index
      (by change c.dependencies.val.length < _;omega)
      (by change c.answers.val.length < _;omega)
    obtain ⟨allowance,_,high,used,written⟩ := cost
    have budget : d.reads.val + rows.length * scanBound f n ≤ d.allowance.val := by
      rw [allowance]
      change _ ≤ c.allowance.val
      omega
    have tier := fits (by omega)
    simp only [charge] at used written
    have remaining : d.dependencies.val.length + rows.length ≤ Usize.max := by omega
    have space : d.answers.val.length + rows.length ≤ Usize.max := by omega
    rw [opens.Facts.opened_loop]
    cases answer with
    | Pending =>
      obtain ⟨r,z,doneAt,lower⟩ := ih true remaining space budget
      exact ⟨r,z,by simp [pay,run,retrieve here,doneAt],.maybe tier lower⟩
    | Missing =>
      obtain ⟨r,z,doneAt,lower⟩ := ih prior remaining space budget
      exact ⟨r,z,by simp [pay,run,retrieve here,doneAt],.empty tier lower⟩
    | _ =>
      refine ⟨_,d,?_,.hit tier (by simp) (by simp)⟩
      cases prior <;> simp [pay,run]

end RustM4.Lookup

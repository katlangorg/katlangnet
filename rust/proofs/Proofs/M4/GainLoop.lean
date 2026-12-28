import Proofs.M4.MayAcquire

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {s : scope.Scopes} {n : graph.Name}
variable {f : Facts} {c : Changes} {w : KatLang.Ident} {mode : scope.Chain}
variable {opt : Option graph.Instance} {rs : List Row} {i : graph.Instance}

theorem may_bind (table : Enumerated f s) (excluded : Aligned s.excluded)
    (entries : Aligned f.candidates) (chain : Chain s n w mode opt rs)
    (room : c.dependencies.val.length < Usize.max) :
    ∃ b d, queries.may_gain_parameter_loop opt f s n mode c = .ok (b,d) ∧
      Gain f s n mode rs b ∧ d.dependencies.val.length ≤ c.dependencies.val.length + 1 ∧
      d.reads = c.reads ∧ d.allowance = c.allowance ∧ d.answers = c.answers := by
  induction chain with
  | endOf =>
    exact ⟨false,c,by rw [queries.may_gain_parameter_loop.eq_def],by simp [Gain],by omega,rfl,rfl,rfl⟩
  | @cons r rs here _ ih =>
    obtain ⟨a,present⟩ := table _ _ here.read
    rcases candidate c here present excluded entries with ⟨yes,step⟩ | ⟨no,step⟩
    · obtain ⟨v,push,eq⟩ := RustM2.push c.dependencies r.id room
      exact ⟨true,{c with dependencies := v},by simp [step,waitFor,Changes.wait,push],
        ⟨fun _ => ⟨r,by simp,yes⟩,fun _ => rfl⟩,by simp [eq],rfl,rfl,rfl⟩
    obtain ⟨b,d,run,gain,size⟩ := ih
    refine ⟨b,d,step.trans run,?_,size⟩
    unfold Gain at gain ⊢
    rw [gain]
    constructor
    · exact fun ⟨v,member,found⟩ => ⟨v,List.mem_cons_of_mem _ member,found⟩
    · rintro ⟨v,member,found⟩
      rcases List.mem_cons.mp member with rfl | rest
      · exact (no found).elim
      exact ⟨v,rest,found⟩

theorem gain (table : Enumerated f s) (excluded : Aligned s.excluded)
    (entries : Aligned f.candidates) (chain : Chain s n w mode (some i) rs)
    (room : c.dependencies.val.length < Usize.max) :
    ∃ b d, queries.may_gain_parameter f s i n mode c = .ok (b,d) ∧
      Gain f s n mode (match mode with | .OpenHead => rs | .Lexical => rs.tail) b ∧
      d.dependencies.val.length ≤ c.dependencies.val.length + 1 ∧
      d.reads = c.reads ∧ d.allowance = c.allowance ∧ d.answers = c.answers := by
  cases mode with
  | OpenHead =>
    obtain ⟨b,d,run,ok,size⟩ := may_bind table excluded entries chain room
    exact ⟨b,d,by simp [queries.may_gain_parameter,run],ok,size⟩
  | Lexical =>
    cases chain with
    | cons here tail =>
      obtain ⟨b,d,run,ok,size⟩ := may_bind table excluded entries tail room
      exact ⟨b,d,by simp [queries.may_gain_parameter,retrieve here,run],ok,size⟩

end RustM4.Lookup

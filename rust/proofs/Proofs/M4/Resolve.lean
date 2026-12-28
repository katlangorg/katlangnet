import Proofs.M4.GainLoop
import Proofs.M4.OrderedOpens

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Name}
variable {f : Facts} {c : Changes} {w : KatLang.Ident} {mode : scope.Chain}
variable {rs : List Row} {i : graph.Instance}

structure TablesAt (g : graph.Graph) (s : scope.Scopes) (f : Facts) : Prop where
  scopeTables : Tables s
  known : Indexed g s
  data : Enumerated f s
  excluded : Aligned s.excluded
  candidates : Aligned f.candidates
  absent : Aligned f.absent
  offered : Aligned f.offered

theorem resolve (ok : TablesAt g s f) (aux : OpenTables g s f n) (chain : Chain s n w mode (some i) rs)
    (room : c.dependencies.val.length + 1 + rs.length ≤ Usize.max)
    (slots : c.answers.val.length + rs.length ≤ Usize.max)
    (funds : c.reads.val + rs.length * scanBound f n ≤ c.allowance.val) :
    ∃ r d, queries.Facts.resolve f g s i n mode c = .ok (r,d) ∧ Answer g s f n w rs mode r := by
  obtain ⟨index,bodies,table,excluded,candidates,absence,offered⟩ := ok
  have pick := direct (usable s index.binders index.promotions index.properties) chain
  simp only [queries.Facts.resolve,pick,bind_ok]
  cases found : judgment rs mode w with
  | some d =>
    cases d with
    | Parameter owner binding => exact ⟨_,c,rfl,.input found⟩
    | Property owner m =>
      cases mode with
      | Lexical => exact ⟨_,c,by simp,.property found (.inl rfl)⟩
      | OpenHead =>
        by_cases directive : m = f.prelude.directive
        · subst m
          exact ⟨_,c,by simp,.directive found⟩
        exact ⟨_,c,by simp [directive],.property found (.inr directive)⟩
  | none =>
    obtain ⟨wait,d,potential,gained,used,reads,allowance,answers⟩ :=
      gain (c := c) table excluded candidates chain (by omega)
    cases mode with
    | OpenHead =>
      exact ⟨_,d,by cases wait <;> simp [potential],.target found gained⟩
    | Lexical =>
      obtain ⟨out,z,run,ok⟩ :=
        opened (c := d) index.properties bodies offered absence table aux chain false (by omega)
          (by rwa [answers]) (by rwa [reads,allowance])
      refine ⟨_,z,?_,.ordinary found gained ok⟩
      cases wait <;> cases out <;> simp [potential,opens.Facts.opened,run,suppress]

end RustM4.Lookup

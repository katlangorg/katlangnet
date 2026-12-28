import Proofs.M4.Program
import Proofs.M4.Route
import Proofs.WholeSource

/-! Composition from the source parser through the real M4 entry.
The two diagnostic paths and admission failure return no evaluation.
The execution case reads its values from the admitted graph and recovers
the original M2 relation for each original-domain execution. -/

namespace RustM3.Projection

open Aeneas.Std katlang_kernel RustM2 RustM4

theorem classification : Classified := by
  intro t out result
  rw [katlang_kernel.run] at result
  obtain ⟨a,analysis,result⟩ := RustM4.returned result
  obtain ⟨read,gate⟩ := Route.process analysis
  obtain ⟨eq,action⟩ := Route.finish result
  refine ⟨a.document,read,?_⟩
  have fresh : out.input.document = a.document := by rw [eq]
  cases v : a.admission with
  | none =>
    rw [v] at action
    have barred : ¬ Admissible out.input := by rw [eq,←gate,v];simp
    rcases Nat.eq_zero_or_pos a.document.diagnostics.errors.val with clean | bad
    · exact .later fresh clean barred (by rw [eq,v]) action
    exact .diagnosed fresh bad (by rw [eq,v]) action
  | some verdict =>
    have ok : Admissible a := gate.mp (by rw [v];rfl)
    have ready : Admissible out.input := eq.symm ▸ ok
    have named : out.input.admission = some verdict := by rw [eq,v]
    by_cases good : verdict = .Admitted
    · subst verdict
      obtain ⟨id,root⟩ := Option.isSome_iff_exists.mp ok.2
      rw [v,root] at action
      obtain ⟨r,step,observed⟩ := action
      cases r with
      | Err => exact .limited fresh ready named observed
      | Ok r =>
        obtain ⟨size,_,p,plan,run⟩ := Items.executed step
        obtain ⟨w,view,retained⟩ := clear plan
        have clean := ok.1.1
        exact .execution fresh ready named observed size view retained run (executed run)
          (representation read clean view (.ran read clean size plan run))
    refine .refused fresh ready named good ?_
    cases verdict <;> simp_all only [not_true_eq_false]

end RustM3.Projection

namespace RustM3

open Aeneas.Std katlang_kernel RustM2 Grammar RustM4

theorem source_execution (text : Units) {out} (run : katlang_kernel.run text = .ok out) :
    ∃ d, parser.parse text lexer.MAX_NOTICES .Native = .ok d ∧
      Spec language text lexer.MAX_NOTICES .Native d ∧ Projection.Case text d out := by
  obtain ⟨d,actual,observed⟩ := Projection.classification text out run
  obtain ⟨_,read,spec⟩ := source_parser text lexer.MAX_NOTICES .Native
  cases Result.ok_injective (actual.symm.trans read)
  exact ⟨d,actual,spec,observed⟩

theorem run_rejection (text : Units) {out} (run : katlang_kernel.run text = .ok out)
    (bad : ¬ Accepts language text .Native) :
    out.input.admission = none ∧ out.execution = none := by
  obtain ⟨d,read,_,seen⟩ := source_execution text run
  obtain ⟨_,get,_,err⟩ := source_rejection text lexer.MAX_NOTICES .Native bad
  cases Result.ok_injective (read.symm.trans get)
  cases seen with
  | diagnosed _ _ stop absent => exact ⟨stop,absent⟩
  | later _ clean => omega
  | refused same yes | limited same yes | execution same yes =>
    have clean := yes.1.1
    rw [same] at clean
    omega

theorem result_from_graph (text : Units) {out r} (run : katlang_kernel.run text = .ok out)
    (report : out.execution = some (.Ok r)) :
    out.input.admission = some .Admitted ∧
    ∃ id program, out.input.root = some id ∧
      exposure.rows.Exposure.gate out.input.exposure out.input.program id = .ok .Ready ∧
      elaboration.elaborate text out.input id = .ok (.Ok program) ∧
      evaluation.execute program = .ok (.Ok r) ∧
      Items.Agrees out.input.program id program ∧ Projected text (.Ok r) := by
  rw [katlang_kernel.run] at run
  obtain ⟨a,analysis,result⟩ := RustM4.returned run
  obtain ⟨read,gate⟩ := Route.process analysis
  obtain ⟨eq,action⟩ := Route.finish result
  have approved : a.admission = some .Admitted := by
    by_contra fail
    rw [Route.no_admission _ _ fail] at result
    cases Result.ok_injective result
    cases report
  have ok := gate.mp (by rw [approved];rfl)
  obtain ⟨id,root⟩ := Option.isSome_iff_exists.mp ok.2
  rw [approved,root] at action
  obtain ⟨y,step,same⟩ := action
  cases Option.some.inj (report.symm.trans same)
  obtain ⟨size,ready,program,plan,executed⟩ := Items.executed step
  have generated : elaboration.elaborate text a id = .ok (.Ok program) := by
    simp [project_execution,ready] at step
    obtain ⟨p,h,step⟩ := RustM4.returned step
    cases p with
    | Err => simp at step
    | Ok p =>
      cases core.result.Result.Ok.inj (plan.unique (Items.prepared h).2)
      exact h
  rw [eq]
  exact ⟨approved,id,program,root,ready,generated,executed,(Items.handoff generated).2.2,
    .ran read ok.1.1 size plan executed⟩

theorem integrated_observation {text : Units} {p : Parsed} (input : Input text p)
    {out r} (run : katlang_kernel.run text = .ok out)
    (report : out.execution = some (.Ok r)) :
    issueFor p = none ∧ Live text p.worksheet r := by
  obtain ⟨_,_,_,_,_,_,executed,_,retained⟩ := result_from_graph text run report
  obtain ⟨_,other,seen⟩ := source_observation text p input
  cases retained.unique other
  cases issue : issueFor p with
  | none => rw [issue] at seen; exact ⟨rfl,seen⟩
  | some why =>
    rw [issue] at seen
    exact (Projection.executed executed why seen.1).elim

end RustM3

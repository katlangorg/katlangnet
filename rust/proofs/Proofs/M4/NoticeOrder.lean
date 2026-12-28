import Relations.M4.FixedAccess
import Proofs.M4.Reports
import Proofs.M4.Priority

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2 Reporting

variable {g : graph.Graph} {s : scope.Scopes} {r : scope.Level} {a : graph.Algorithm}
variable {i : graph.Instance}

theorem can_change (owner : s.levels.val[i.val]? = some r)
    (body : g.bodies.val[i.val]? = some a) :
    scope.deferred.Scopes.fixed_binding s g i =
      .ok (r.fixed_list || explicitHead a.kind) := by
  cases h : r.fixed_list <;> cases k : a.kind <;>
    simp [scope.deferred.Scopes.fixed_binding,scope.Scopes.level,owner,fetch,h,
      (Admit.body_iff g i a).mpr body,k,explicitHead]

theorem unused (owner : s.levels.val[i.val]? = some r) :
    scope.deferred.Scopes.independent s i = .ok (unaffected s r) := by
  by_cases h : r.region = 0#usize
  · simp [scope.deferred.Scopes.independent,scope.Scopes.level,owner,fetch,h,unaffected]
  cases hit : s.unused.val[r.region.val - 1]? with
  | none => simp [scope.deferred.Scopes.independent,scope.Scopes.level,owner,fetch,h,
      lift,RustM3.sub_val,unaffected,hit]
  | some b =>
    cases b <;> simp [scope.deferred.Scopes.independent,scope.Scopes.level,owner,fetch,h,
      lift,RustM3.sub_val,unaffected,hit]

theorem permits (stop : Option budget.Stop) :
    reportable stop = .ok (keepDenials stop) := by
  cases stop with
  | none => simp [reportable,keepDenials]
  | some k => cases k <;> simp [reportable,keepDenials]

theorem ordered_notices {it : Iter Denial} {ds : List Denial}
    {prior : reports.Reports} {early late cap}
    (tail : Rest it ds) (readable : ∀ d ∈ ds, Addressed g d)
    (history : Summary prior early late cap)
    (space : early.length + late.length + ds.length ≤ Usize.max) :
    ∃ out, reports.Reports.denials_loop it prior g = .ok out ∧
      Summary out early (late ++ ds.filterMap (issue g)) cap := by
  induction ds generalizing it prior late with
  | nil =>
    exact ⟨prior,by rw [reports.Reports.denials_loop,exhausted tail];simp,
      by simpa using history⟩
  | cons d ds ih =>
    obtain ⟨j,get,rest⟩ := more tail
    simp only [List.length_cons] at space
    obtain ⟨x,hit⟩ := readable d (by simp)
    have ready := fun e h => readable e (List.mem_cons_of_mem d h)
    have site := (Admit.expr_iff g _ x).mpr hit
    obtain ⟨t,recorded,next⟩ := Reporting.record prior early late cap (notice d x)
      history (by omega)
    obtain ⟨out,run,result⟩ := ih rest ready next (by simp;omega)
    have posted : reports.Reports.error prior .Exposure x.site (.Denied d) = .ok t := recorded
    refine ⟨out,?_,?_⟩
    · rw [reports.Reports.denials_loop,get,bind_ok]
      simp [site,posted,run]
    simpa [List.filterMap_cons,issue,hit] using result

theorem checked_notices {a : Analysis} {denied : Vec Denial} {clock : budget.Meter}
    {early late cap} (run : exposure.checks.Exposure.check a.exposure a.program
      ⟨a.scopes,a.facts,a.map⟩ a.selection i a.meter = .ok (denied,clock))
    (readable : ∀ d ∈ denied.val, Addressed a.program d)
    (history : Summary a.reports early late cap)
    (space : early.length + late.length + denied.val.length ≤ Usize.max) :
    ∃ out, check_reads a i = .ok {a with meter := clock, reports := out} ∧
      Summary out early (late ++ if keepDenials clock.failure then
        denied.val.filterMap (issue a.program) else []) cap := by
  cases keep : keepDenials clock.failure with
  | false =>
    exact ⟨a.reports,by simp [check_reads,run,permits,keep],by simpa using history⟩
  | true =>
    have tail : Rest ⟨alloc.vec.Vec.deref denied,0⟩ denied.val := by simp [Rest]
    obtain ⟨out,done,summary⟩ := ordered_notices tail readable history space
    exact ⟨out,by simp [check_reads,run,permits,keep,reports.Reports.denials,
      core.slice.Slice.iter,done],by simpa using summary⟩

end RustM4.Access

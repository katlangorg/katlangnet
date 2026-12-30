import Proofs.M4.ImportPostpone

/-! No directive issues a request when parsing blocked the submitted
program. The loader still diagnoses a missing target and an active
target before testing the syntax flag. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {l : Loader} {x : modules.discover.Load} {g : graph.Graph} {c : Context}
  {inputs : modules.source.Inputs} {n : reports.Reports}

private theorem stopped_target (cold : Loading.Cold l) (stop : l.state.syntax_blocked = true)
    (align : Ownership.Aligned l.targets) (now : x.branch = none)
    {word} (fixed : x.form = .Static word) :
    ∃ out, Loader.visit l g n inputs c x = .ok (missing l,g,out) := by
  obtain ⟨target,lookup,_⟩ := Ownership.indexed align word 0#usize
  simp only [Loader.visit,Loader.spelling,now,fixed,bind_ok,uncurry_apply_pair,
    core.option.Option.is_some,Option.isSome,Bool.false_eq_true,ite_false,Loading.placed,lookup]
  cases target with
  | none =>
    obtain ⟨out,run,_⟩ := refusal l n (Loading.origin l c x) .Target
    exact ⟨out,by rw [run,bind_ok];rfl⟩
  | some t =>
    have active : ∃ used, Loader.is_active l t.index = .ok used := by
      simp only [Loader.is_active,fetch,RustM2.deref_val,bind_ok]
      cases l.active.val[t.index.val]? <;> exact ⟨_,rfl⟩
    obtain ⟨used,get⟩ := active
    simp only [get,bind_ok]
    cases used
    · simp only [Bool.false_eq_true,ite_false,fetch,RustM2.deref_val,bind_ok]
      cases hit : l.cached.val[t.index.val]? with
      | none => exact ⟨n,by simp [missing,stop]⟩
      | some o =>
        cases o with
        | none => exact ⟨n,by simp [missing,stop]⟩
        | some u => exact (cold _ u hit).elim
    obtain ⟨out,run,_⟩ := refusal l n (Loading.origin l c x) (.Cycle t.url)
    exact ⟨out,by rw [ite_eq_left rfl,run,bind_ok];rfl⟩

theorem blocked_visit (cold : Loading.Cold l) (stop : l.state.syntax_blocked = true)
    (align : Ownership.Aligned l.targets) (now : x.branch = none) :
    ∃ out, Loader.visit l g n inputs c x = .ok (missing l,g,out) := by
  let site := Loading.origin l c {x with branch := none}
  have diagnostic (issue : modules.source.Issue) :
      ∃ out, reports.Reports.error n .Loading site (.Loading issue) = .ok out :=
    Configured.report _ _ _ _ _
  obtain ⟨_,runtime⟩ := diagnostic .Runtime
  obtain ⟨_,arity⟩ := diagnostic .Arity
  obtain ⟨_,literal⟩ := diagnostic .NonLiteral
  simp only [site,Loading.origin] at runtime arity literal
  cases form : x.form
  · exact stopped_target cold stop align now form
  all_goals
    simp only [Loader.visit,Loader.spelling,now,bind_ok,uncurry_apply_pair,form,
      core.option.Option.is_none,Loading.placed,Loading.origin,runtime,arity,literal,Option.isNone,ite_true]
    exact ⟨_,rfl⟩

end RustM4.SourceImage.Imported

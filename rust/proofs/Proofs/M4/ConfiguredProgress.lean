import Proofs.M4.PendingSource

/-! Factor out the identical source computation demanded by the source
and report obligations. The public analyzer and the configured caller
use the same inputs, including the native default budget and empty
operation slice. A selected body requires a real request first. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def Supports : Prop :=
  ∀ text keep errors links, Required.SupportCase text keep errors links →
    ∀ (cap : Usize) (profile : reader.Profile), ∃ t : RustM3.Units, ∃ a,
      t.val = RustM2.Encoding.units text ∧ analyze t cap profile = .ok a ∧
        Required.SupportDecision a keep errors links

def Total : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs →
    ∃ a, with_modules t cap profile ops policy inputs = .ok a

/-- Only actual pending selections, on the very resource table used for
the initial analysis. Every successful initial return is covered. -/
def Requests : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬ Loading.Over t (some table) → ∀ a,
      with_modules t cap profile ops policy (some table) = .ok a →
      ∀ body, Clauses.Progress a body table

theorem standard (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    {ops : Slice prelude.Operation} (empty : ops.val = []) :
    analyze t cap profile = with_modules t cap profile ops ⟨1073741824#usize,none⟩ none := by
  let blank : Slice prelude.Operation := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
  have eq : ops = blank := by apply Slice.ext; exact empty
  rw [eq]
  simp only [analyze,lift,bind_ok,katlang_kernel.process,with_policy,budget.Policy.standard,
    budget.MAX_BYTES,blank]

theorem native (total : Total) (t : RustM3.Units) (cap : Usize) (profile : reader.Profile) :
    ∃ a, analyze t cap profile = .ok a := by
  let blank : Slice prelude.Operation := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
  rw [standard t cap profile (ops := blank) rfl]
  have nil : blank.val = [] := rfl
  exact total _ _ _ _ _ _ (by simp [CallerTables.Fits,CallerTables.resources,nil])

theorem provisional {t cap profile ops policy inputs a}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (wait : a.provisional = true) : a.admission = none ∧ deliver t a = .ok ⟨a,none⟩ := by
  have no : a.admission = none := by
    by_cases over : Loading.Over t inputs
    · exact (Route.refused_root run over).stopped
    cases named : a.admission with
    | none => rfl
    | some =>
      have clear := ((Route.entry run over).2.2.2.mp (by simp [named])).1.2.1
      rw [clear] at wait
      contradiction
  exact ⟨no,Route.no_admission t a (by simp [no])⟩

theorem progress : Completion.SourceProgress ↔ Supports ∧ Total ∧ Requests := by
  constructor
  · rintro ⟨support,all⟩
    refine ⟨?_,?_,?_⟩
    · intro text keep errors links family cap profile
      obtain ⟨t,ops,a,source,empty,run,verdict⟩ := support text keep errors links family cap profile
      exact ⟨t,a,source,(standard t cap profile empty).trans run,verdict⟩
    · intro t cap profile ops policy inputs fits
      obtain ⟨a,run,_⟩ := all t cap profile ops policy inputs fits
      exact ⟨a,run⟩
    intro t cap profile ops policy table fits _ a run body
    obtain ⟨_,read,_,_,bodies⟩ := all t cap profile ops policy (some table) fits
    cases Result.ok_injective (read.symm.trans run)
    exact Clauses.required (bodies table rfl body)
  rintro ⟨support,total,requests⟩
  constructor
  · intro text keep errors links family cap profile
    obtain ⟨t,a,source,run,verdict⟩ := support text keep errors links family cap profile
    let blank : Slice prelude.Operation := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
    exact ⟨t,blank,a,source,rfl,(standard t cap profile (ops := blank) rfl).symm.trans run,verdict⟩
  intro t cap profile ops policy inputs fits
  obtain ⟨a,run⟩ := total t cap profile ops policy inputs fits
  refine ⟨a,run,?_,provisional run,?_⟩
  · by_cases over : Loading.Over t inputs
    · exact .inl (Route.refused_root run over)
    obtain ⟨_,get,spec⟩ := RustM3.source_parser t cap profile
    cases Result.ok_injective (get.symm.trans (Route.entry run over).1)
    exact .inr ⟨over,spec⟩
  intro table eq body
  subst inputs
  by_cases over : Loading.Over t (some table)
  · exact Clauses.over run over body
  exact (Clauses.selection run body).mpr (requests _ _ _ _ _ _ fits over a run body)

end RustM4.Configured

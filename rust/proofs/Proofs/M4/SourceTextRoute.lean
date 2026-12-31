import Proofs.M4.RootSource
import Proofs.M4.TerminalNotices
import Proofs.M4.Visibility

/-! A selected clause is copied from the text that source analysis kept.
One call keeps it, after settlement and before detection, selection and
the rewrite. It reads the acquired program, so its opening and output
rows are the ones that the parser and the loader made. Later stages
write other fields of the deferred state, whatever the verdict. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

namespace SourceTextRoute

private theorem acquired {t d profile ops policy inputs l}
    (call : acquire t d profile ops policy inputs = .ok l) :
    l.deferred.text.val = [] := by
  rw [acquire] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,made,call⟩ := returned call
  cases Result.ok_injective call
  rw [materialization.Deferred.new] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  rfl

private theorem opened {l a old root}
    (call : katlang_kernel.begin l = .ok (a,old,root)) :
    a.prelude = l.prelude ∧ a.deferred = l.deferred := by
  rw [katlang_kernel.begin] at call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl⟩

/-- A promotion and an exclusion each write one table of names. An
uncertain open writes one level. The regions stay as they were built. -/
private theorem settled {s t} (steps : Ownership.Settlement.Updates t s) :
    t.regions = s.regions := by
  induction steps with
  | refl => rfl
  | promoted _ _ same | excluded _ _ same | flag _ _ same => exact same

/-- After resolution the passes can write only the identity history of
the deferred state. -/
private theorem passed {l b first old root staged} (call : passes l = .ok b)
    (enter : katlang_kernel.begin l = .ok (first,old,root))
    (solve : resolve first root = .ok staged) :
    b.deferred.text = staged.deferred.text := by
  rw [passes] at call
  obtain ⟨⟨_,_,_⟩,start,call⟩ := returned call
  cases Result.ok_injective (enter.symm.trans start)
  obtain ⟨_,again,call⟩ := returned call
  cases Result.ok_injective (solve.symm.trans again)
  obtain ⟨⟨d,_⟩,choice,call⟩ := returned call
  have keep : d.text = staged.deferred.text := by
    split at choice
    · obtain ⟨_,_,named⟩ := returned choice
      obtain ⟨⟨_,_⟩,_,named⟩ := returned named
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective named)
      rfl
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective choice)
    rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,classified,call⟩ := returned call
  obtain ⟨_,_,_,_,_,rfl,_⟩ := Applied.classified classified
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  change Configured.conclude _ = _ at call
  obtain ⟨_,ended,_⟩ := Configured.concluded _
  cases Result.ok_injective (call.symm.trans ended)
  exact keep

/-- A refusal keeps the deferred state. An admission writes its flag and
the undecided bodies. -/
private theorem published {a b} (call : publish a = .ok b) :
    b.deferred.text = a.deferred.text := by
  rw [publish] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases root : a.root <;> rw [root] at call
    · cases Result.ok_injective call
      rfl
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨_,record,call⟩ := returned call
      cases Result.ok_injective call
      rw [materialization.record_admission] at record
      obtain ⟨_,_,record⟩ := returned record
      cases Result.ok_injective record
      rfl
    cases Result.ok_injective call
    rfl
  cases Result.ok_injective call
  rfl

end SourceTextRoute

open SourceTextRoute

/-- Any published verdict suffices, a refusal included. The builder may
still return no region, in which case this call keeps nothing. -/
theorem source_text_route {t cap profile ops policy inputs a v}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) :
    ∃ l start, acquire t a.document profile ops policy inputs = .ok l ∧
      scope.build l.program l.prelude l.root = .ok start ∧
      ∃ (d : materialization.Deferred) (s : scope.Scopes) (u : materialization.Deferred),
        d.text.val = [] ∧ s.regions = start.regions ∧
        materialization.Deferred.retain d l.program s l.prelude = .ok u ∧
        a.deferred.text = u.text := by
  obtain ⟨_,_,l,_,_,_,_,load,pass,ready,pub,_⟩ := Access.source_entry call verdict
  obtain ⟨_,first,_,_,staged,enter,solve,built,empty,program,_,rewrites,_,_,whole⟩ :=
    Access.inspected pass
  obtain ⟨trace,plain⟩ := Applied.starting solve (Applied.initial_selection empty)
    (rewrites ▸ ready.2.2.2.2.2.1)
  obtain ⟨layers,_,_,_,_,_,_,_,_,settle,keep,_⟩ := trace.stages
  obtain ⟨prelude,deferred⟩ := opened enter
  rw [program,prelude,deferred] at keep
  rw [whole plain trace.clean] at built
  exact ⟨l,first.scopes,load,built,{l.deferred with layers},staged.scopes,staged.deferred,
    acquired load,settled (Ownership.Settlement.updates settle),keep,
    (published pub).trans (passed pass enter solve)⟩

end RustM4.Clauses

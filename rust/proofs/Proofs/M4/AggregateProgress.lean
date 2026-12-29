import Proofs.M4.InactiveBegin
import Proofs.M4.ConfiguredProgress

/-! A root over the configured aggregate limit takes the actual early
refusal path for every diagnostic capacity, profile and budget policy.
Neither the supplied operations nor the resource table is visited. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel SourceImage

theorem aggregate (length limit cap : Usize) (profile : reader.Profile)
    (policy : budget.Policy) :
    ∃ a, aggregate_refusal length limit cap profile policy = .ok a := by
  let t := Array.to_slice (Aeneas.Std.Array.empty U16)
  let ops := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)
  have noOps : ops.val = [] := rfl
  have fit : CallerTables.Fits ops none := by
    simp [CallerTables.Fits,CallerTables.resources,noOps]
  obtain ⟨g,init,room,blank⟩ := prepared (358 + Allocation.cost ops.val + 1)
    (by have := Allocation.caller fit;omega)
  obtain ⟨c,size⟩ : ∃ c, (if cap > lexer.MAX_NOTICES then Result.ok lexer.MAX_NOTICES
      else Result.ok cap) = .ok c := by split <;> exact ⟨_,rfl⟩
  obtain ⟨tree,start⟩ : ∃ tree, raw.Tree.new = .ok tree := ⟨_,rfl⟩
  obtain ⟨ds,new⟩ : ∃ ds, diagnostics.Notices.new c = .ok ds := ⟨_,rfl⟩
  let d : raw.Document := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,tree,none,ds,none,none⟩
  have no : d.root = none := rfl
  have append : lower.append 0#usize t d g = .ok (Lowering.baseOf 0#usize g,g) :=
    append_empty start t g _ _ _ _ _ _
  obtain ⟨_,read,nr,missing,cancelled,cat,zero⟩ :=
    inactive init append no room blank profile policy
  obtain ⟨a,build⟩ := inactive_begin nr missing cancelled cat zero fit
  obtain ⟨_,add⟩ := report a.reports .Loading none (.AggregateRoot length limit) .Error
  dsimp only [d,t,ops] at read
  simp only [aggregate_refusal,size,start,new,lift,read,build,reports.Reports.error,add,
    bind_ok,uncurry_apply_pair]
  exact ⟨_,rfl⟩

theorem refused {t : Slice U16} {inputs : Option modules.source.Inputs}
    (over : Loading.Over t inputs) (cap : Usize) (profile : reader.Profile)
    (ops : Slice prelude.Operation) (policy : budget.Policy) :
    ∃ a, with_modules t cap profile ops policy inputs = .ok a ∧
      Loading.RootRefusal t cap inputs a := by
  obtain ⟨table,rfl,small,big⟩ := over
  have fits : Slice.len t ≤ lexer.MAX_SOURCE := by simpa [lexer.MAX_SOURCE] using small
  have excess : Slice.len t > table.limits.aggregate := by simpa using big
  obtain ⟨a,call⟩ := aggregate (Slice.len t) table.limits.aggregate cap profile policy
  have run : with_modules t cap profile ops policy (some table) = .ok a := by
    simp only [with_modules,fits,excess,↓reduceIte,call]
  exact ⟨a,run,Route.refused_root run ⟨table,rfl,small,big⟩⟩

theorem regular : Total ↔
    ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
      ∃ a, with_modules t cap profile ops policy inputs = .ok a := by
  constructor
  · exact fun all t cap profile ops policy inputs fit _ => all t cap profile ops policy inputs fit
  intro rest t cap profile ops policy inputs fit
  by_cases over : Loading.Over t inputs
  · obtain ⟨a,run,_⟩ := refused over cap profile ops policy
    exact ⟨a,run⟩
  exact rest t cap profile ops policy inputs fit over

end RustM4.Configured

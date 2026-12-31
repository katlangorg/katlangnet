import Proofs.M4.SourceJourneyEnd

/-! Recover the exact pre-recovery graph from a returned acquisition.
For a supplied table, the same loader prefix justifies graph addresses,
traversal costs and the placement of deconstruction holders. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

theorem OneDocument.recovery (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops policy inputs d l g h p v} (fit : CallerTables.Fits ops inputs)
    (legal : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (stage : Initial t d ops g h p v)
    (call : katlang_kernel.acquire t d profile ops policy inputs = .ok l) :
    l.root = d.root ∧ ∃ i b, graph.Graph.slot b .Inferred = .ok (i,l.program) ∧
      match inputs with
      | none => b = v
      | some table =>
        Reached ⟨v,Lowering.baseOf 0#usize g,d,profile,p,ops,table⟩ l.modules b := by
  simp only [katlang_kernel.acquire,stage.first,stage.appended,stage.root,stage.install,
    diagnostics.Notices.blocked,bind_ok,uncurry_apply_pair] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨n,reports,call⟩ := returned call
  obtain ⟨a,lookup,call⟩ := returned call
  obtain ⟨⟨m,b,out⟩,walk,call⟩ := returned call
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨rfl,_,_,slot,?_⟩
  cases inputs with
  | none =>
    simp only [modules.acquire.load,modules.source.Modules.new,bind_ok] at walk
    obtain ⟨⟨_,_⟩,_,walk⟩ := returned walk
    obtain ⟨_,rest⟩ := Prod.mk.inj (Result.ok_injective walk)
    obtain ⟨rfl,_⟩ := Prod.mk.inj rest
    rfl
  | some table =>
    obtain ⟨_,_,_,run,path⟩ :=
      one.terminal live fit legal read clean stage policy lookup reports
    cases Result.ok_injective (run.symm.trans walk)
    exact path

theorem OneDocument.acquire (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops table d} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (policy : budget.Policy) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l := by
  obtain ⟨_,_,_,_,stage,_⟩ := launch read clean legal allocation_rate (Imported.narrow table) fit
  apply finish stage policy
  intro a n found notices
  obtain ⟨m,b,res,run,path⟩ := one.terminal live fit legal read clean stage policy found notices
  exact ⟨m,b,res,run,path.result.1⟩

end RustM4.SourceAdmission.SourceBranches

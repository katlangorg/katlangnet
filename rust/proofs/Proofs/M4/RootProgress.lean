import Proofs.M4.RootlessSource
import Proofs.M4.StructuralSource
import Proofs.M4.RootlessProgress

/-! No caller table. A live meter, a real root and successful
preflight are now the only cases in which there can still be work
to prove. For supplied tables keep every ordinary source with a root
and all selectable arms, including the host join. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def Scheduled : Prop :=
  ∀ t cap profile ops policy, CallerTables.Fits ops none → ∀ d l i,
    parser.parse t cap profile = .ok d → d.root = some i →
    acquire t d profile ops policy none = .ok l →
    Absent.initialFailure l.program policy = none →
    preflight.source l.program l.root l.modules.enabled = .ok none →
    ∃ a, complete l = .ok a

theorem scheduled : ActiveSource ↔ Scheduled := by
  constructor
  · intro active t cap profile ops policy fit d l i read _ run clear _
    obtain ⟨later,fits⟩ := Absent.clear_limits clear
    exact active t cap profile ops policy fit later d l read run fits
  intro someRoot t cap profile ops policy fit _ d l read run _
  cases clear : Absent.initialFailure l.program policy with
  | some stop =>
    obtain ⟨_,z,_,done,_⟩ := Absent.stopped_source read fit run clear
    exact ⟨z,by simpa only [with_modules,read,run,bind_ok] using done⟩
  | none =>
    cases root : d.root with
    | none =>
      obtain ⟨z,done,_⟩ := Idle.rootless_completion read root fit run
      exact ⟨z,done⟩
    | some i =>
      obtain ⟨_,why,ready⟩ := Absent.prepare read fit run
      cases why with
      | none => exact someRoot t cap profile ops policy fit d l i read root run clear ready.measured
      | some reason =>
        obtain ⟨z,done,_⟩ := Absent.structural_source read fit run clear ready.measured
        exact ⟨z,by simpa only [with_modules,read,run,bind_ok] using done⟩

theorem without_root : WithoutRoot := by
  intro t cap profile ops policy table fit _ d l read nil run _
  obtain ⟨a,ok,_⟩ := Idle.rootless_completion read nil fit run
  exact ⟨a,ok⟩

theorem roots : Completion.SourceProgress ↔
    Supports ∧ (Scheduled ∧ WithRoot) ∧ RootArms := by
  rw [split_progress,scheduled,and_iff_right without_root]

end RustM4.Configured

import Proofs.M4.LoadedMeter
import Proofs.M4.ActiveEntry
import Proofs.M4.SelectionReceipt

/-! A completed rewrite determines both earlier verdicts directly
from the actual begin result. No graph certification, scope budget
or knowledge of the loader's response is needed for this implication. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

private theorem scheduled_test {l a old}
    (call : katlang_kernel.begin l = .ok (a,old,l.root)) :
    preflight.source l.program l.root l.modules.enabled = .ok none := by
  cases root : l.root with
  | none => rfl
  | some i =>
    have frame := Route.begin_frame call
    have clean : a.structural = none := by
      cases h : a.structural with
      | none => rfl
      | some stop =>
        have gate := frame.admitted
        simp [root,h] at gate
    rw [←clean]
    simpa only [root] using frame.tested

theorem passed_entry {t cap profile ops policy inputs d l a}
    (read : parser.parse t cap profile = .ok d)
    (within : ¬Loading.Over t inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (active : a.rewrites.complete = true) : Entered l policy := by
  obtain ⟨_,_,_,_,_,_,get,take,entry,_,_,changes,_,_,_,_,_,ready⟩ :=
    Applied.receipt call within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  obtain ⟨⟨_,_,_,trace,_⟩,rfl⟩ := ready (by rwa [←changes])
  obtain ⟨clear,quiet⟩ := entry_failure entry trace.clean
  rw [(Idle.settings run).1] at clear
  exact ⟨clear,quiet,scheduled_test entry⟩

end RustM4.Configured

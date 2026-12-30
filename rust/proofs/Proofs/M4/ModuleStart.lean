import Proofs.M4.UnloadedLinks
import Proofs.M4.LoadedMeter
import Proofs.M4.RootedLookup

/-! Initial graph obligations for a caller who supplies resources.
Only a source with a syntax root can enter the loader. On errors of
that document, the earlier no-fetch proof supplies the history.
The address proof covers all histories without an imported root,
including clause marks and failed requests. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

structure ModuleStart : Prop where
  acquire : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ d, parser.parse t cap profile = .ok d →
      d.root ≠ none → ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l
  history : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ d l, parser.parse t cap profile = .ok d →
      d.root ≠ none → d.diagnostics.errors.val = 0 →
      katlang_kernel.acquire t d profile ops policy (some table) = .ok l →
      Acquired t d profile ops (some table) l
  imported : ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ d l, parser.parse t cap profile = .ok d →
      d.root ≠ none → katlang_kernel.acquire t d profile ops policy (some table) = .ok l →
      Acquired t d profile ops (some table) l → ¬Unloaded.NoUnit l.modules → Edges l.program

theorem ModuleStart.fetched (start : ModuleStart) : Fetched :=
  fun _ _ _ _ _ _ fit within _ _ _ read root clean run _ =>
    start.history _ _ _ _ _ _ fit within _ _ read root clean run

theorem ModuleStart.addresses (start : ModuleStart) {t cap profile ops policy inputs d l}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs) (root : d.root ≠ none)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l) :
    Acquired t d profile ops inputs l ∧ Edges l.program := by
  cases inputs with
  | none =>
    exact ⟨SourceImage.no_table_image read fit run,
      Absent.Wiring.route (Absent.available read fit run)
        (Absent.Wiring.connected read fit run) (Absent.Wiring.lists read fit run)⟩
  | some table =>
    have image := from_table read fit run fun _ _ clean =>
      start.history t cap profile ops policy table fit within d l read root clean run
    refine ⟨image,?_⟩
    by_cases idle : Unloaded.NoUnit l.modules
    · exact Unloaded.no_import_edges read fit image idle
    exact start.imported t cap profile ops policy table fit within d l read root run image idle

end RustM4.Configured

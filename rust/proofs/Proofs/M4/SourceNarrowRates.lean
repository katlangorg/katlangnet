import Proofs.M4.DiscoverAcquire

/-! The sharper parser bound covers the maximum aggregate and the
full request allowance on either target width. The queue invariant
and the structural premise about the root remain independent. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Imported modules.acquire

theorem allocation_rate : Rate 380 := by
  intro t cap profile d read _
  have bound : ParserRoom.Meter.cells d.tree ≤ 380 * t.val.length + 296 := by
    have := ParserRoom.Meter.narrow_cells read
    omega
  refine ⟨(ParserRoom.Meter.covers read).trans bound,?_⟩
  unfold ParserRoom.Meter.cells ParserRoom.TablesUsed at bound
  omega

theorem region_rate : ScanRate 380 := by
  intro t cap profile d read _
  apply (Configured.Absent.charge read).trans
  have := ParserRoom.Meter.narrow_cells read
  omega

variable {inputs : modules.source.Inputs}

theorem clean_acquisition {d : raw.Document} {t : Slice U16} {ops : Slice prelude.Operation}
    {cap : Usize} {profile : reader.Profile} (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) (legal : ¬Loading.Over t (some inputs))
    (data : CallerTables.Fits ops (some inputs)) (policy : budget.Policy) (separate : Separated t d)
    (enter : ∀ g h p v, Initial t d ops g h p v →
      ∀ root a n, d.root = some root → graph.Graph.property v p.directive = .ok a →
        reports.Reports.new d.diagnostics = .ok n →
        let cfg := settings t d profile a.name
        ∀ l names, Loader.new v cfg inputs = .ok (l,{v with names}) →
          Resources.Built v cfg inputs l names →
          Files inputs.resources.val l.capacity l.profile v l.state {v with names} [] →
          ∀ xs : Sites, modules.discover.sites {v with names} l.directive (start root) = .ok xs →
            let tasks := Loading.visits top xs.val
            Reserve 380 l {v with names} tasks →
            ∃ P, Plan inputs (Done v (Lowering.baseOf 0#usize g) d profile p ops inputs)
              l {v with names} n tasks P) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some inputs) = .ok l ∧
      Acquired t d profile ops (some inputs) l := by
  exact clean_entry read clean legal allocation_rate region_rate (Imported.narrow inputs)
    data policy separate enter

end RustM4.SourceImage.Discovery

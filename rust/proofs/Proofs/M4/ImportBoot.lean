import Proofs.M4.ImportWalk
import Proofs.M4.FlagLoad
import Proofs.M4.ImportScanSpace

/-! Enter the production acquisition from a parse. The outstanding
walk obligations refer to the real registered graph. Neither a return
from acquire nor an acquired history is a premise. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {g h v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Slice U16} {ops : Slice prelude.Operation} {table : modules.source.Inputs}
  {cap : Usize} {profile : reader.Profile} {price : Nat}

theorem clean_start (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0)
    (legal : ¬Loading.Over t (some table)) (rate : Rate price) (fit : Fits price table)
    (data : CallerTables.Fits ops (some table)) (policy : budget.Policy)
    (enter : ∀ g h p v, Initial t d ops g h p v →
      ∀ root a n, d.root = some root → graph.Graph.property v p.directive = .ok a →
        reports.Reports.new d.diagnostics = .ok n →
        let cfg := settings t d profile a.name
        ∀ l names, Loader.new v cfg table = .ok (l,{v with names}) →
          Resources.Built v cfg table l names → Capacity {v with names} (spare price l) →
          Files table.resources.val l.capacity l.profile v l.state {v with names} [] →
          Ready table (Done v (Lowering.baseOf 0#usize g) d profile p ops table)
            l {v with names} root n) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l := by
  obtain ⟨g,h,p,v,stage,registered⟩ := launch read clean legal rate fit data
  obtain ⟨root,hit⟩ := Option.isSome_iff_exists.mp (ParserRoom.clean_root read clean)
  apply finish stage policy
  intro a n found created
  obtain ⟨l,names,init,built,space,files,stack⟩ := registered (settings t d profile a.name) rfl
  rw [hit]
  exact walk init stack (enter g h p v stage root a n hit found created l names init built space files)

theorem blank {l names cfg} (stage : Initial t d ops g h p v)
    (built : Resources.Built v cfg table l names)
    (space : Lowering.Prepared {v with names} 1) :
    Done v (Lowering.baseOf 0#usize g) d profile p ops table l.state {v with names} := by
  have keep : Preserved v {v with names} :=
    ⟨Lowering.Keeps.refl _,Lowering.Keeps.refl _,Lowering.Keeps.refl _,Lowering.Keeps.refl _,
      Lowering.Keeps.refl _,Lowering.Keeps.refl _,built.names,rfl⟩
  refine ⟨⟨[],(Files.empty built.sources built.splices).renamed built.names⟩,?_,
    stage.catalogue.later keep,space⟩
  exact ⟨fun _ => 0,by simp [built.splices],by simp [Recorded,built.sources]⟩

end RustM4.SourceImage.Imported

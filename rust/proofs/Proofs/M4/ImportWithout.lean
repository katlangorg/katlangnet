import Proofs.M4.ImportBoot
import Proofs.M4.MeterSource

/-! No directive sites in a rooted document. The resource table
still gets built. No reserve for an imported document is necessary
and recovery may have produced syntax diagnostics. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {ops : Slice prelude.Operation} {table : modules.source.Inputs} {root : graph.Instance}

theorem without_sites (read : parser.parse t cap profile = .ok d) (hit : d.root = some root)
    (data : CallerTables.Fits ops (some table)) (policy : budget.Policy)
    (absent : ∀ g h p v, Initial t d ops g h p v →
      ∀ a, graph.Graph.property v p.directive = .ok a →
        ∀ names, Words.Embeds v.names names → Words.Indexed names →
          ∃ xs : Sites, modules.discover.sites {v with names} a.name (start root) = .ok xs ∧
            xs.val = []) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,p,v,stage,extra⟩ :=
    initial_more (left := Resources.count table.resources.val)
      (ops := ops) first budget (Resources.sufficient (allocation_room read) data)
  apply finish stage policy
  intro a n found _
  let cfg := settings t d profile a.name
  have room := extra.room.space.words
  obtain ⟨l,names,init,built⟩ := Resources.start (g := v) cfg table extra.room.indexed (by omega)
  have size := built.words
  have prep : Lowering.Prepared {v with names} 1 :=
    (extra.room.table built.targets.names built.names (by omega) (by omega) 0#usize).after
  have scan := absent _ _ _ _ stage a found names built.names built.targets.names
  have key : l.directive = a.name := (loader_fields init).1
  rw [hit]
  apply walk init (Loading.initial init).2.1
  apply no_tasks
  · rw [key]
    exact scan
  exact blank stage built prep

end RustM4.SourceImage.Imported

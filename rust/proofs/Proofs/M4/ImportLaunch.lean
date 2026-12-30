import Proofs.M4.ImportCeiling
import Proofs.M4.AbsentData

/-! Lower the submitted document, install both native namespaces
and build the resource index. All subsequent requests may spend
the unconsumed aggregate and their own constant allowance. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {table : modules.source.Inputs} {price : Nat} {t : Slice U16} {cap : Usize}
  {profile : reader.Profile} {d : raw.Document} {ops : Slice prelude.Operation}
  {g h v : graph.Graph} {p : prelude.Prelude} {settings : Settings}
  {l : Loader} {names : graph.Names}

theorem root_links (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) :
    v.links.val.length = d.tree.links.val.length := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (first.symm.trans stage.first)
  obtain ⟨_,start,index,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans stage.first)
  obtain ⟨_,exactly,pairs⟩ :=
    Configured.Absent.appended_links index budget.tables stage.appended
  rw [(Configured.Absent.Growth.install stage.install).links,exactly,
    List.length_eq_zero_iff.mp (ParserRoom.offsets stage.first).links,
    List.nil_append,pairs.length_eq]

theorem balance (built : Resources.Built v settings table l names)
    (length : settings.length = Slice.len t) (price : Nat) :
    spare price l = allowance price table t + 1 := by
  simp [spare,remaining,allowance,ceiling,requests,built.aggregate,built.requests,
    built.amount,built.size,length]

theorem launch (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (legal : ¬Loading.Over t (some table)) (rate : Rate price) (fit : Fits price table)
    (data : CallerTables.Fits ops (some table)) :
    ∃ g h p v, Initial t d ops g h p v ∧
      ∀ cfg : Settings, cfg.length = Slice.len t →
        ∃ l names, Loader.new v cfg table = .ok (l,{v with names}) ∧
          Resources.Built v cfg table l names ∧ Capacity {v with names} (spare price l) ∧
          Files table.resources.val l.capacity l.profile v l.state {v with names} [] ∧
          Stack l.work [] := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  let extra : Nat := Resources.count table.resources.val + allowance price table t
  obtain ⟨_,p,v,stage,ready⟩ :=
    initial_more (left := extra) first budget (opening read clean legal rate fit data)
  refine ⟨_,_,p,v,stage,?_⟩
  intro cfg len
  have room := ready.room.space.words
  unfold extra at room
  obtain ⟨l,names,start,built⟩ := Resources.start (g := v) cfg table ready.room.indexed (by omega)
  refine ⟨l,names,start,built,?_,?_,(Loading.initial start).2.1⟩
  · rw [balance built len]
    have words := built.words
    refine ⟨(ready.room.table built.targets.names built.names (by omega)
      (by unfold extra;omega) 0#usize).after,?_⟩
    change v.links.val.length + (allowance price table t + 1) ≤ Usize.max
    rw [root_links stage read]
    simpa only [Nat.add_assoc] using (credit read clean legal rate fit).2
  exact (Files.empty built.sources built.splices).renamed built.names

end RustM4.SourceImage.Imported

import Proofs.M4.EnabledQueue
import Proofs.M4.SourceCount
import Proofs.M4.Acquired

namespace RustM4.Loading

open Aeneas.Std katlang_kernel Lowering

/-- Identify the actual scan, including the graph and directive that it
used. The stored document determines the initial root position. -/
theorem acquired_queue {t d profile ops policy table l}
    (run : acquire t d profile ops policy (some table) = .ok l) :
    l.root = d.root ∧
    ∃ init g p v prop flag n m g' n' loader arena,
      graph.Graph.empty = .ok init ∧
      lower.append 0#usize t d init = .ok (baseOf 0#usize init,g) ∧
      prelude.install g ops = .ok (p,v) ∧
      graph.Graph.property v p.directive = .ok prop ∧
      diagnostics.Notices.blocked d.diagnostics = .ok flag ∧
      reports.Reports.new d.diagnostics = .ok n ∧
      modules.acquire.load v d.root p
        ⟨Slice.len t,prop.name,flag,d.diagnostics.capacity,profile⟩ (some table) n =
          .ok (m,g',n') ∧
      m = l.modules ∧ n' = l.initial ∧
      modules.acquire.Loader.new v
        ⟨Slice.len t,prop.name,flag,d.diagnostics.capacity,profile⟩ table =
          .ok (loader,arena) ∧
      (d.root = none ∧
          NoImports l.modules flag ∨
        ∃ id xs, d.root = some id ∧
          modules.discover.sites arena loader.directive ⟨id,false,1#usize⟩ = .ok xs ∧
          (Deferred xs.val = true → NoImports l.modules flag)) := by
  obtain ⟨init,new,_,_,empty,_⟩ := Lowering.start
  rw [acquire,new,bind_ok] at run
  obtain ⟨⟨r,g⟩,append,run⟩ := returned run
  obtain ⟨rfl,_⟩ := SlotCount.appended append
  obtain ⟨_,output,run⟩ := returned run
  cases Result.ok_injective (output.symm.trans (root_address empty d))
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨p,v⟩,install,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨n,reports,run⟩ := returned run
  obtain ⟨prop,get,run⟩ := returned run
  obtain ⟨flag,blocked,run⟩ := returned run
  obtain ⟨⟨m,g',n'⟩,load,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨loader,arena,first,visits⟩ := enabled_queue load
  exact ⟨rfl,init,g,p,v,prop,flag,n,m,g',n',loader,arena,new,append,install,get,
    blocked,reports,load,rfl,rfl,first,visits⟩

end RustM4.Loading

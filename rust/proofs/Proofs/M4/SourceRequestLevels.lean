import Proofs.M4.SourceBuilderSize
import Proofs.M4.SourceRequestSpan
import Proofs.M4.SourceFreshRequest

/-! A successful source build fills exactly the old body range.
Once a pending clause is copied, opening its new root cannot enter
an existing scope. Only the resumed loader and compilation of clean
returns remain after an initial copy. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source materialization.copy SourceAdmission.SourceBranches
open Structural

variable {a b d : Analysis} {i : graph.Instance} {r : materialization.Request}
  {table : Inputs} {item : PendingBody}

theorem request_levels {t cap profile ops policy inputs v}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) :
    a.scopes.levels.val.length = a.program.bodies.val.length := by
  obtain ⟨_,_,_,start,size,levels⟩ := request_span call verdict
  rw [levels,source_builder_size start,Nat.max_self,size]

/-- The selected loader edits the fresh body only. A refusal after
acquisition no longer requires a renewal argument from the caller. -/
theorem after_fresh {t cap profile ops policy v}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some v)
    (beginCall : materialization.begin a r = .ok b) (same : b.program = a.program)
    (visit : ∀ c h, Copies.of b.program (alloc.vec.Vec.deref b.deferred.text)
        (one_root r.item.body) = .ok (c,h) →
      ∀ item d, materialization.copied b r.item = .ok (item,d) → d.program = h →
        Copies.body c r.item.body = .ok item.body →
        Copies.node c r.item.directive = .ok item.directive → Priced d →
        item.body.val = a.program.bodies.val.length →
        ∀ s, d.program.bodies.val[item.body.val]? = some s →
          (∀ names,
            let g := {d.program with names}
            (opened g item s).bodies.val[item.body.val]? = some {s with pending := false} ∧
            ∀ j : graph.Instance, j.val < a.program.bodies.val.length →
              (opened g item s).bodies.val[j.val]? = d.program.bodies.val[j.val]?) →
          ∃ m g notes, modules.acquire.require d.program d.deferred.settings table
              d.modules item d.reports = .ok (m,g,notes) ∧
            (m.cancelled = false → ∃ diagram, Layout g .Loaded diagram ∧
              .Body item.body ∈ diagram.nodes) ∧
            d.program.nodes.val.length ≤ g.nodes.val.length ∧
            ∀ z, materialization.load d r item table = .ok z → z.program = g →
              z.modules = m → z.deferred = d.deferred → z.scopes = d.scopes → Priced z →
              z.reports.errors = 0#usize → m.missing = false → m.cancelled = false →
              z.meter.failure = none → z.meter = d.meter →
                ∃ u, materialization.compile z item r.place = .ok u ∧
                  Prepared u a i (checkpoint b.modules r.item.owner) b.facts.spreads r item.body) :
    AfterCopy a b i r table := by
  intro c h copy item d made program body node _ _ price
  obtain ⟨unused,index,s,read,edit⟩ :=
    fresh_request beginCall same (request_levels call verdict).le copy made program body
  obtain ⟨_,_,_,run,safe,size,later⟩ :=
    visit c h copy item d made program body node price index s read edit
  exact acquired_copy price unused run safe size later

end RustM4.Clauses

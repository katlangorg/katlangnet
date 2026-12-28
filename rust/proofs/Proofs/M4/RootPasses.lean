import Proofs.M4.RootRows
import Proofs.M4.IngressBuild
import Proofs.M4.RootSettle
import Proofs.M4.Coherent

/-! Follow the original root into the final row gate. The loaded graph
and the post-rewrite graph are distinct. Neither the scope order nor
the correspondence between output occurrences and slots is an input. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM3.Projection Ownership

variable {l : Loaded} {a : Analysis} {id : graph.Instance}

/-- Scope formation occurs before resolution. During resolution and
after identification the same root stays first, even if the scope
vectors have to grow. The returned meter is the one used by derive. -/
theorem root_entry (run : passes l = .ok a) (ok : Eligible a) (root : l.root = some id)
    (user : id ≠ l.prelude.owner) (fresh : id ≠ l.prelude.math) :
    a.root = some id ∧ RootIndex a.scopes id ∧ ∃ m exit,
      exposure.derive a.program a.scopes a.facts a.map (some id) true m =
        .ok (a.exposure,exit) := by
  have join := Applied.join run ok
  obtain ⟨_,s,_,_,_,before,result,_,_,_,exit,_,build,_,_,_,_,_,_,_,_,scopes,
    _,_,_,_,resolution,_,_,_,_,_,_,_,index,_,derived,_⟩ := join.route
  rw [root] at build derived
  have start : RootIndex before.scopes id := by
    rw [scopes]
    exact root_build user fresh build
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := resolution.stages
  exact ⟨join.root.trans root,(start.settled settle).completed index,result.meter,exit,derived⟩

/-- On the early-input path, decode the same output positions at which
the production call inspects the needs. The ancestor paths come from valid, acyclic
physical parent links. The builder establishes the table and reader bounds. -/
theorem gate_from_passes (run : passes l = .ok a) (ok : Eligible a) (root : l.root = some id)
    (user : id ≠ l.prelude.owner) (fresh : id ≠ l.prelude.math)
    {r : exposure.rows.RowInputs} (saved : a.exposure.rows = some r)
    {spell : graph.Name → KatLang.Ident} {wired : KatLang.Algorithm}
    (source : Rows.Decodes a.exposure a.program id spell wired)
    (order : Forest (physical a.program a.scopes)) :
    a.root = some id ∧ exposure.rows.Exposure.gate a.exposure a.program id = .ok (.Before r.first) ∧
    RowEvidence a.program a.scopes a.facts a.map id a.exposure r spell wired := by
  obtain ⟨same,entry,m,_,derive⟩ := root_entry run ok root user fresh
  exact ⟨same,published_gate derive ok.2.2.2.2.2.2 saved source entry.toStarts order⟩

end RustM4.Access

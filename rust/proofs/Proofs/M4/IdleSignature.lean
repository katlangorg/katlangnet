import Proofs.M4.IdleQueries
import Proofs.M4.SelectionReceipt
import Proofs.M4.RootlessResolve

/-! Inspect the result of the same call to settlement which fed
selection. The solver's original arrays cover every expression
slot even if the source ended with a diagnostic. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def SignatureAt (b : Analysis) : Prop :=
  Lifting.Ready b.selection b.program b.scopes ∧
  Lifting.Plans b.selection b.program b.scopes b.selection.system.equations.val
    b.selection.answers.val b.selection.plans.val ∧
  ∀ spell : Ownership.Spell, Function.Injective spell → ∃ m,
    Roles.Queries b.selection b.program ⟨b.scopes,b.facts,b.map⟩ spell m ∧
    Completion.Survey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m ∧
    Completion.WrittenSurvey b.selection b.program ⟨b.scopes,b.facts,b.map⟩ m

namespace Idle

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs} {a b : Analysis} {m : budget.Meter}

theorem Resolved.written (trace : Resolved a b) (empty : overlay.Map.empty = .ok a.map)
    (i : graph.Node) (low : i.val < b.program.nodes.val.length) :
    Roles.written b.map i = some i := by
  have nil : a.map.places.val = [] := by
    generalize a.map = map at empty ⊢
    simp only [overlay.Map.empty,scope.Index.new,catalog.Catalog.new,bind_ok] at empty
    cases Result.ok_injective empty
    rfl
  have hit := trace.positions.fresh i (by simp [nil]) (by rwa [←trace.graph])
  simp [Roles.written,hit,Lifting.writtenPlace]

theorem signature_at (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (run : acquire t d profile ops policy inputs = .ok l)
    (idle : Rootless t d profile ops inputs l)
    (active : Absent.initialFailure l.program policy = none)
    (init : Absent.Opened l m none a none) (first : katlang_kernel.begin l = .ok (a,none,none))
    (next : resolve a none = .ok b) (trace : Resolved a b)
    (scopes : scope.build l.program l.prelude none = .ok b.scopes) : SignatureAt b := by
  obtain ⟨clock,ready,held⟩ := prepared read fit run idle
  have clearAt := (source_initial_stop ready.start).trans active
  have safe := readable read fit run idle.image idle.requests idle.pending
  have cat := acquired_catalogue idle.image
  obtain ⟨_,_,outer⟩ := ready.outer
  obtain ⟨_,built,ambient,_⟩ := Ownership.no_input outer
  cases Result.ok_injective (built.symm.trans scopes)
  obtain ⟨x,orig,v,_,entry,_,_,fresh,step⟩ :=
    ready_to_resolve run cat safe ready held clearAt
  have same := (Prod.mk.inj (Result.ok_injective (entry.symm.trans first))).1
  subst x
  obtain ⟨_,_,_,full,_⟩ := Applied.reported next (Applied.initial_selection init.choices)
    trace.rewrites.done
  obtain ⟨_,_,_,_,_,_,_,_,_,actual,_⟩ := full.stages
  have facts := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective (actual.symm.trans step))).2).1
  dsimp only at facts
  have entries : Vacant b.program ⟨b.scopes,b.facts,b.map⟩ :=
    ⟨by rw [trace.graph,init.table];exact grace_order read fit idle,
     by rw [trace.graph,init.table];exact safe,trace.written init.map,
     by rw [trace.graph,init.table];exact ambient.sites,
     by simp only [facts,trace.graph,fresh.references]⟩
  obtain ⟨ok,plans,uses,closed⟩ := trace.survey ambient.order noRoles
  exact ⟨ok,plans,fun spell _ => ⟨noRoles,entries.queries b.selection spell,uses,closed⟩⟩

end Idle
end RustM4.Configured

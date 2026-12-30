import Proofs.M4.SourceLoadCache
import Proofs.M4.SourceBranchLoad

/-! Initialise the common part of the production loop invariant.
At this boundary the root document is clean, the graph already has
the prelude and resource names, and the discovered sites are in the
order in which the pending stack will return them. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

theorem Linked.start {price root} {inputs : modules.source.Inputs} {v : graph.Graph}
    {l : Loader} {names : graph.Names} {cfg : Settings} {xs : Sites}
    (ok : Guarded v) (built : Resources.Built v cfg inputs l names)
    (files : Files inputs.resources.val l.capacity l.profile v l.state {v with names} [])
    (scan : modules.discover.sites {v with names} l.directive (Imported.start root) = .ok xs)
    (credit : Reserve price l {v with names} (Loading.visits top xs.val)) :
    Linked price inputs v l {v with names} [] (Loading.visits top xs.val) := by
  have carried : Guarded {v with names} := (ok.same (h := {v with names}) rfl).1
  have queued := Queued.discover (xs := []) (c := top) carried scan
    (by intro c x mem; cases mem)
  rw [List.append_nil] at queued
  exact ⟨files,Closures.empty built.sources,credit,carried,queued,
    source_initial_slots built top xs.val⟩

def WalkPlan (price : Nat) : Prop :=
  ∀ t cap profile ops table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) →
    ∀ d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ g h p v, Initial t d ops g h p v → ∀ root a n,
      d.root = some root → graph.Graph.property v p.directive = .ok a →
      reports.Reports.new d.diagnostics = .ok n →
      let cfg := settings t d profile a.name
      ∀ l names, Loader.new v cfg table = .ok (l,{v with names}) →
        Resources.Built v cfg table l names →
        ∀ xs : Sites, modules.discover.sites {v with names} l.directive (Imported.start root) = .ok xs →
          let tasks := Loading.visits top xs.val
          Linked price table v l {v with names} [] tasks →
          ∃ P, Plan table
            (fun m b => Done v (Lowering.baseOf 0#usize g) d profile p ops table m b ∧ Guarded b)
            l {v with names} n tasks P

def SeparatedRoot : Prop :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d →
    d.diagnostics.errors.val = 0 → Separated t d

theorem execute_from_root {price} (allocation : Rate price) (cost : ScanRate price)
    (limit : ∀ table, Imported.Fits price table) (origin : SeparatedRoot)
    (progress : WalkPlan price)
    {t cap profile ops table d g h p v} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (stage : Initial t d ops g h p v) (ok : Guarded v) (policy : budget.Policy)
    {a n} (found : graph.Graph.property v p.directive = .ok a)
    (reports : reports.Reports.new d.diagnostics = .ok n) :
    ∃ m b out, modules.acquire.load v d.root p (settings t d profile a.name) (some table) n =
      .ok (m,b,out) ∧ Done v (Lowering.baseOf 0#usize g) d profile p ops table m b ∧ Guarded b := by
  obtain ⟨_,_,_,_,again,registered⟩ := launch read clean legal allocation (limit table) fit
  cases Result.ok_injective (again.first.symm.trans stage.first)
  cases (Prod.mk.inj (Result.ok_injective (again.appended.symm.trans stage.appended))).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (again.install.symm.trans stage.install))
  obtain ⟨root,hit⟩ := Option.isSome_iff_exists.mp (ParserRoom.clean_root read clean)
  obtain ⟨l,names,init,built,space,files,stack⟩ := registered (settings t d profile a.name) rfl
  obtain ⟨xs,scan,credit⟩ := initial_reserve read clean legal cost (limit table) fit policy
    (origin t cap profile d read clean) stage hit built rfl space
  obtain ⟨P,plan⟩ := progress t cap profile ops table fit legal d read clean _ _ _ _ stage
    root a n hit found reports l names init built xs scan (Linked.start ok built files scan credit)
  rw [hit]
  exact Imported.walk init stack ⟨xs,scan,P,plan⟩

end RustM4.SourceAdmission.SourceBranches

import Proofs.M4.DiscoverReserve

/-! Enter the supplied-input walk with the actual scheduled visits.
A fresh response leaves enough space to continue and decreases
the loader's rank. The state invariant for the rest of the walk
must also account for reuse, splicing and completion. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Imported modules.acquire

variable {inputs : modules.source.Inputs} {price : Nat}

theorem fresh_request {l : Loader} {g base : graph.Graph} {r : Request} {item : Resource}
    {units : List graph.Unit} {x : Step} {todo : List Step} {w : List U16}
    (files : Files inputs.resources.val l.capacity l.profile base l.state g units)
    (stack : Stack l.work todo) (active : l.active.val[r.target.index.val]? = some false)
    (which : Resources.Match g.names inputs.resources.val w r.target)
    (atIndex : inputs.resources.val[r.target.index.val]? = some item)
    (holder : heldAt g r) (limit : l.limits.aggregate.val < Usize.max)
    (before : Reserve price l g (x :: todo)) (rate : Rate price) (cost : ScanRate price)
    (ranges : ChildrenOf l g r item) (n : reports.Reports) :
    ∃ k h out ids tasks, Loader.fetch l g n inputs r = .ok (k,h,out) ∧
      Fetch l g n r item units todo k h out ids tasks ∧
      Files inputs.resources.val l.capacity l.profile base k.state h ids ∧
      Stack k.work tasks ∧ Reserve price k h tasks ∧ rank k tasks < rank l (x :: todo) := by
  obtain ⟨k,h,out,ids,tasks,run,step,after,work⟩ :=
    Imported.fetch (inputs := inputs) files stack active which atIndex holder
      before.graph.graph.indexed limit
      (before.fetch_room rate cost ranges) n
  exact ⟨k,h,out,ids,tasks,run,step,after,work,before.after_fetch rate cost ranges step,
    step.falls work x⟩

theorem clean_entry {d : raw.Document} {t : Slice U16} {ops : Slice prelude.Operation}
    {cap : Usize} {profile : reader.Profile} (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) (legal : ¬Loading.Over t (some inputs))
    (rate : Rate price) (cost : ScanRate price) (fit : Imported.Fits price inputs)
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
            Reserve price l {v with names} tasks →
            ∃ P, Plan inputs (Done v (Lowering.baseOf 0#usize g) d profile p ops inputs)
              l {v with names} n tasks P) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some inputs) = .ok l ∧
      Acquired t d profile ops (some inputs) l := by
  apply clean_start read clean legal rate fit data policy
  intro g h p v stage root a n atRoot found created cfg l names init built space files
  obtain ⟨xs,scan,credit⟩ := initial_reserve read clean legal cost fit data policy separate
    stage atRoot built rfl space
  exact ⟨xs,scan,enter _ _ _ _ stage root a n atRoot found created
    l names init built files xs scan credit⟩

end RustM4.SourceImage.Discovery

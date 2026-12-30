import Proofs.M4.SourceScanChild

/-! Loader data maintained across visits. The actual work stack is
popped before the visit and supplied separately to the next step.
A refusal sets the missing bit without consuming a request slot. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

structure Walking (price : Nat) (o : Origin) (l : Loader) (g : graph.Graph)
    (units : List graph.Unit) (todo : List Step) : Prop where
  loaded : LoadedSoFar price o l g units todo
  registry : Registry o.table l
  nodes : PendingNodes g todo
  spelling : Words.Spells g.names l.directive (.text (RustM2.Encoding.units "load"))

variable {price : Nat} {o : Origin} {l k : Loader} {g h : graph.Graph}
  {units ids : List graph.Unit} {todo tasks : List Step}
  {c : Context} {x : modules.discover.Load} {w : modules.discover.Waiting}

theorem Walking.work (p : Walking price o l g units todo) (q : walk.Pending Step) :
    Walking price o {l with work := q} g units todo :=
  ⟨p.loaded.work q,p.registry.move rfl rfl rfl rfl,p.nodes,p.spelling⟩

theorem Walking.refused (p : Walking price o l g units (.Visit c x :: todo)) :
    Walking price o (missing l) g units todo ∧ rank (missing l) todo < rank l (.Visit c x :: todo) := by
  have seen := p.loaded
  have prior := seen.state
  have stack := prior.reserve.stack
  rw [List.length_cons] at stack
  have space : todo.length + spare price l ≤ Usize.max := by omega
  have step : Linked price o.table o.graph (missing l) g units todo :=
    ⟨prior.files.missing,prior.saved.move rfl,⟨prior.reserve.graph,space⟩,prior.branches,
      fun ctx y mem => prior.queued ctx y (List.mem_cons_of_mem _ mem),prior.aligned⟩
  have after : LoadedSoFar price o (missing l) g units todo :=
    ⟨step,seen.booked.spend rfl rfl le_rfl (Nat.le_succ _),seen.journal.move rfl rfl,
      seen.native,seen.fixed,seen.targets,seen.joining⟩
  refine ⟨⟨after,p.registry.move rfl rfl rfl rfl,p.nodes.pop.1,p.spelling⟩,?_⟩
  simp [rank,remaining,missing]

private theorem flag_nodes {ps} (steps : Flags g ps h) : h.nodes = g.nodes := by
  induction steps with
  | none => rfl
  | next edit _ ih =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact ih

theorem Walking.deferred (p : Walking price o l g units (.Visit c x :: todo))
    (tag : x.branch = some w) (stack : Stack l.work todo) (n : reports.Reports) :
    ∃ k h out, Loader.visit l g n o.table c x = .ok (k,h,out) ∧
      Walking price o k h units todo ∧ Stack k.work todo ∧
      rank k todo < rank l (.Visit c x :: todo) := by
  obtain ⟨k,h,out,run,after,work,less⟩ := p.loaded.postponed tag stack n
  obtain ⟨_,_,steps,_⟩ := flag_write (Loading.postponed tag run)
  obtain ⟨_,rfl⟩ := Loading.pending tag run
  refine ⟨_,_,_,run,⟨after,p.registry.move rfl rfl rfl rfl,?_,?_⟩,work,less⟩
  · apply p.nodes.pop.1.move
    rw [flag_nodes steps]
  rw [steps.fields.1]
  exact p.spelling

theorem Walking.fetch {r : Request} {item : SourceImage.Resource} {n out}
    (p : Walking price o l g units (.Visit r.context r.literal :: todo))
    (rate : Rate price) (cost : ScanRate price) (ranges : ChildrenOf l g r item)
    (step : Fetch l g n r item units todo k h out ids tasks)
    (next : Linked price o.table o.graph k h ids tasks)
    (append : ∃ extra, k.state.sources.val = l.state.sources.val ++ extra ∧
      extra.length ≤ 1 ∧ ∀ s ∈ extra, s.completed = false ∧ s.imports.val = []) :
    Walking price o k h ids tasks := by
  refine ⟨p.loaded.fetched rate cost ranges step next append,p.registry.fetch step append,
    p.nodes.fetch p.spelling ranges step,?_⟩
  rw [(fetch_fields step).2.2.2.1]
  exact fetch_words step _ _ p.spelling

end RustM4.SourceAdmission.SourceBranches

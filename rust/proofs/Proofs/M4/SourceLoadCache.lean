import Proofs.M4.SourceLoadFresh
import Proofs.M4.ImportCompletion

/-! A completion uses the slot of the frame being popped. Publication
is conditional on the diagnostic count. The splice and removal of the
frame are required even when a diagnostic prevents publication. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

variable {inputs : modules.source.Inputs} {price : Nat} {l : Loader} {g base : graph.Graph}
  {units : List graph.Unit} {todo : List Step} {r : Request} {u : graph.Unit}
  {s : modules.source.Source} {id : graph.Instance}

private theorem Linked.splice {x} {k : Loader} {h : graph.Graph}
    (p : Linked price inputs base l g units (x :: todo))
    (change : Replacement g h r.literal.node r.literal.holder id)
    (files : Files inputs.resources.val l.capacity l.profile base k.state h units)
    (saved : Closures k.state) (room : Reserve price k h todo)
    (slots : SourceLoadSlots.Aligned inputs.resources.val.length k todo)
    (fields : k.capacity = l.capacity ∧ k.profile = l.profile) :
    Linked price inputs base k h units todo := by
  obtain ⟨after,move⟩ := p.branches.splice change
  have rest : Queued g todo := fun c y mem => p.queued c y (List.mem_cons_of_mem _ mem)
  exact ⟨by rwa [fields.1,fields.2],saved,room,after,rest.later move,slots⟩

theorem Linked.finish {ops : Slice prelude.Operation} {prior : Usize}
    (p : Linked price inputs base l g units (.Complete r u prior :: todo))
    (fit : CallerTables.Fits ops (some inputs)) (stack : Stack l.work todo)
    (atUnit : Recorded l.state u s) (openUnit : s.completed = false) (root : s.root = some id)
    (literal : FromLiteral inputs.resources.val g r.literal.node s)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (first : ¬∃ e ∈ l.state.splices.val, e.unit = u)
    (room : l.state.splices.val.length < Usize.max)
    (n : reports.Reports) (clean : n.errors = prior →
      Unclaimed l.state u s ∧ l.state.sources.val.length < Usize.max ∧
      ParentRoom l.state r.context.owner ∧ r.context.owner ≠ u ∧
      ¬ Finished l.state r.context.owner) :
    ∃ k h b, cache.Loader.finish l g n r u prior = .ok (k,h) ∧
      Receipt (cleared l r) b r u false ∧ Replacement g h r.literal.node r.literal.holder id ∧
      Publication b r u s n.errors prior k ∧ Linked price inputs base k h units todo ∧
      Stack k.work todo ∧ rank k todo < rank l (.Complete r u prior :: todo) := by
  have mem : r.target.index ∈ SourceLoadSlots.slots (.Complete r u prior :: todo) :=
    List.mem_cons_self ..
  have active := (p.aligned.2.2.2.1 _).mp mem
  have free := p.aligned.2.2.2.2 _ mem
  obtain ⟨k,h,b,run,charge,change,save,saved,files,work,space,less⟩ :=
    close_unit (inputs := some inputs) p.files p.saved fit p.reserve.graph.graph.indexed.identifies
      stack p.reserve atUnit openUnit root literal which first room active n
      (fun eq => ⟨free,clean eq⟩)
  have slots := source_close_slots p.aligned charge save
  refine ⟨k,h,b,run,charge,change,save,p.splice (r := r) change files saved space slots ?_,work,less⟩
  obtain ⟨_,rfl,_⟩ := charge
  cases save with
  | failed => exact ⟨rfl,rfl⟩
  | saved _ _ edge =>
    generalize r.context.owner = owner at edge
    cases edge <;> exact ⟨rfl,rfl⟩

theorem Linked.reuse {ctx x}
    (p : Linked price inputs base l g units (.Visit ctx x :: todo))
    (owner : ¬ Finished l.state r.context.owner) (stack : Stack l.work todo)
    (atUnit : Recorded l.state u s) (root : s.root = some id) (complete : s.completed = true)
    (literal : FromLiteral inputs.resources.val g r.literal.node s)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (earlier : ∃ e ∈ l.state.splices.val, e.unit = u)
    (room : l.state.splices.val.length < Usize.max) (parent : ParentRoom l.state r.context.owner)
    (limit : l.limits.aggregate.val < Usize.max) (n : reports.Reports) :
    ChargeList l.state u s ∧
    ∃ k h out, cache.Loader.hit l g n r u = .ok (k,h,out) ∧ Reuse l g n r u s id k h out ∧
      Linked price inputs base k h units todo ∧ Stack k.work todo ∧
      rank k todo < rank l (.Visit ctx x :: todo) := by
  obtain ⟨amount,k,h,out,run,step,saved,files,work,space,less⟩ :=
    reuse_unit p.files p.saved owner stack p.reserve atUnit root complete literal which
      earlier room parent limit n
  have tail : SourceLoadSlots.Aligned inputs.resources.val.length l todo := p.aligned
  have slots := source_reuse_slots tail step
  refine ⟨amount,k,h,out,run,step,?_,work,less⟩
  cases step with
  | over =>
    exact ⟨files,saved,space,p.branches,
      fun c y mem => p.queued c y (List.mem_cons_of_mem _ mem),slots⟩
  | paid _ _ charge change edge =>
    apply p.splice (r := r) change files saved space slots
    obtain ⟨_,rfl,_⟩ := charge
    generalize r.context.owner = owner at edge
    cases edge <;> exact ⟨rfl,rfl⟩

end RustM4.SourceAdmission.SourceBranches

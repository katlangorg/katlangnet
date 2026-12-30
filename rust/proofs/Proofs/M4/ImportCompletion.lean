import Proofs.M4.ImportPublication

/-! Connect the closure invariant to the actual completion and reuse
operations. A splice changes its destination in the graph and its
receipt in the module log, but it does not change the stored sources. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {l : Loader} {g base : graph.Graph} {r : Request} {u : graph.Unit}
    {s : modules.source.Source} {id : graph.Instance} {price : Nat}
    {units : List graph.Unit} {todo : List Step} {prior : Usize} {x : Step}
    {ops : Slice prelude.Operation} {inputs : Option modules.source.Inputs}

theorem close_unit
    (files : Files (CallerTables.resources inputs) l.capacity l.profile base l.state g units)
    (saved : Closures l.state) (fit : CallerTables.Fits ops inputs)
    (words : Words.Identifies g.names)
    (stack : Stack l.work todo) (before : Discovery.Reserve price l g (.Complete r u prior :: todo))
    (atUnit : Recorded l.state u s) (openUnit : s.completed = false) (root : s.root = some id)
    (literal : FromLiteral (CallerTables.resources inputs) g r.literal.node s)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (first : ¬∃ e ∈ l.state.splices.val, e.unit = u)
    (room : l.state.splices.val.length < Usize.max)
    (active : l.active.val[r.target.index.val]? = some true)
    (n : reports.Reports) (clean : n.errors = prior →
      l.cached.val[r.target.index.val]? = some none ∧ Unclaimed l.state u s ∧
      l.state.sources.val.length < Usize.max ∧ ParentRoom l.state r.context.owner ∧
      r.context.owner ≠ u ∧ ¬ Finished l.state r.context.owner) :
    ∃ k h b, cache.Loader.finish l g n r u prior = .ok (k,h) ∧
      Receipt (cleared l r) b r u false ∧ Replacement g h r.literal.node r.literal.holder id ∧
      Publication b r u s n.errors prior k ∧ Closures k.state ∧
      Files (CallerTables.resources inputs) l.capacity l.profile base k.state h units ∧
      Stack k.work todo ∧ Discovery.Reserve price k h todo ∧
      rank k todo < rank l (.Complete r u prior :: todo) := by
  obtain ⟨k,h,b,run,receipt,change,step,valid,reserve⟩ :=
    complete_unit files stack before atUnit root literal which first room active n (by
      intro yes
      obtain ⟨slot,fresh,space,parent,_⟩ := clean yes
      exact ⟨slot,fresh,space,(saved.children atUnit).ready,parent⟩)
  refine ⟨k,h,b,run,receipt,change,step,?_,valid,reserve⟩
  have now := files.splice (l := cleared l r) atUnit root literal which
    (iff_of_false Bool.false_ne_true first) (fun f => nomatch f) receipt change
  have names : h.names = g.names := by
    cases dest : r.literal.holder <;> rw [dest] at change <;>
      obtain ⟨_,_,_,rfl,_⟩ := change <;> rfl
  have words' : Words.Identifies h.names := names.symm ▸ words
  obtain ⟨_,rfl,_⟩ := receipt
  refine Closures.publication ?_ ?_ openUnit now fit words' ?_ step
  · exact saved.move rfl
  · exact atUnit
  intro yes
  obtain ⟨_,fresh,_,_,other,owner⟩ := clean yes
  exact ⟨fresh,other,owner⟩

theorem reuse_unit {rs}
    (files : Files rs l.capacity l.profile base l.state g units)
    (saved : Closures l.state) (owner : ¬ Finished l.state r.context.owner)
    (stack : Stack l.work todo) (before : Discovery.Reserve price l g (x :: todo))
    (atUnit : Recorded l.state u s) (root : s.root = some id) (complete : s.completed = true)
    (literal : FromLiteral rs g r.literal.node s)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (earlier : ∃ e ∈ l.state.splices.val, e.unit = u)
    (room : l.state.splices.val.length < Usize.max) (parent : ParentRoom l.state r.context.owner)
    (limit : l.limits.aggregate.val < Usize.max) (n : reports.Reports) :
    ChargeList l.state u s ∧
    ∃ k h out, cache.Loader.hit l g n r u = .ok (k,h,out) ∧ Reuse l g n r u s id k h out ∧
      Closures k.state ∧ Files rs l.capacity l.profile base k.state h units ∧
      Stack k.work todo ∧ Discovery.Reserve price k h todo ∧
      rank k todo < rank l (x :: todo) := by
  obtain ⟨k,h,out,run,step,valid⟩ :=
    reuse files stack before atUnit root complete literal which earlier room parent limit n
  exact ⟨saved.exact u s atUnit complete,k,h,out,run,step,
    saved.reuse owner ⟨_,atUnit,complete⟩ step,valid⟩

end RustM4.SourceImage.Imported

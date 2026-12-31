import Proofs.M4.SourceCopyItem
import Proofs.M4.SourceCopyGrowth

/-! A copied expression adds one node even when a handle repeats
in the list of pairs. Counting these nodes pays for both origin
tables without requiring distinct keys or unused index capacity. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source materialization.copy

structure Priced (a : Analysis) : Prop where
  recorded : Recorded a.deferred.origins
  sources : a.deferred.origins.sources.entries.val.length ≤ a.program.nodes.val.length
  latest : a.deferred.origins.latest.entries.val.length ≤ a.program.nodes.val.length

variable {a b : Analysis} {c : Copies} {g : graph.Graph} {rs : Slice graph.Instance}

theorem Priced.room (prior : Priced a)
    (call : Copies.of a.program (alloc.vec.Vec.deref a.deferred.text) rs = .ok (c,g)) :
    RoomFor a.deferred.origins c.pairs.val.length := by
  have bound := g.nodes.property
  rw [source_copy_growth call] at bound
  exact ⟨le_trans (Nat.add_le_add_right prior.sources _) bound,
    le_trans (Nat.add_le_add_right prior.latest _) bound⟩

theorem Priced.copied (prior : Priced a) {item : PendingBody}
    (call : Copies.of a.program (alloc.vec.Vec.deref a.deferred.text)
      (one_root item.body) = .ok (c,g)) :
    ∃ out b, materialization.copied a item = .ok (out,b) ∧ b.program = g ∧
      Copies.body c item.body = .ok out.body ∧ Copies.node c item.directive = .ok out.directive ∧
      Priced b := by
  obtain ⟨out,next,run,eq,body,directive,ok,left,right⟩ :=
    copy_item (item := item) prior.recorded call (prior.room call)
  refine ⟨out,next,run,eq,body,directive,ok,?_,?_⟩
  · rw [eq,source_copy_growth call]
    exact le_trans left (Nat.add_le_add_right prior.sources _)
  rw [eq,source_copy_growth call]
  exact le_trans right (Nat.add_le_add_right prior.latest _)

/-- The graph can grow during acquisition. The same origins and
a nondecreasing node count suffice for the bound. -/
theorem Priced.later (prior : Priced a)
    (same : b.deferred.origins = a.deferred.origins)
    (size : a.program.nodes.val.length ≤ b.program.nodes.val.length) : Priced b := by
  constructor
  · rw [same]
    exact prior.recorded
  · rw [same]
    exact le_trans prior.sources size
  rw [same]
  exact le_trans prior.latest size

def CopyReturns (a : Analysis) (roots : Slice graph.Instance) :=
  ∃ c g, Copies.of a.program (alloc.vec.Vec.deref a.deferred.text) roots = .ok (c,g)

theorem Priced.renewal (prior : Priced a) {mark : Attempt} {spreads : Bool} {i : graph.Instance}
    (ready : ∀ m, Modules.forget a.modules mark = .ok m →
      scope.Scopes.entered a.scopes i = .ok true →
      ∀ roots, SelectedRoots {a with
          facts := {a.facts with spreads}
          modules := m
          exposure := {a.exposure with complete := false}} roots →
        CopyReturns a (alloc.vec.Vec.deref roots)) : Renewal a mark spreads i := by
  apply renewal_of_copies prior.recorded
  intro m call entered roots selected
  obtain ⟨_,_,make⟩ := ready m call entered roots selected
  exact copy_ready make (prior.room make)

end RustM4.Clauses

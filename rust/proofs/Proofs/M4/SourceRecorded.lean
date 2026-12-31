import Proofs.M4.SourceRemapped
import Proofs.M4.SourceClauseExit
import Proofs.M4.SourceClauseOrigins

/-! On rollback the graph still contains the copies made while
selecting the clause. Each new pair needs at most one entry per
index. Repeated keys can use the space already allocated. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source materialization.copy

structure Recorded (o : Origins) : Prop where
  sources : Ownership.Aligned o.sources
  latest : Ownership.Aligned o.latest

def RoomFor (o : Origins) (n : Nat) :=
  o.sources.entries.val.length + n ≤ Usize.max ∧
  o.latest.entries.val.length + n ≤ Usize.max

theorem Recorded.extend {o : Origins} (prior : Recorded o) (c : Copies)
    (room : RoomFor o c.pairs.val.length) :
    ∃ z, Origins.record o (alloc.vec.Vec.deref c.pairs) = .ok z ∧ Recorded z ∧
      z.sources.entries.val.length ≤ o.sources.entries.val.length + c.pairs.val.length ∧
      z.latest.entries.val.length ≤ o.latest.entries.val.length + c.pairs.val.length := by
  obtain ⟨z,call,left,right,first,last⟩ :=
    source_clause_origins (alloc.vec.Vec.deref c.pairs) prior.sources prior.latest
      (by simpa using room.1) (by simpa using room.2)
  exact ⟨z,call,⟨left,right⟩,by simpa using first,by simpa using last⟩

def CopyReady (a : Analysis) (rs : Slice graph.Instance) :=
  ∃ c g, Copies.of a.program (alloc.vec.Vec.deref a.deferred.text) rs = .ok (c,g) ∧
    Ownership.Aligned c.bodies ∧ Ownership.Aligned c.nodes ∧
    RoomFor a.deferred.origins c.pairs.val.length

theorem renewal_of_copies {a : Analysis} {mark : Attempt} {spreads : Bool} {i : graph.Instance}
    (prior : Recorded a.deferred.origins)
    (ready : ∀ m, Modules.forget a.modules mark = .ok m →
      scope.Scopes.entered a.scopes i = .ok true →
      ∀ rs, SelectedRoots {a with
          facts := {a.facts with spreads}
          modules := m
          exposure := {a.exposure with complete := false}} rs →
        CopyReady a (alloc.vec.Vec.deref rs)) : Renewal a mark spreads i := by
  intro m call entered
  let b := {a with
    facts := {a.facts with spreads}
    modules := m
    exposure := {a.exposure with complete := false}}
  obtain ⟨z,run,_⟩ := renew_after_copy (a := b) (by
    intro rs selected
    obtain ⟨c,g,copy,bodies,nodes,room⟩ := ready m call entered rs selected
    obtain ⟨o,record,_⟩ := prior.extend c room
    exact ⟨c,g,o,copy,bodies,nodes,record⟩)
  exact ⟨z,run⟩

end RustM4.Clauses

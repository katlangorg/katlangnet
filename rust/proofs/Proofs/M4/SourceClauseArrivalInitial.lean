import Proofs.M4.SourceClauseArrivalTurns

/-! The empty selection, the detected heads and the actual return of equation analysis initialize the ledger. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.rounds

variable {x : Ledger g} {z : Ledger h} {r b : Reading} {sys : signature.System}
  {m n : budget.Meter} {keys : Slice signature.Key} {vs : Slice (Option signature.Answer)}
  {ks : List signature.Key} {ys : List (Option signature.Answer)} {o : Option signature.Answer}
  {P : Credit}

open signature.select
variable {c d : signature.Selection}

private theorem blank_loop : ∀ c, (∀ a ∈ c.answers.val, a = none) →
    Returns (fun p => ∀ a ∈ p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val, a = none) (signature.Selection.prepare_loop0 c) := by
  apply signature.Selection.prepare_loop0.fixpoint_induct
    (motive := fun loop => ∀ c, (∀ a ∈ c.answers.val, a = none) →
      Returns (fun p => ∀ a ∈ p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val, a = none) (loop c))
  · frame_admissible
  intro loop ih c old out run
  dsimp only at run
  split at run
  · obtain ⟨_,push,run⟩ := returned run
    refine ih _ ?_ _ run
    dsimp only
    rw [Host.pushedAny push]
    intro a hit
    exact (List.mem_append.mp hit).elim (old _) List.mem_singleton.mp
  cases Result.ok_injective run
  exact old

private theorem blank {z} (start : signature.Selection.empty = .ok c)
    (open_ : signature.Selection.reopen c g = .ok d)
    (prep : signature.Selection.prepare {d with system := sys} = .ok z) :
    ∀ a ∈ z.answers.val, a = none := by
  have empty : c.answers.val = [] := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
      catalog.Catalog.new,bind_ok] at start
    cases Result.ok_injective start
    simp
  have same : d.answers = c.answers := by
    unfold signature.Selection.reopen at open_
    obtain ⟨_,_,open_⟩ := returned open_
    obtain ⟨_,_,open_⟩ := returned open_
    cases Result.ok_injective open_
    rfl
  unfold signature.Selection.prepare at prep
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,run,prep⟩ := returned prep
  obtain ⟨_,_,prep⟩ := returned prep
  cases Result.ok_injective prep
  refine blank_loop _ ?_ _ run
  simp [same,empty]

open SourceFinalSurvey

theorem issued {b : Analysis} (x : Run b) : Invoice x.ready x.choice := by
  obtain ⟨c,y,g,m,d,one,two,three,clean,select⟩ := x.select
  obtain ⟨_,own,adds⟩ := registered x.mapped x.clean x.empty one two three clean select
  have names := SourceReplaying.naming_adds (naming x.mapped x.clean) adds
  have bare : Bare g d.system := by
    intro e hit
    obtain ⟨a,at_,kind,eq⟩ := own e hit
    obtain ⟨v,read,all⟩ := names _ (List.mem_of_getElem? at_) kind
    refine ⟨_,by rw [eq]; exact read,List.filterMap_eq_nil_iff.mpr fun p hp => ?_⟩
    obtain ⟨_,tag⟩ := all p hp
    simp [Patterns.child,tag]
  have det := detected_of x.mapped x.clean
  have input := x.mapped.toSettled.input
  obtain ⟨_,entry⟩ := x.mapped.toSettled.start
  have same := (SourceScheduledSettlement.opened entry).1
  have first : Sound x.first.program := by rw [same]; exact initial input
  have ok := Selection.equations (first.detected det) two
  obtain ⟨_,⟨v,read,nil⟩,_⟩ := SourceRecording.loaded_empty input
  have zero : Flat x.first.program 0 := by
    rw [same]
    exact ⟨v,read,by rw [nil]; rfl⟩
  exact selected ok (zero.keep (det.patterns.trans adds.patterns)) bare
    (blank x.empty one three) select x.selected.2

end RustM4.Configured.SourceClauseArrival.Nesting

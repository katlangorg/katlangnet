import Proofs.M4.SourceLocatingSettled
import Proofs.M4.SourceLocatingLoaded

/-! Every binding of a level has a stored name. The settlement keeps the directory
of the written lists, which are loaded lists with their nested lists. It adds
only the inputs of inferred bodies, whose names it takes from the word table. -/

namespace RustM4.Configured.SourceLocating

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledSettlement (opened)

/-- The flat form of a list has only patterns of stored lists. -/
private theorem spread {g : graph.Graph} {P : graph.Pattern → Prop}
    (stored : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, P p) {xs ys : List graph.Pattern}
    (path : Patterns.Expansion g xs ys) (own : ∀ p ∈ xs, P p) : ∀ p ∈ ys, P p := by
  induction path with
  | empty => exact own
  | @node p ps children below rest inner _ _ one two =>
    obtain ⟨first,others⟩ := List.forall_mem_cons.mp own
    refine List.forall_mem_cons.mpr ⟨first,fun q hit => ?_⟩
    rcases List.mem_append.mp hit with left | right
    · refine one (fun x mem => ?_) q left
      cases kid : Patterns.child p with
      | none =>
        rw [kid,Patterns.Contents] at inner
        simp [inner] at mem
      | some i =>
        rw [kid] at inner
        obtain ⟨v,read,rfl⟩ := inner
        exact stored v (List.mem_of_getElem? read) x mem
    exact two others q right

private theorem picked {α : Type} {owner a n : Usize} {v : α} : ∀ {xs : List (Usize × α)},
    pick owner a n xs = some v → ∃ x ∈ xs, x.2 = v
  | [],hit => by cases hit
  | (key,x) :: xs,hit => by
    rw [pick] at hit
    split at hit
    · exact ⟨_,List.mem_cons_self,Option.some.inj hit⟩
    obtain ⟨y,mem,eq⟩ := picked hit
    exact ⟨y,List.mem_cons_of_mem _ mem,eq⟩

/-- Each level of a settled program binds only names of the word table. -/
theorem source_settled_names {l : Loaded} {a : Analysis} {s : scope.Scopes}
    {f : «structure».Facts} {k : «structure».solve.Layers} {m : budget.Meter}
    (_ : NarrowRoom) (_ : FallbackRoom) (state : Schedule.Settled l a s f k m)
    (_ : m.failure = none) : ∀ id ∈ s.order.val, ∀ n o, scope.Scopes.binding s id n = .ok (some o) →
      o.capture.name.val < a.program.names.words.val.length := by
  have seat := (settled_lodged state).2
  intro id _ n o run
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  have track := Settlement.tracks call
  have same := (opened start).1
  rw [scope.Scopes.binding] at run
  obtain ⟨level,_,run⟩ := returned run
  obtain ⟨found,look,run⟩ := returned run
  cases found with
  | none =>
    obtain ⟨found,look,run⟩ := returned run
    cases found with
    | none => cases Result.ok_injective run
    | some b =>
      cases Result.ok_injective run
      exact seat.names o (get_mem look)
  | some b =>
    cases Result.ok_injective run
    obtain ⟨_,_,again,first,_⟩ := Schedule.initial_lookup actions input
    cases Result.ok_injective (again.symm.trans start)
    have named := (Stock.input_sound actions input).named
    rw [track.captures] at look
    obtain ⟨_,again,entry⟩ := indexed first.tables.binders level.signature n
    cases Result.ok_injective (again.symm.trans look)
    have directory := first.directory level.signature
    split at directory
    case isFalse => cases (directory n o).mpr ((entry o).mp rfl)
    obtain ⟨ps,⟨v,read,path⟩,names⟩ := directory
    obtain ⟨⟨_,_⟩,mem,rfl⟩ := picked ((names n o).mpr ((entry o).mp rfl))
    obtain ⟨p,hit,shape⟩ := List.mem_filterMap.mp mem
    have good := spread named path (named v (List.mem_of_getElem? read)) p hit
    rw [same]
    have word := good.1
    rw [Ownership.named] at shape
    cases kind : p.kind <;> rw [kind] at shape word <;> cases shape
    exact word

end RustM4.Configured.SourceLocating

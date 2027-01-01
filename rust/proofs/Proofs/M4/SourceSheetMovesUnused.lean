import Proofs.M4.SourceSheetMovesPreserve

/-! Initial blank references and the unused part of the final table. -/

namespace RustM4.Sheet.SourceSheetMoves.Offsite

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Configured.SourceScheduledRewriting (edited_at)
open Configured.SourceAnswering (at_read)
open Configured.SourceSettling (Placed)
open Ownership.Settlement

variable {P : graph.Node → Prop} {g : graph.Graph} {s : scope.Scopes} {f x t : «structure».Facts}
  {α β γ : Type} {n : graph.Node} {c d : Changes} {i : graph.Instance}

open Configured SourceSheetResolution SourceSheetPrograms

-- Reuse the initial table lemma with its private result type.
open Lean in
run_cmd do
  Elab.Command.liftCoreM do
    let origin := mkPrivateNameCore `Proofs.M4.SourceLocatingFresh
      `RustM4.Configured.SourceLocating.blanks
    let info ← getConstInfo origin
    addDecl (.thmDecl {
      «name» := mkPrivateName (← getEnv) `RustM4.Sheet.SourceSheetMoves.Offsite.blanks
      levelParams := []
      type := info.type
      value := mkConst origin })

theorem spare {o : Opening} (a : Settled o) (clear : a.a.failure = none) :
    ∀ i k, SourceSheetPrograms.Reads o.l.program i k → ¬Placed a.u i →
      Points a.f i .Unused := by
  have run := a.settle
  unfold «structure».settle at run
  obtain ⟨f,start,run⟩ := returned run
  obtain ⟨⟨u,h,k,t⟩,call,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse bad =>
    have same := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).2).2
    simp [same,clear] at bad
  obtain ⟨⟨x,v⟩,inputs,run⟩ := returned run
  have before := UpdateTrace.solved o.s.scopes _ _ _ _ _ (.refl _) _ call
  have later : Updates v o.s.scopes :=
    UpdateTrace.order_inputs o.s.scopes _ _ _ before _ inputs
  have empty : alloc.vec.Vec.is_empty v.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,unchangedRegions later,o.start.eager]
  simp only [uncurry_apply_pair,empty,bind_ok,↓reduceIte] at run
  obtain ⟨_,factsEq,_,_⟩ := (show v = a.u ∧ x = a.f ∧ k = a.layers ∧ t = a.a from by
    simpa only [Prod.mk.injEq] using Result.ok_injective run)

  have actions := SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  have reads := SourceReachedSettlement.input_reads o.input
  have begun := SourceScheduledSettlement.opening_state actions o.input o.start.run reads start
  have init := o.start.fields.facts
  obtain ⟨_,_,load,_⟩ := o.entry.acquired
  have saved := (Idle.settings load).2
  rw [Layers.new,init,bind_ok] at saved
  rw [o.start.fields.saved,← Result.ok_injective saved] at call
  let Q := fun n : graph.Node => n.val < o.s.program.nodes.val.length ∧ ¬Placed a.u n
  have away : Away Q o.s.scopes := by
    intro n hn hit
    have old := tracks a.settle
    obtain ⟨l,mem,here⟩ := hit
    have step := List.mem_map_of_mem (f := position) mem
    rw [← old.levels] at step
    obtain ⟨r,inList,eq⟩ := List.mem_map.mp step
    have same := congrArg scope.Level.occurrences eq
    change r.occurrences = l.occurrences at same
    exact hn.2 ⟨r,inList,by rwa [same]⟩
  have initial : Spare Q f := by
    intro n hn
    have low := hn.1.trans_eq begun.held.references.symm
    rw [List.getElem?_eq_getElem low,Option.map_some]
    exact congrArg some ((blanks init start).2 _ (List.getElem_mem _)).1
  have kept := (solved start initial away call).ordered inputs
  rw [factsEq] at kept
  rintro i k ⟨_,get,_⟩ miss
  have low := (List.getElem?_eq_some_iff.mp get).choose
  have same := kept i ⟨by rwa [o.start.fields.table],miss⟩
  cases eq : a.f.references.val[i.val]? with
  | none => simp [eq] at same
  | some v =>
    simp only [eq,Option.map_some,Option.some.injEq] at same
    exact ⟨v,eq,same⟩

theorem unused {o : Opening} (a : Settled o) (clear : a.a.failure = none) : Unused a := by
  intro i k read miss
  obtain ⟨v,at_,same⟩ := spare a clear i k read miss
  exact ⟨v,at_,by simp [same]⟩

end RustM4.Sheet.SourceSheetMoves.Offsite

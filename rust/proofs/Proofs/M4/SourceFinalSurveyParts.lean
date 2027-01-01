import Proofs.M4.SourceFinalSurveySolve

/-! The returned solver leaves both the stored offers and the source of
each named input. Read the one actual run of its queue and finishing pass. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches
open SourceScheduledSettlement SourceReachedSettlement SourceScheduledResolution
open SourceChoosing (record_runs allocate_runs)
open SourceSettling (Slim finish_slim)
open SourceScheduledRewriting (Traced)
open katlang_kernel.«structure».solve (Queue)

private theorem saved_layers {l : Loaded} {m reason a old}
    (made : «structure».solve.Layers.new l.prelude = .ok l.deferred.layers)
    (opened : Absent.Opened l m reason a old) : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  rw [«structure».solve.Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

/-- A clean result of the whole solver, with everything the next passes need. -/
theorem solver_result (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (opens : Opened a.program a.scopes)
    {v : «structure».Facts}
    (extend : «structure».Facts.extend a.facts a.program a.scopes = .ok v)
    {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers} {b : budget.Meter}
    (run : «structure».solve.run a.program a.scopes v a.deferred.layers a.meter = .ok (s,f,k,b))
    (clean : b.failure = .none) : Parted a.program a.scopes l.prelude s f ∧
      Slim f ∧ Traced a.program f := by
  obtain ⟨single,_,live⟩ := actions.documents
  have known := input
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := known
  obtain ⟨_,_,_,_,opened',again,_,lookup,_⟩ :=
    SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image active
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨n,q,fresh,queue,_,entries,waiting,rows,aligned,empty⟩ := source_scheduled_queue lookup
  rw [saved_layers (Idle.settings load).2 opened'] at run
  unfold «structure».solve.run at run
  simp only [fresh,bind_ok] at run
  obtain ⟨⟨entered,c⟩,record,run⟩ := returned run
  cases entered with
  | false =>
    cases Result.ok_injective run
    obtain ⟨_,again,_,_,dead⟩ := finishes (record_runs a.meter (alloc.vec.Vec.len a.scopes.order))
    cases Result.ok_injective (again.symm.trans record)
    exact absurd clean (dead rfl)
  | true =>
  obtain ⟨x,wide,run⟩ := returned run
  obtain ⟨y,deep,run⟩ := returned run
  obtain ⟨_,sum,run⟩ := returned run
  cases Result.ok_injective sum
  obtain ⟨⟨paid,t⟩,store,run⟩ := returned run
  cases paid with
  | false =>
    cases Result.ok_injective run
    obtain ⟨_,again,_,_,dead⟩ := finishes (allocate_runs c (core.num.Usize.saturating_add x y))
    cases Result.ok_injective (again.symm.trans store)
    exact absurd clean (dead rfl)
  | true =>
  obtain ⟨_,made,run⟩ := returned run
  cases Result.ok_injective (made.symm.trans queue)
  obtain ⟨_,one,run⟩ := returned run
  cases Result.ok_injective (one.symm.trans extend)
  obtain ⟨_,two,run⟩ := returned run
  cases Result.ok_injective (two.symm.trans extend)
  obtain ⟨⟨s1,f1,k1,b1⟩,loop,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse still =>
    cases Result.ok_injective run
    exact absurd (by simp [clean]) still
  rename_i still
  have quiet : b1.failure = none := by simpa using still
  obtain ⟨good,_,storage,_⟩ := recorded record
  obtain ⟨limit,_,_⟩ := opened_meter start good
  obtain ⟨_,few⟩ := granted (by rw [storage]; exact limit) wide deep store
  have large : 4294967295 ≤ Usize.max := by scalar_tac
  have ready := opening_ready actions input start extend record wide deep store entries waiting
    rows aligned empty
  have first := ready.steady.ground
  have all := counted_total first fresh (by omega)
  have seats := opening_seats start
  have sized : Sized a.program a.scopes a.scopes.order.val.length :=
    ⟨fun i hit => (counted first fresh i hit).trans few,opens,
      fun i k low place => (List.getElem?_eq_some_iff.mp (seats i k low place)).choose⟩
  obtain ⟨⟨w,state⟩,brief⟩ := solver_bounds _ sized seats ready loop quiet
  have order : s1.order = a.scopes.order := by rw [state.same]
  have cells : ∀ i, span s1 i = span a.scopes i := fun i => by rw [state.same]; rfl
  have sum : SourceReachedSettlement.total s1 s1.order.val =
      SourceReachedSettlement.total a.scopes a.scopes.order.val := by
    rw [order]
    unfold SourceReachedSettlement.total
    rw [List.map_congr_left (fun i _ => cells i)]
  have top : b1.work.val ≤ Usize.max := by scalar_tac
  have chosen := state.chosen
  have refused := state.refused
  have spans : ∀ i ∈ a.scopes.order.val, span a.scopes i ≤ 4194304 :=
    fun i hit => (counted first fresh i hit).trans few
  obtain ⟨u,h,_,m,done,left⟩ := finish_runs state.ground state.formation
    (fun i x hit => by rw [cells]; exact brief i x hit) state.limit state.stored
    (fun i hit => by rw [cells]; exact spans i (by rwa [← order]))
    (fun i hit => by rw [cells]; exact opens i (by rwa [← order]))
    (by rw [sum]; omega) (by rw [sum]; omega)
  obtain ⟨⟨_,_,_⟩,call,run⟩ := returned run
  cases Result.ok_injective (call.symm.trans done)
  cases Result.ok_injective run
  have begun := Native.extended (z := a.scopes) (opened start).2.1 extend
  have over := Native.looped (z := a.scopes) (a := l.prelude) (b := l.prelude) (e := l.prelude)
    a.program (alloc.vec.Vec.len a.scopes.order) a.scopes v ⟨v,v⟩ t q
    ⟨fun _ => rfl,begun,begun,begun⟩ _ loop
  refine ⟨⟨⟨_,m,left,state.same,by omega⟩,by omega,spans,(Native.finished over.here done).1,
    (opened start).1 ▸ starting_room start good⟩,?_,?_⟩
  · have cells : ∀ i, span s i = span a.scopes i := fun i => by rw [left.noted.same,state.same]; rfl
    have order : s.order = a.scopes.order := by rw [left.noted.same,state.same]
    exact finish_slim done clean left.ground state.formation state.limit state.stored
      (fun i hit => by rw [cells]; exact spans i (by rwa [← order]))
      (fun i hit => by rw [cells]; exact opens i (by rwa [← order]))
  have init := (opening_state actions input start (input_reads input) extend).held
  have blank := (SourceScheduledRewriting.unnamed (opened start).2.1 extend).1
  have traced : Traced a.program v := fun x hit =>
    ⟨(init.summed x hit).row,fun n eq => by rw [blank x hit] at eq; cases eq⟩
  have calm := SourceScheduledRewriting.looped _ _ _ _ _ _ _ ⟨traced,traced,traced⟩ _ loop
  exact SourceScheduledRewriting.finished calm.here done

end RustM4.Configured.SourceFinalSurvey

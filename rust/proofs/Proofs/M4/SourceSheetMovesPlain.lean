import Proofs.M4.SourceSheetMovesSingle

/-! The turn selected by the actual outer loop. Follow the proof of
Survey.turn to keep its answer vector too, then check replay's lifted bit. -/

namespace RustM4.Sheet.SourceSheetMoves.Tables

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root
open Configured.Idle (Range singleton recorded)
open signature (Selection)

variable {c d e : Selection} {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {m u : budget.Meter} {o : Opening} {q : Picked o} {p : Survey q}

open signature (System Equation Key)
open Configured.SourceFinalSurvey
open Configured.SourceScheduledSettlement (finishes)
open Configured.SourceFinalPlans (empty_selection source_begun)

variable {y z : signature.System} {i : graph.Instance} {ids : List graph.Instance}

open signature.rounds (Reading)
open signature.regions (Regions)
open signature.components (Domain Partition)
open Configured.Idle (one)
variable {r r' : Reading} {ks : Slice Key} {link : Bool} {v : signature.Answer}
  {vs : alloc.vec.Vec (Option signature.Answer)} {t : Turn p}

private theorem nextTurn : core.num.Usize.saturating_add 0#usize 1#usize = 1#usize :=
  UScalar.eq_of_val_eq (by rw [RustM3.add_val _ _ (by have := RustM2.room; simp; omega)];simp)

private theorem issued {a : signature.Selection} {g : graph.Graph} {s : scope.Scopes}
    {f : «structure».Facts} {m : overlay.Map} {b : budget.Meter} {i} {st} :
    signature.select.Selection.select_loop1 a g s f m b i st (singleton 0#usize) 1#usize =
      .ok (a,g,b,st) := by
  rw [signature.select.Selection.select_loop1]
  simp [fetch,Configured.Idle.singleton]

private theorem actual_turn (p : Survey q) :
    ∃ t : Turn p, Unchanged t → p.result.answers = t.result.answers := by
  have run := p.select
  simp only [signature.select.Selection.select,lift,bind_ok] at run
  obtain ⟨amount,scale,run⟩ := returned run
  obtain ⟨⟨b,meter⟩,pay,run⟩ := returned run
  cases b
  · have eq := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).2
    exact (allocated pay (by rw [eq,p.clear])).elim
  simp only [core.slice.Slice.iter,bind_ok,Configured.Idle.order q.toSettled.order.2.1] at run
  obtain ⟨state,init,run⟩ := returned run
  obtain ⟨ranges,count,run⟩ := returned run
  obtain ⟨⟨a,g,k,w⟩,loop,run⟩ := returned run
  obtain ⟨endAt,last⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨graphEq,clock⟩ := Prod.mk.inj last
  rw [graphEq,clock] at loop
  rw [signature.select.Selection.select_loop1] at loop
  simp only [fetch,bind_ok,deref_val] at loop
  rw [show (singleton 0#usize).val[(0#usize : Usize).val]? = some 0#usize from rfl] at loop
  simp only at loop
  split at loop
  · simp at loop
  next set get =>
  obtain ⟨keys,copy,loop⟩ := returned loop
  obtain ⟨⟨seen,charged⟩,survey,loop⟩ := returned loop
  obtain ⟨entered,boundary,loop⟩ := returned loop
  obtain ⟨⟨result,h,after,t⟩,unit,loop⟩ := returned loop
  obtain ⟨⟨go,conclusion⟩,save,loop⟩ := returned loop
  have endTurn : h = p.after ∧ t = p.clock ∧
      (t.failure = none → conclusion = a) := by
    cases go
    · simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at loop
      split at loop
      · next failed =>
        obtain ⟨_,_,loop⟩ := returned loop
        obtain ⟨_,r⟩ := Prod.mk.inj (Result.ok_injective loop)
        exact ⟨(Prod.mk.inj r).1,(Prod.mk.inj (Prod.mk.inj r).2).1,
          fun ok => by simp [ok] at failed⟩
      replace loop := Result.ok_injective loop
      simp only [Prod.mk.injEq] at loop
      exact ⟨loop.2.1,loop.2.2.1,fun _ => loop.1⟩
    simp only [uncurry_apply_pair,↓reduceIte,lift,bind_ok,nextTurn,issued] at loop
    replace loop := Result.ok_injective loop
    simp only [Prod.mk.injEq] at loop
    exact ⟨loop.2.1,loop.2.2.1,fun _ => loop.1⟩
  have clear := (congrArg budget.Meter.failure endTurn.2.1).trans p.clear
  rw [endTurn.1,endTurn.2.1] at unit
  let turn : Turn p := ⟨{p.first with ranges},result,amount,meter,state,ranges,set,keys,seen,charged,
    entered,after,scale,pay,init,count,rfl,get,copy,survey,by simpa using boundary,unit⟩
  refine ⟨turn,fun unchanged => ?_⟩
  obtain ⟨vacant,no,none_,same⟩ := unchanged
  have receipt := Configured.Idle.record_turn vacant no (same.trans none_)
  have nil : alloc.vec.Vec.len p.first.refusals = 0#usize := by
    change p.first.refusals = alloc.vec.Vec.new _ at none_
    rw [none_]; rfl
  rw [clear,nil] at save
  have written := (Prod.mk.inj (Result.ok_injective (save.symm.trans receipt))).2
  rw [←endAt,←endTurn.2.2 clear,written]

private theorem bits {bs' : alloc.vec.Vec Bool} {as' : alloc.vec.Vec signature.Answer}
    {flag : Bool} (absent : Plain v) :
    ∀ (xs : List (Option signature.Answer)) (it : RustM4.Cursor (Option signature.Answer))
      (bs : alloc.vec.Vec Bool) (as_ : alloc.vec.Vec signature.Answer),
      Rest it.iter xs → it.count.val + xs.length ≤ Usize.max →
      (∀ a, some a ∈ xs → Plain a) →
      signature.replay.resolve_loop0 it y bs as_ false v = .ok (z,bs',as',flag) → flag = false := by
  intro xs
  induction xs with
  | nil =>
    intro it bs zs rest _ _ run
    rw [signature.replay.resolve_loop0,RustM4.last rest,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons x xs ih =>
    intro it bs zs rest room good run
    obtain ⟨j,turn,tail,count⟩ := RustM4.advance rest room
    simp only [List.length_cons] at room
    rw [signature.replay.resolve_loop0,turn,bind_ok] at run
    obtain ⟨a,choice,run⟩ := returned run
    have low : Plain a := by
      cases x
      · cases Result.ok_injective choice; exact absent
      cases Result.ok_injective choice
      exact good _ List.mem_cons_self
    simp only [low.1,Bool.false_eq_true,↓reduceIte,bind_ok,uncurry_apply_pair] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact ih _ _ _ tail (by omega) (fun a mem => good a (List.mem_cons_of_mem _ mem)) run

private theorem fixed {map flag} (answers : SimpleAnswers c)
    (run : signature.replay.resolve g s map c m = .ok (flag,h,d,u)) :
    h = g ∧ d.answers = c.answers := by
  unfold signature.replay.resolve at run
  obtain ⟨_,get,run⟩ := returned run
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at run
  obtain ⟨⟨_,_,_,_⟩,walk,run⟩ := returned run
  have off := bits (plain get) c.answers.val _ _ _ (by simp [Rest]) (by simp) answers walk
  simp only [uncurry_apply_pair,off,Bool.false_eq_true,↓reduceIte] at run
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

theorem identical (isolated : Isolated) (answers : Answers q.toSettled)
    (p : Survey q) (again : Replayed p) (ok : q.b.failure = none) :
    q.k = q.h ∧ SimpleAnswers q.sel := by
  obtain ⟨t,record⟩ := actual_turn p
  obtain ⟨unchanged,same,good⟩ := single_turn isolated answers t
  have simple : SimpleAnswers p.result := by
    unfold SimpleAnswers
    rw [record unchanged]
    exact good
  obtain ⟨_,_,_,_,_,_,one,final,graph⟩ := replay p again ok
  obtain ⟨equal,keep⟩ := fixed simple one
  refine ⟨graph.trans (equal.trans same),?_⟩
  unfold SimpleAnswers
  rw [final,keep]
  exact simple

theorem finished (isolated : Isolated) (q : Edited o) (done : q.ed.complete = true)
    (answers : Answers q.toSettled) : q.k = q.h ∧ SimpleAnswers q.sel := by
  have clean := (Applied.all q.applyStep done).2.1
  obtain ⟨p,next⟩ := q.toPicked.survey (clear_of q done).1 (clear_of q done).2 clean
  obtain ⟨t,record⟩ := p.turn
  have interval := record (single_turn isolated answers t).1
  refine identical isolated answers p (next ?_) clean
  have at_ : p.result.ranges.val[(0#usize : Usize).val]? = some (some (0#usize,0#usize,0#usize)) :=
    by rw [interval]; rfl
  rw [Lifting.blocked,at_]
  simp

end RustM4.Sheet.SourceSheetMoves.Tables

namespace RustM4.Sheet.SourceSheetMoves

open SourceSheetResolution

theorem unit_tables_of_isolated (isolated : Tables.Isolated) : UnitTables :=
  fun _ _ answers _ t => (Tables.single_turn isolated answers t).1

theorem replay_tables_of_isolated (isolated : Tables.Isolated) : ReplayTables := by
  intro o q room answers p _ again
  have equal := (Tables.identical isolated answers p again room.clear).1
  refine ⟨(Tables.replay p again room.clear).1,?_,?_⟩
  · rw [equal]
    exact (Growth.refl _).extra (by decide) (by decide)
  rw [equal]

end RustM4.Sheet.SourceSheetMoves

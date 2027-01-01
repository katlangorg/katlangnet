import Proofs.M4.SourceLocatingFresh
import Proofs.M4.SourceSettlingTables
import Proofs.M4.SourceScheduledReportsDetected

/-! What a settled program records. The solver starts from facts without any
handle, and each of its stages adds stored ones only. -/

namespace RustM4.Configured.SourceLocating

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open SourceAdmission.SourceBranches
open SourceScheduledSettlement SourceReachedSettlement
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : Layers} {m : budget.Meter}

private theorem saved_layers {l : Loaded} {m reason a old}
    (made : Layers.new l.prelude = .ok l.deferred.layers)
    (opened : Absent.Opened l m reason a old) : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  rw [Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

/-- The whole solver keeps the handles of the first extension. -/
private theorem solved {g : graph.Graph} {z s : scope.Scopes} {x v f : «structure».Facts}
    {m b : budget.Meter} {k} (reads : Reads g) (extend : Facts.extend x g z = .ok v)
    (first : Lodged g v) (seat : Seated g z)
    (run : solve.run g z v ⟨x,x⟩ m = .ok (s,f,k,b)) : Lodged g f ∧ Seated g s := by
  unfold solve.run at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨entered,_⟩,_,run⟩ := returned run
  cases entered with
  | false => cases Result.ok_injective run; exact ⟨first,seat⟩
  | true =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
  cases paid with
  | false => cases Result.ok_injective run; exact ⟨first,seat⟩
  | true =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  cases Result.ok_injective (one.symm.trans extend)
  obtain ⟨_,two,run⟩ := returned run
  cases Result.ok_injective (two.symm.trans extend)
  obtain ⟨⟨_,_,_,_⟩,loop,run⟩ := returned run
  obtain ⟨calm,seat⟩ := looped_rounds g reads _ _ _ _ _ _ ⟨first,first,first⟩ seat _ loop
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨_,_,_⟩,done,run⟩ := returned run
    cases Result.ok_injective run
    exact finished calm.here seat done
  cases Result.ok_injective run
  exact ⟨calm.here,seat⟩

/-- A settled program records stored handles only, and its inputs have stored names. -/
theorem settled_lodged (state : Schedule.Settled l a s f k m) :
    Lodged a.program f ∧ Seated a.program s := by
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  unfold «structure».settle at call
  obtain ⟨v,extend,call⟩ := returned call
  obtain ⟨⟨s1,f1,k1,b⟩,run,call⟩ := returned call
  have reads := input_reads input
  have begun := opening_state actions input start reads extend
  have same := (opened start).1
  have reads : Reads a.program := by rw [same]; exact reads
  have first : Lodged a.program v :=
    first_lodged (opened start).2.1 extend begun.held.summaries begun.answers
  have seat : Seated a.program a.scopes := ⟨begun.ground.levels,by simp [begun.inferred]⟩
  have layers : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
    obtain ⟨single,_,live⟩ := actions.documents
    obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := input
    obtain ⟨_,_,_,_,opened',again,_⟩ :=
      SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image
          active
    cases Result.ok_injective (again.symm.trans start)
    exact saved_layers (Idle.settings load).2 opened'
  rw [layers] at run
  obtain ⟨here,seat⟩ := solved reads extend first seat run
  change (if core.option.Option.is_none b.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs f1 a.program s1
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,k1,b)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh a.program next
      .ok (z,fresh,k1,b))
    else .ok (s1,f1,k1,b)) = Result.ok (s,f,k,m) at call
  split at call
  case isFalse => cases Result.ok_injective call; exact ⟨here,seat⟩
  obtain ⟨⟨t,u⟩,order,call⟩ := returned call
  obtain ⟨last,seat⟩ := ordered here reads seat order
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true => cases Result.ok_injective call; exact ⟨last,seat⟩
  | false =>
    obtain ⟨_,verdict,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨last,judged seat verdict⟩

/-- The settlement records stored levels and stored expressions. -/
theorem source_located : SourceScheduledReports.Located := by
  intro l a s f k m state _
  have held := (settled_lodged state).1
  exact ⟨held.levels,fun r hit n same => held.heads r hit n same,
    fun x hit => (held.kept x hit).1⟩

end RustM4.Configured.SourceLocating

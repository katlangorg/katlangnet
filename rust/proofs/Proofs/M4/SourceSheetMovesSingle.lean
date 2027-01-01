import Proofs.M4.SourceSheetMovesLocal

/-! Selection on the sole possible local key. Separate the shape of the
component partition from the metered execution and the outcome. -/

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

structure Alone (gs : Partition) (rs : Regions) : Prop where
  group : ∃ v, gs.groups.val = [v] ∧ v.val = [0#usize]
  ready : ∀ b, Regions.blocked rs 0#usize = .ok b → b = false
  idle : rs.failed = false
  empty : rs.entries.val = []

def Isolated : Prop :=
  ∀ {o : Opening} (q : Picked o), Answers q.toSettled →
    ∀ (p : Survey q) (t : Turn p) keys x seen charged, Start p t keys x seen charged →
      keys.val = [0#usize] →
      (∃ link, seen.system.equations.val = [rootEquation link]) ∧
      ∀ dom gs rs, Domain.of seen.system (alloc.vec.Vec.deref keys) = .ok dom →
        Domain.groups dom seen.system (Array.to_slice (Aeneas.Std.Array.empty Bool)) true = .ok gs →
        Regions.new gs seen.system = .ok rs → Alone gs rs

variable {gs gs' : Partition} {rs rs' : Regions}

private theorem edited {a back} (step : Regions.edit rs 0#usize = .ok (a,back)) :
    ∀ b, (back b).entries = rs.entries ∧ (back b).failed = rs.failed := by
  unfold Regions.edit at step
  obtain ⟨⟨_,_⟩,_,step⟩ := returned step
  obtain ⟨⟨opt,_⟩,_,step⟩ := returned step
  cases opt
  · simp at step
  cases Result.ok_injective step
  exact fun _ => ⟨rfl,rfl⟩

private theorem marked {result} (run : Regions.mark rs 0#usize result = .ok rs') :
    rs'.entries = rs.entries ∧ (result = .Selected false → rs'.failed = rs.failed) := by
  unfold Regions.mark at run
  obtain ⟨⟨_,_⟩,one,run⟩ := returned run
  cases result
  · simp only [uncurry_apply_pair,bind_ok,↓reduceIte] at run
    cases Result.ok_injective run
    exact ⟨(edited one _).1,fun _ => (edited one _).2⟩
  all_goals
    simp only [uncurry_apply_pair,bind_ok,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨⟨_,_⟩,two,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨(edited two _).1.trans (edited one _).1,fun eq => by cases eq⟩

private theorem next : core.num.Usize.saturating_add 0#usize 1#usize = 1#usize :=
  UScalar.eq_of_val_eq (by rw [RustM3.add_val _ _ (by have := RustM2.room; simp; omega)];simp)

private theorem once {regions : Regions} (single : Alone gs rs) :
    signature.select.Selection.unit_loop0 c g s r m gs regions 1#usize =
    .ok (c,g,r,m.work,m.reads,m.entries,m.storage,m.max_work,m.max_reads,m.max_entries,
      m.max_storage,m.failure,m.cancel_at,gs,regions) := by
  obtain ⟨_,eq,_⟩ := single.group
  rw [signature.select.Selection.unit_loop0]
  simp [fetch,eq]

private theorem loop {a b k l w z j i fail at_} (single : Alone gs rs)
    (system : c.system.equations.val = [rootEquation link]) (answers : SimpleAnswers c)
    (run : signature.select.Selection.unit_loop0 c g s r m gs rs 0#usize =
      .ok (d,h,r',a,b,k,l,w,z,j,i,fail,at_,gs',rs')) :
    h = g ∧ rs'.entries.val = [] ∧ (fail = none → rs'.failed = false ∧ SimpleAnswers d) := by
  obtain ⟨keys,eq,one⟩ := single.group
  rw [signature.select.Selection.unit_loop0] at run
  split at run
  · simp only [fetch,deref_val,eq,bind_ok] at run
    obtain ⟨⟨can,m'⟩,_,run⟩ := returned run
    cases can
    · simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,lift,bind_ok,next,once single] at run
      cases Result.ok_injective run
      exact ⟨rfl,single.empty,fun _ => ⟨single.idle,answers⟩⟩
    obtain ⟨⟨_,_,_,_,_⟩,body,run⟩ := returned run
    simp only [uncurry_apply_pair,lift,bind_ok,next,once single] at run
    cases Result.ok_injective run
    obtain ⟨_,test,body⟩ := returned body
    rw [single.ready _ test] at body
    simp only [Bool.false_eq_true,↓reduceIte] at body
    obtain ⟨⟨_,_,_,_,_⟩,call,body⟩ := returned body
    obtain ⟨_,save,body⟩ := returned body
    cases Result.ok_injective body
    obtain ⟨same,good⟩ := classify (by simpa using one) system answers call
    obtain ⟨old,yes⟩ := marked save
    exact ⟨same,by rw [old,single.empty],fun ok => ⟨(yes (good ok).1).trans single.idle,(good ok).2⟩⟩
  cases Result.ok_injective run
  exact ⟨rfl,single.empty,fun _ => ⟨single.idle,answers⟩⟩

private theorem execute (system : c.system.equations.val = [rootEquation link])
    (answers : SimpleAnswers c) (clear : u.failure = none)
    (shape : ∀ dom gs rs, Domain.of c.system ks = .ok dom →
        Domain.groups dom c.system (Array.to_slice (Aeneas.Std.Array.empty Bool)) true = .ok gs →
        Regions.new gs c.system = .ok rs → Alone gs rs)
    (run : signature.select.Selection.unit c g s r ks m = .ok (d,h,r',u)) :
    Before c d ∧ h = g ∧ SimpleAnswers d := by
  simp only [signature.select.Selection.unit,lift,bind_ok] at run
  obtain ⟨_,dom,run⟩ := returned run
  obtain ⟨_,group,run⟩ := returned run
  obtain ⟨_,setup,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,stop,_,_,rs⟩,walk,run⟩ := returned run
  have kept := local_units_kept _ _ _ _ _ _ _ _ _ walk
  obtain ⟨same,nil,good⟩ := loop (shape _ _ _ dom group setup) system answers walk
  have collect : ∀ (parts : Partition), (if core.option.Option.is_none stop then
      Regions.collect rs parts ks else Aeneas.Std.Result.ok rs) = .ok rs := by
    intro parts
    cases stop
    · simp [Regions.collect,(good rfl).1]
    rfl
  simp only [uncurry_apply_pair,collect,bind_ok,core.slice.Slice.iter] at run
  have tail : Rest ⟨alloc.vec.Vec.deref rs.entries,0⟩ [] := by simp [Rest,nil]
  rw [signature.select.Selection.unit_loop1,exhausted tail,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨kept,same,(good clear).2⟩

theorem single_turn (isolated : Isolated) (answers : Answers q.toSettled) (t : Turn p) :
    Unchanged t ∧ p.after = q.h ∧ SimpleAnswers t.result := by
  obtain ⟨keys,x,seen,charged,entry⟩ := start p answers t
  obtain ⟨_,_,_,_,survey⟩ := entry.charge
  have left : Before t.start seen := survey_kept _ _ _ _ _ _ _ _ survey
  have old : Configured.SourceSealing.Rewalked p.before t.start seen :=
    Configured.SourceSealing.survey_closed _ _ _ _ _ _ _ _ survey
  obtain ⟨same,_,_,empty⟩ := initial_tables p answers
  have simple : SimpleAnswers seen := by
    intro a hit
    rw [old.answers,entry.start] at hit
    change some a ∈ p.first.answers.val at hit
    simp [empty,List.mem_replicate] at hit
  obtain ⟨after,run⟩ := entry.turn
  have done : Before seen t.result ∧ p.after = p.before ∧ SimpleAnswers t.result := by
    rcases entry.few with nil | one
    · have eq : keys = alloc.vec.Vec.new _ := alloc.vec.Vec.ext _ _ nil
      rw [eq,Configured.Idle.empty_unit] at run
      obtain ⟨a,b,_⟩ := (show seen = t.result ∧ p.before = p.after ∧
        x = after ∧ charged = p.clock by simpa only [Prod.mk.injEq] using Result.ok_injective run)
      subst seen
      exact ⟨⟨rfl,rfl,rfl⟩,b.symm,simple⟩
    obtain ⟨⟨_,sys⟩,shape⟩ := isolated q answers p t keys x seen charged entry one
    exact execute sys simple p.clear shape run
  obtain ⟨pos,ok,nil⟩ := turn_fields t
  exact ⟨⟨pos,ok,nil,done.1.refusals.trans left.refusals⟩,done.2.1.trans same,done.2.2⟩

end RustM4.Sheet.SourceSheetMoves.Tables

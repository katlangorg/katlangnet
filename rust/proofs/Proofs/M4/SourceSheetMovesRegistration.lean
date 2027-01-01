import Proofs.M4.SourceSheetMovesFormation

/-! Inspect declaration before classification. Only an inferred root
can add an equation. A written head, including a zero-parameter head,
is always registered as external. -/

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

def rootEquation (link : Bool) : Equation :=
  ⟨0#usize,0#usize,link,alloc.vec.Vec.new _⟩

def Addition (q : Picked o) (xs : List graph.Instance) (es : List Equation) : Prop :=
  if 0#usize ∈ xs then
    ∃ link, signature.equations.algorithm_link q.h q.f 0#usize = .ok link ∧
      es = [rootEquation link]
  else es = []

private theorem register (q : Picked o) (tour : Tour q.toDetected) (inside : i ∈ q.u.order.val)
    (run : signature.equations.System.register y q.h q.f i = .ok (z,h)) :
    h = q.h ∧ z.earlier = y.earlier ∧
      ∃ es, z.equations.val = y.equations.val ++ es ∧ Addition q [i] es := by
  unfold signature.equations.System.register at run
  obtain ⟨a,lookup,run⟩ := returned run
  obtain ⟨⟨sy,arena,head⟩,create,run⟩ := returned run
  have one : arena = q.h ∧ sy.earlier = y.earlier ∧
      ∃ es, sy.equations.val = y.equations.val ++ es ∧ Addition q [i] es := by
    clear run
    have old := (Admit.body_iff ..).mp lookup
    rw [q.toSettled.order.1] at inside
    rcases List.mem_cons.mp inside with rfl|child
    · obtain ⟨_,get,_⟩ := tour.first
      cases Option.some.inj (old.symm.trans get)
      have vacant : o.x.assignment = none := by
        obtain ⟨_,_,_,load⟩ := o.entry.acquired
        have scene := load.scene
        generalize o.c = c at scene
        generalize o.p.worksheet = w at scene
        cases scene with
        | literal _ main | call _ main => exact main.whole
      simp only [(way o).kind,vacant,(way o).head,bind_ok,Bool.false_eq_true,↓reduceIte] at create
      obtain ⟨⟨_,_⟩,select,create⟩ := returned create
      cases Result.ok_injective create
      obtain ⟨link,seen,select⟩ := returned select
      obtain ⟨_,push,select⟩ := returned select
      cases Result.ok_injective select
      refine ⟨rfl,rfl,_,Host.pushedAny push,?_⟩
      simp only [Addition,List.mem_singleton,↓reduceIte]
      exact ⟨link,seen,rfl⟩
    cases eq : o.c with
    | none => simp [eq] at child
    | some d =>
      simp [eq] at child
      subst i
      obtain ⟨_,get,_⟩ := tour.second d eq
      cases Option.some.inj (old.symm.trans get)
      obtain ⟨_,_,proc,_,ne,_⟩ := (way o).inner d eq
      simp only [proc.kind] at create
      cases Result.ok_injective create
      exact ⟨rfl,rfl,[],by simp,by simp [Addition,Ne.symm ne]⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨opt,_⟩,_,run⟩ := returned run
  cases opt <;> cases Result.ok_injective run <;> exact one

private theorem join {xs ys} (nd : (i :: ids).Nodup) (one : Addition q [i] xs)
    (many : Addition q ids ys) : Addition q (i :: ids) (xs ++ ys) := by
  by_cases root : i = 0#usize
  · subst i
    have off := (List.nodup_cons.mp nd).1
    simp [Addition,off] at one many ⊢
    rw [many,List.append_nil]
    exact one
  simp [Addition,Ne.symm root] at one
  simpa [Addition,one,Ne.symm root] using many

private theorem declare (q : Picked o) (tour : Tour q.toDetected) {it}
    (rest : Rest it ids) (nd : ids.Nodup) (listed : ∀ i ∈ ids, i ∈ q.u.order.val)
    (run : signature.equations.System.declare_loop1 it y q.h q.u.levels q.u.order q.u.earlier
      q.u.start q.u.regions q.u.unused q.u.sites q.u.properties q.u.captures q.u.inferred
      q.u.excluded q.u.indexed q.u.module_reads q.f = .ok (z,h)) :
    h = q.h ∧ z.earlier = y.earlier ∧
      ∃ es, z.equations.val = y.equations.val ++ es ∧ Addition q ids es := by
  induction ids generalizing it y with
  | nil =>
    rw [signature.equations.System.declare_loop1,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl,[],by simp,by simp [Addition]⟩
  | cons i ids ih =>
    obtain ⟨next,get,tail⟩ := more rest
    rw [signature.equations.System.declare_loop1,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨y1,g1⟩,one,run⟩ := returned run
    obtain ⟨rfl',earlier,es,base,added⟩ := register q tour (listed _ List.mem_cons_self) one
    subst g1
    obtain ⟨opt,_,run⟩ := returned run
    have complete := fun {y'} => ih (y := y') tail nd.of_cons
      (fun j hj => listed j (List.mem_cons_of_mem _ hj))
    cases opt with
    | none =>
      obtain ⟨same,prev,ys,eq,more_⟩ := complete run
      exact ⟨same,prev.trans earlier,_,by rw [eq,base,List.append_assoc],join nd added more_⟩
    | some k =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨slot,_⟩,_,run⟩ := returned run
      cases slot with
      | none =>
        obtain ⟨same,prev,ys,eq,more_⟩ := complete run
        exact ⟨same,prev.trans earlier,es ++ ys,by simp only [eq,base,List.append_assoc],join nd added more_⟩
      | some _ =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨same,prev,ys,eq,more_⟩ := complete run
        exact ⟨same,prev.trans earlier,es ++ ys,by simp only [eq,base,List.append_assoc],join nd added more_⟩

private theorem analyze (q : Picked o) (tour : Tour q.toDetected)
    (tree : Configured.SourceSelecting.Branching q.u)
    (empty : y.equations.val = []) (early : y.earlier = 0#usize) (blank : y.order.val = [])
    (run : signature.equations.System.analyze y q.h q.u q.f q.a = .ok (z,h,u)) :
    h = q.h ∧ z.earlier = 0#usize ∧ Addition q z.order.val z.equations.val := by
  unfold signature.equations.System.analyze at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  swap
  · cases Result.ok_injective run; exact ⟨rfl,early,by simp [Addition,blank,empty]⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  swap
  · cases Result.ok_injective run; exact ⟨rfl,early,by simp [Addition,blank,empty]⟩
  obtain ⟨⟨_,_⟩,one,run⟩ := returned run
  cases Result.ok_injective run
  unfold signature.equations.System.declare at one
  obtain ⟨_,_,one⟩ := returned one
  obtain ⟨_,_,one⟩ := returned one
  obtain ⟨_,_,one⟩ := returned one
  obtain ⟨order,get,one⟩ := returned one
  obtain ⟨_,again,nd,listed⟩ := finishes (Configured.SourceSelecting.ordering_runs tree)
  cases Result.ok_injective (again.symm.trans get)
  simp only [core.slice.Slice.iter,bind_ok] at one
  obtain ⟨⟨_,_⟩,two,one⟩ := returned one
  cases Result.ok_injective one
  obtain ⟨same,prev,es,eq,added⟩ := declare q tour (by simp [Rest]) nd listed two
  simp only [empty,List.nil_append] at eq
  exact ⟨same,prev.trans early,eq.symm ▸ added⟩

theorem initial_tables (p : Survey q) (answers : Answers q.toSettled) :
    p.before = q.h ∧ p.first.system.earlier = 0#usize ∧
    Addition q p.first.system.order.val p.first.system.equations.val ∧
    p.first.answers.val = List.replicate p.first.system.equations.val.length none := by
  obtain ⟨state,clean⟩ := mapped p
  have tree := (survey_step% selected_tables source_scope_tree) state.toSettled clean
  have tour := detected q.toDetected clean answers
  obtain ⟨start,y,reopen,run,prepare,_⟩ := p.entered
  obtain ⟨equations,nil,_⟩ := empty_selection o.start.fields.choices
  have first : start.system.equations.val = [] ∧ start.system.earlier = 0#usize ∧
      start.system.order.val = [] ∧ start.answers.val = [] := by
    unfold signature.Selection.reopen signature.System.reopen at reopen
    obtain ⟨_,one,reopen⟩ := returned reopen
    obtain ⟨⟨_,_⟩,_,one⟩ := returned one
    obtain ⟨⟨_,_⟩,_,one⟩ := returned one
    obtain ⟨_,_,reopen⟩ := returned reopen
    cases Result.ok_injective one
    cases Result.ok_injective reopen
    exact ⟨equations,UScalar.eq_of_val_eq (by simp [equations]),rfl,nil⟩
  obtain ⟨same,early,added⟩ := analyze q tour tree first.1 first.2.1 first.2.2.1 run
  obtain ⟨_,again,system,answer,_⟩ := finishes (Configured.SourceSelecting.prepare_runs
    {start with system := y} (by simp [first.2.2.2]) (by simp [early]))
  cases Result.ok_injective (again.symm.trans prepare)
  have sys := congrArg Selection.system system
  change p.first.system = y at sys
  rw [sys]
  exact ⟨same,early,added,by simpa [first.2.2.2] using answer⟩

end RustM4.Sheet.SourceSheetMoves.Tables

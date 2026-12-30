import Proofs.M4.PostedResult

/-! Final projection records references and open answers without changing
the summary vector. Recovery can then redirect a pending transparent row.
Track one handle through those edits, without requiring that it exists. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceFinalBranches

open Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {f t : Facts} {j : graph.Instance}

private theorem unchanged (h : References f t) : t.summaries = f.summaries := by
  unfold References at h
  rw [h]

private theorem answers :
    ∀ (x : Facts) c i, Returns (fun p => p.1.summaries = x.summaries)
      (opens.Facts.keep_loop x c i) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ x c i,
      Returns (fun p => p.1.summaries = x.summaries) (loop x c i))
  · frame_admissible
  intro loop ih x c i out run
  dsimp only at run
  obtain ⟨entry,_,run⟩ := returned run
  cases entry
  · cases Result.ok_injective run
    rfl
  obtain ⟨⟨_,keys⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact ih {x with offers := {x.offers with answers := keys}} _ _ out run

private theorem keep {c r} (call : opens.Facts.keep f c = .ok (t,r)) :
    t.summaries = f.summaries := by
  unfold opens.Facts.keep at call
  obtain ⟨⟨x,b,v,i,k,w,l,n⟩,scan,call⟩ := returned call
  have same : x.summaries = f.summaries := answers f c _ (x,b,v,i,k,w,l,n) scan
  change (if (n != 0#usize) = true then Result.ok (x,_) else Result.ok (x,_)) = .ok (t,r) at call
  split at call <;> cases Result.ok_injective call <;> exact same

set_option maxHeartbeats 2400000 in
private theorem readLoop (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance) :
    ∀ it (x : Facts) c, Returns (fun p => p.1.summaries = x.summaries)
      (queries.Facts.reads_loop it x g s id c) := by
  apply queries.Facts.reads_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x c,
      Returns (fun p => p.1.summaries = x.summaries) (loop it x c))
  · frame_admissible
  intro loop ih it x c out run
  dsimp only at run
  obtain ⟨⟨node,next⟩,_,run⟩ := returned run
  cases node
  · cases Result.ok_injective run
    rfl
  obtain ⟨e,_,run⟩ := returned run
  cases term : e.term <;> simp only [term] at run <;> try exact ih next x c out run
  all_goals
    obtain ⟨site,_,run⟩ := returned run
    cases site
    · exact ih next x c out run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨selected,_⟩,_,run⟩ := returned run
    obtain ⟨⟨y,_,_,_⟩,choice,run⟩ := returned run
    have same : x = y := by
      cases selected <;> try exact (Prod.mk.inj (Result.ok_injective choice)).1
      obtain ⟨_,_,choice⟩ := returned choice
      exact (Prod.mk.inj (Result.ok_injective choice)).1
    subst y
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    obtain ⟨⟨_,_⟩,saved,run⟩ := returned run
    have start : References x x := rfl
    exact ((ih next _ _ out run).trans (keep saved)).trans (unchanged (start.write write _))

private theorem reads {g s i c r} (call : queries.Facts.reads f g s i c = .ok (t,r)) :
    t.summaries = f.summaries := by
  unfold queries.Facts.reads at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact readLoop g s i _ f c (t,r) call

set_option maxHeartbeats 1500000 in
private theorem expression {g s n c r}
    (call : queries.Facts.expression f g s n c = .ok (t,r)) : References f t := by
  unfold queries.Facts.expression at call
  obtain ⟨e,_,call⟩ := returned call
  obtain ⟨⟨x,_,_⟩,step,call⟩ := returned call
  have route : References f x := by
    have start : References f f := rfl
    cases term : e.term <;> simp only [term] at step
    case Read =>
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      cases Result.ok_injective step
      exact start
    case Grace =>
      obtain ⟨_,_,step⟩ := returned step
      cases Result.ok_injective step
      exact start
    case Dot _ _ _ args _ =>
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,write,step⟩ := returned step
      by_cases selected : core.option.Option.is_some args = true
      · simp only [ite_eq_left selected] at step
        cases Result.ok_injective step
        exact start.write write _
      simp only [ite_eq_right selected] at step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      cases Result.ok_injective step
      exact start.write write _
    all_goals cases Result.ok_injective step; exact start
  obtain ⟨⟨_,_⟩,receiver,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,written,call⟩ := returned call
  cases Result.ok_injective call
  exact (route.write receiver _).write written _

private theorem occurrences (g : graph.Graph) (s : scope.Scopes) (ns : alloc.vec.Vec graph.Node) :
    ∀ (x : Facts) c i, Returns (fun p => p.1.summaries = x.summaries)
      (queries.Facts.project_loop x g s c ns i) := by
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c i,
      Returns (fun p => p.1.summaries = x.summaries) (loop x c i))
  · frame_admissible
  intro loop ih x c i out run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨node,_,run⟩ := returned run
    cases node
    · exact ih _ _ _ out run
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact (ih _ _ _ out run).trans (unchanged (expression step))
  cases Result.ok_injective run
  rfl

private theorem project {g s i c r} (call : queries.Facts.project f g s i c = .ok (t,r)) :
    t.summaries = f.summaries := by
  unfold queries.Facts.project at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨level,_,call⟩ := returned call
  exact (occurrences g s level.occurrences _ _ _ (t,r) call).trans (reads read)

private theorem openTargets (g : graph.Graph) (s : scope.Scopes) :
    ∀ it (x : Facts) c, Returns (fun p => p.1.summaries = x.summaries)
      (project_final_loop0_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g s.levels s.order s.earlier s.start s.regions
    s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
    (motive := fun loop => ∀ it x c,
      Returns (fun p => p.1.summaries = x.summaries) (loop it x c))
  · frame_admissible
  intro loop ih it x c out run
  dsimp only at run
  obtain ⟨⟨target,next⟩,_,run⟩ := returned run
  cases target
  · cases Result.ok_injective run
    rfl
  obtain ⟨⟨_,_,_⟩,record,run⟩ := returned run
  exact (ih next _ _ out run).trans (unchanged (path_record record))

/-- The two meter exits return the table before the level or after its
open targets. Neither changes the summaries. -/
private theorem levels (g : graph.Graph) (s : scope.Scopes) :
    ∀ it (x : Facts) m, Returns (fun p => p.1.summaries = x.summaries)
      (project_final_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads x m) := by
  apply project_final_loop0.fixpoint_induct g s.levels s.order s.earlier s.start s.regions
    s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
    (motive := fun loop => ∀ it x m,
      Returns (fun p => p.1.summaries = x.summaries) (loop it x m))
  · frame_admissible
  intro loop ih it x m out run
  dsimp only at run
  obtain ⟨⟨id,next⟩,_,run⟩ := returned run
  cases id
  · cases Result.ok_injective run
    rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
  cases paid
  · cases Result.ok_injective run
    rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,step,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨it',_,run⟩ := returned run
  obtain ⟨⟨y,c⟩,opens,run⟩ := returned run
  have same : y.summaries = x.summaries :=
    (openTargets g s it' _ _ (y,c) opens).trans (project step)
  obtain ⟨⟨settled,_⟩,_,run⟩ := returned run
  cases settled
  · cases Result.ok_injective run
    exact same
  exact (ih next _ _ out run).trans same

private theorem projection {g s m w} (call : solve.project_final g s f m = .ok (t,w)) :
    t.summaries = f.summaries := by
  unfold solve.project_final at call
  obtain ⟨_,_,call⟩ := returned call
  exact levels g s _ f m (t,w) call

private theorem slot {a} : f.summary j = .ok a ↔ f.summaries.val[j.val]? = some a := by
  cases get : f.summaries.val[j.val]? <;> simp [Facts.summary,fetch,get]

private def BranchAt (j : graph.Instance) (f : Facts) : Prop :=
  ∀ a, f.summaries.val[j.val]? = some a → a.row = none ∧ a.link = .Calculation

/-- An edit replaces an existing slot. Only a write at the tracked
handle needs to preserve the two fields of the old summary. -/
private theorem BranchAt.put {id old back} (h : BranchAt j f)
    (write : Facts.edit f id = .ok (old,back)) (v : Summary)
    (same : id = j → v.row = old.row ∧ v.link = old.link) : BranchAt j (back v) := by
  obtain ⟨hit,put⟩ := edited write v
  rw [put]
  intro a get
  simp only [RustM3.write_val] at get
  by_cases here : id = j
  · subst id
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    have eq : v = a := by simpa [low] using get
    subst a
    rw [(same rfl).1,(same rfl).2]
    exact h old hit
  have ne : id.val ≠ j.val := fun eq => here (UScalar.eq_of_val_eq eq)
  rw [List.getElem?_set_ne ne] at get
  exact h a get

private theorem BranchAt.endpoint {g id n e} (h : BranchAt j f)
    (call : queries.Facts.set_endpoint f g id n e = .ok t) : BranchAt j t := by
  unfold queries.Facts.set_endpoint at call
  obtain ⟨⟨x,_⟩,step,call⟩ := returned call
  have named : BranchAt j x := by
    cases e <;> try (cases Result.ok_injective step; exact h)
    obtain ⟨_,check,step⟩ := returned step
    cases Result.ok_injective step
    split at check
    · obtain ⟨_,_,check⟩ := returned check
      obtain ⟨⟨_,_⟩,write,check⟩ := returned check
      cases Result.ok_injective check
      exact h.put write _ (fun _ => ⟨rfl,rfl⟩)
    cases Result.ok_injective check
    exact h
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  exact named.put write _ (fun _ => ⟨rfl,rfl⟩)

set_option maxHeartbeats 1300000 in
private theorem recovery (g : graph.Graph) (s : scope.Scopes) (j : graph.Instance) :
    ∀ it x, BranchAt j x → Returns (BranchAt j)
      (deferred.Facts.recover_opened_loop it x g s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
    (motive := fun loop => ∀ it x, BranchAt j x → Returns (BranchAt j) (loop it x))
  · frame_admissible
  intro loop ih it x h out run
  dsimp only at run
  obtain ⟨⟨item,next⟩,_,run⟩ := returned run
  cases item with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih next x h out run
    obtain ⟨a,read,run⟩ := returned run
    split at run
    · exact ih next x h out run
    split at run
    case isFalse => exact ih next x h out run
    obtain ⟨pending,test,run⟩ := returned run
    cases pending
    · exact ih next x h out run
    have other : id ≠ j := by
      intro eq
      subst id
      rw [(h a (slot.mp read)).2] at test
      cases Result.ok_injective test
    simp only [↓reduceIte] at run
    split at run
    · exact ih next x h out run
    obtain ⟨_,_,run⟩ := returned run
    split at run <;> try exact ih next x h out run
    split at run
    · exact ih next x h out run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,usable⟩,_,run⟩ := returned run
    cases usable
    · exact ih next x h out run
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    obtain ⟨_,set,run⟩ := returned run
    exact ih next _ ((h.put write _ (fun eq => (other eq).elim)).endpoint set) out run

private theorem BranchAt.recover {g s} (h : BranchAt j f)
    (call : deferred.Facts.recover_opened f g s = .ok t) : BranchAt j t := by
  unfold deferred.Facts.recover_opened at call
  obtain ⟨_,_,call⟩ := returned call
  exact recovery g s j _ f h t call

private theorem BranchAt.finish {g s u m w} (h : BranchAt j f)
    (call : solve.finish g s f m = .ok (u,t,w)) : BranchAt j t := by
  unfold solve.finish at call
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,complete⟩,_,call⟩ := returned call
  obtain ⟨⟨x,meter⟩,final,call⟩ := returned call
  have projected : BranchAt j x := by
    unfold BranchAt
    rw [projection final]
    exact h
  change (if core.option.Option.is_some meter.failure then Result.ok (_,_,meter) else _) =
    Result.ok (u,t,w) at call
  split at call
  · cases Result.ok_injective call
    exact projected
  cases complete
  · cases Result.ok_injective call
    exact projected
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true => cases Result.ok_injective call; exact projected
  | false =>
    obtain ⟨_,step,call⟩ := returned call
    have recovered := projected.recover step
    cases Result.ok_injective call
    exact recovered

end SourceFinalBranches

open SourceFinalBranches

/-- Solver finalization preserves a rowless calculation at any handle.
The premise and conclusion both allow the summary slot to be absent. -/
theorem source_final_branches {g : graph.Graph} {s u : scope.Scopes} {f t : «structure».Facts}
    {m w : budget.Meter} {j : graph.Instance}
    (call : «structure».solve.finish g s f m = .ok (u,t,w))
    (before : ∀ a, f.summary j = .ok a → a.row = none ∧ a.link = .Calculation) :
    ∀ a, t.summary j = .ok a → a.row = none ∧ a.link = .Calculation := by
  have start : BranchAt j f := fun a get => before a (slot.mpr get)
  exact fun a get => start.finish call a (slot.mp get)

end RustM4.SourceAdmission

import Proofs.M4.SourceLocatingAgree

/-! The solver keeps every stored handle. It records a resolution only from a
lookup, the head of an open target only from its path, and an input only from a
counted read, in each of its three layers. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)
open SourceScheduledSettlement (Reads)
open SourceScheduledReports (Stands)

variable {g : graph.Graph} {f t : «structure».Facts}

private theorem scan (g : graph.Graph) (s : scope.Scopes) (owner : graph.Instance) :
    ∀ it x c ps seen closed, Lodged g x →
      Returns (fun p => Lodged g p.1) (opens.Facts.providers_loop it x g s owner c ps seen closed)
          := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c ps seen closed, Lodged g x →
      Returns (fun p => Lodged g p.1) (loop it x c ps seen closed))
  · frame_admissible
  intro loop ih it x c ps seen closed h out run
  dsimp only at run
  obtain ⟨⟨node,next⟩,_,run⟩ := returned run
  cases node
  · cases Result.ok_injective run
    exact h
  obtain ⟨⟨answer,y,_⟩,target,run⟩ := returned run
  have recorded := h.target target
  cases answer <;> try exact ih next y _ _ _ _ recorded out run
  obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
  cases fresh
  · exact ih next y _ _ _ _ recorded out run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,keys⟩,_,run⟩ := returned run
  exact ih next {y with offers := {y.offers with provided := keys}} _ _ _ _ recorded.same out run

private theorem Lodged.providers {s i c d} (h : Lodged g f)
    (run : opens.Facts.providers f g s i c = .ok (t,d)) : Lodged g t := by
  unfold opens.Facts.providers at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,id,c',ps,closed⟩,looped,run⟩ := returned run
  have scanned : Lodged g x := scan g s i _ f c _ _ _ h (x,id,c',ps,closed) looped
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact scanned.edit write _

private theorem answered : ∀ x c i, Lodged g x → Fair g c →
    Returns (fun p => Lodged g p.1 ∧ ∀ a ∈ p.2.2.2.2.2.1.val, Stands g a.found)
      (opens.Facts.keep_loop x c i) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ x c i, Lodged g x → Fair g c →
      Returns (fun p => Lodged g p.1 ∧ ∀ a ∈ p.2.2.2.2.2.1.val, Stands g a.found) (loop x c i))
  · frame_admissible
  intro loop ih x c i h fair p run
  dsimp only at run
  obtain ⟨o,read,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨h,fair⟩
  | some a =>
    obtain ⟨⟨_,k⟩,add,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    rw [fetch,deref_val] at read
    have known := fair a (List.mem_of_getElem? (Result.ok_injective read))
    refine ih {x with offers := {x.offers with answers := k}} _ _ ?_ ?_ _ run
    · refine ⟨h.size,h.kept,h.levels,h.heads,fun r hit => ?_⟩
      rcases insert_mem add r hit with hit | rfl
      · exact h.answers r hit
      · exact known
    · exact fair

private theorem Lodged.keep {c r} (h : Lodged g f) (fair : Fair g c)
    (run : opens.Facts.keep f c = .ok (t,r)) : Lodged g t ∧ Fair g r := by
  rw [opens.Facts.keep] at run
  obtain ⟨⟨x,b,v,i,j,w,k,l⟩,step,run⟩ := returned run
  have held := answered f c _ h fair (x,b,v,i,j,w,k,l) step
  change (if (l != 0#usize) = true then Result.ok (x,_) else Result.ok (x,_)) =
    Result.ok (t,r) at run
  split at run <;> cases Result.ok_injective run
  · exact ⟨held.1,fun a hit => by simp at hit⟩
  · exact held

set_option maxHeartbeats 2400000 in
private theorem recorded (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
    (levels : s.levels.val.length = g.bodies.val.length) :
    ∀ it x c, Lodged g x → Fair g c → Returns (fun p => Lodged g p.1 ∧ Fair g p.2)
      (queries.Facts.reads_loop it x g s i c) := by
  apply queries.Facts.reads_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it x c, Lodged g x → Fair g c →
      Returns (fun p => Lodged g p.1 ∧ Fair g p.2) (loop it x c))
  · frame_admissible
  intro loop ih it x c h fair p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨h,fair⟩
  | some n =>
    obtain ⟨e,_,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;> try exact ih j x c h fair p run
    all_goals
      obtain ⟨site,_,run⟩ := returned run
      cases site with
      | none => exact ih j x c h fair p run
      | some _ =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨r,c1⟩,look,run⟩ := returned run
        obtain ⟨one,fair1⟩ := resolve_low h fair levels look
        obtain ⟨⟨y,c2,r1,b⟩,chosen,run⟩ := returned run
        have same : x = y ∧ c1 = c2 ∧ r = r1 := by
          cases r <;> try (cases Result.ok_injective chosen; exact ⟨rfl,rfl,rfl⟩)
          obtain ⟨_,_,chosen⟩ := returned chosen
          cases Result.ok_injective chosen
          exact ⟨rfl,rfl,rfl⟩
        obtain ⟨rfl,rfl,rfl⟩ := same
        obtain ⟨⟨c3,r2⟩,final,run⟩ := returned run
        have late : Stands g r2 ∧ Fair g c3 := by
          split at final
          · obtain ⟨_,_,final⟩ := returned final
            split at final
            · cases Result.ok_injective final; exact ⟨one,fair1⟩
            obtain ⟨⟨r3,c4⟩,again,final⟩ := returned final
            obtain ⟨two,fair2⟩ := opened_low h fair1 again
            obtain ⟨r4,pick,final⟩ := returned final
            cases Result.ok_injective final
            refine ⟨?_,fair2⟩
            cases r3 <;> cases Result.ok_injective pick <;> trivial
          cases Result.ok_injective final
          exact ⟨one,fair1⟩
        obtain ⟨⟨old,_⟩,write,run⟩ := returned run
        obtain ⟨⟨_,_⟩,keep,run⟩ := returned run
        obtain ⟨next,fair3⟩ := (h.refer write {old with resolution := r2} late.1
          (h.heads old (at_write write).1)).keep late.2 keep
        exact ih j _ _ next fair3 p run

private theorem Lodged.reads {s i c r} (h : Lodged g f) (fair : Fair g c)
    (levels : s.levels.val.length = g.bodies.val.length)
    (run : queries.Facts.reads f g s i c = .ok (t,r)) : Lodged g t ∧ Fair g r := by
  rw [queries.Facts.reads] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact recorded g s i levels _ _ _ h fair (t,r) run

set_option maxHeartbeats 1500000 in
private theorem Lodged.expression {s n c r} (h : Lodged g f)
    (run : queries.Facts.expression f g s n c = .ok (t,r)) : Lodged g t := by
  rw [queries.Facts.expression] at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨⟨y,_,_⟩,step,run⟩ := returned run
  have held : Lodged g y := by
    cases term : e.term <;> simp only [term] at step <;>
      try (cases Result.ok_injective step; exact h)
    · obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      cases Result.ok_injective step
      exact h
    · obtain ⟨_,_,step⟩ := returned step
      cases Result.ok_injective step
      exact h
    · rename_i receiver member selection args extra
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,write,step⟩ := returned step
      by_cases selected : core.option.Option.is_some args = true
      · simp only [ite_eq_left selected] at step
        cases Result.ok_injective step
        exact h.mark write _
      simp only [ite_eq_right selected] at step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      cases Result.ok_injective step
      exact h.mark write _
  obtain ⟨⟨_,_⟩,receiver,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,written,run⟩ := returned run
  cases Result.ok_injective run
  exact (held.mark receiver _).mark written _

private theorem nodes (g : graph.Graph) (s : scope.Scopes) (ns : alloc.vec.Vec graph.Node) :
    ∀ x c j, Lodged g x → Fair g c →
      Returns (fun p => Lodged g p.1 ∧ Fair g p.2) (queries.Facts.project_loop x g s c ns j) := by
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c j, Lodged g x → Fair g c →
      Returns (fun p => Lodged g p.1 ∧ Fair g p.2) (loop x c j))
  · frame_admissible
  intro loop ih x c j h fair p run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih _ _ _ h fair _ run
    | some n =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ _ (h.expression step) (fair.same (expression_log step)) _ run
  cases Result.ok_injective run
  exact ⟨h,fair⟩

/-- Projecting a level keeps every stored handle. -/
theorem Lodged.project {s i c r} (h : Lodged g f) (fair : Fair g c)
    (levels : s.levels.val.length = g.bodies.val.length)
    (run : queries.Facts.project f g s i c = .ok (t,r)) : Lodged g t ∧ Fair g r := by
  rw [queries.Facts.project] at run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨l,_,run⟩ := returned run
  obtain ⟨next,fair⟩ := h.reads fair levels read
  exact nodes g s l.occurrences _ _ _ next fair (t,r) run

private theorem decided (g : graph.Graph) (i : graph.Instance) :
    ∀ it s c, Seated g s → Returns (fun p => Seated g p.1)
      (inputs.Facts.detect_loop it s i c) := by
  apply inputs.Facts.detect_loop.fixpoint_induct i
    (motive := fun loop => ∀ it s c, Seated g s → Returns (fun p => Seated g p.1) (loop it s c))
  · frame_admissible
  intro loop ih it s c h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some v =>
    simp only [uncurry_apply_pair] at run
    split at run
    · exact ih _ _ _ h _ run
    split at run
    · obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run <;> exact ih _ _ _ (h.exclude step) _ run
    exact ih _ _ _ h _ run

private theorem Lodged.detect {s i c u d} (h : Lodged g f) (reads : Reads g) (seat : Seated g s)
    (run : inputs.Facts.detect f g s i c = .ok (t,u,d)) : Lodged g t ∧ Seated g u := by
  unfold inputs.Facts.detect at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact ⟨h,seat⟩
  obtain ⟨_,votes,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,exclude,run⟩ := returned run
  obtain ⟨open_names,_,run⟩ := returned run
  obtain ⟨xs,choose,run⟩ := returned run
  obtain ⟨done,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,write,run⟩ := returned run
  obtain ⟨⟨_,y⟩,changed,run⟩ := returned run
  have old : x = y := by
    split at changed
    · exact (Prod.mk.inj (Result.ok_injective changed)).2
    obtain ⟨_,_,changed⟩ := returned changed
    exact (Prod.mk.inj (Result.ok_injective changed)).2
  subst y
  obtain ⟨free,_,run⟩ := returned run
  obtain ⟨_,publish,run⟩ := returned run
  cases Result.ok_injective run
  have next := h.write write
    {x with inputs := xs, undecided := open_names, complete := done, has_input := ¬free}
    ⟨(h.kept x (SourceScheduledRewriting.edited_at write).1).1,
      named_chosen (named_votes reads votes) choose⟩
  exact ⟨next,(decided g i _ s c seat _ exclude).publish next publish⟩

/-- Writing an endpoint keeps every stored handle. -/
theorem Lodged.endpoint {i n e} (h : Lodged g f)
    (run : queries.Facts.set_endpoint f g i n e = .ok t) : Lodged g t := by
  unfold queries.Facts.set_endpoint at run
  obtain ⟨⟨x,_⟩,step,run⟩ := returned run
  have held : Lodged g x := by
    cases e <;> try (cases Result.ok_injective step; exact h)
    obtain ⟨_,check,step⟩ := returned step
    cases Result.ok_injective step
    split at check
    · obtain ⟨_,_,check⟩ := returned check
      obtain ⟨⟨_,_⟩,write,check⟩ := returned check
      cases Result.ok_injective check
      exact h.edit write _
    cases Result.ok_injective check
    exact h
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact held.edit write _

set_option maxHeartbeats 1400000 in
private theorem Lodged.transport {i b c r} (h : Lodged g f)
    (run : queries.Facts.transport f g i b c = .ok (t,r)) : Lodged g t := by
  rw [queries.Facts.transport] at run
  obtain ⟨x,_,run⟩ := returned run
  cases eq : x.row <;> simp only [eq] at run
  case none => cases Result.ok_injective run; exact h
  case some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨x,_⟩,extent,run⟩ := returned run
    have hx : Lodged g x := by
      split at extent
      · obtain ⟨⟨_,_⟩,_,extent⟩ := returned extent
        obtain ⟨_,_,extent⟩ := returned extent
        split at extent
        · cases Result.ok_injective extent; exact h
        obtain ⟨⟨_,_⟩,write,extent⟩ := returned extent
        cases Result.ok_injective extent
        exact h.edit write _
      cases Result.ok_injective extent; exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨y,_⟩,link,run⟩ := returned run
    have hy : Lodged g y := by
      split at link
      · obtain ⟨_,_,link⟩ := returned link
        obtain ⟨_,_,link⟩ := returned link
        split at link
        · cases Result.ok_injective link; exact hx
        obtain ⟨⟨_,_⟩,write,link⟩ := returned link
        cases Result.ok_injective link
        exact hx.edit write _
      cases Result.ok_injective link; exact hx
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨w,_⟩,last,run⟩ := returned run
    have hz : Lodged g w := by
      split at last
      · obtain ⟨⟨_,_⟩,_,last⟩ := returned last
        obtain ⟨_,_,last⟩ := returned last
        split at last
        · cases Result.ok_injective last; exact hy
        obtain ⟨_,write,last⟩ := returned last
        cases Result.ok_injective last
        exact hy.endpoint write
      cases Result.ok_injective last; exact hy
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact hz
      obtain ⟨⟨_,_⟩,write,run⟩ := returned run
      cases Result.ok_injective run
      exact hz.edit write _
    cases Result.ok_injective run; exact hz

private theorem row {s i n c b r} (h : Lodged g f)
    (run : opens.Facts.direct_row f g s i n c = .ok (r,t,b)) : Lodged g t := by
  rw [opens.Facts.direct_row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨e,_,run⟩ := returned run
  cases eq : e.term <;> simp only [eq] at run <;> try (cases Result.ok_injective run; exact h)
  · obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none =>
      obtain ⟨⟨pending,_⟩,_,run⟩ := returned run
      cases pending
      case true => cases Result.ok_injective run; exact h
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases Result.ok_injective run
      exact h
    | some d =>
      cases d with
      | Parameter => cases Result.ok_injective run; exact h
      | Property =>
        dsimp only at run
        split at run
        · cases Result.ok_injective run; exact h
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,target,run⟩ := returned run
        obtain ⟨⟨_,_⟩,wait,run⟩ := returned run
        cases Result.ok_injective run
        exact (h.edit target _).edit wait _
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,target,run⟩ := returned run
    obtain ⟨⟨_,_⟩,wait,run⟩ := returned run
    cases Result.ok_injective run
    exact (h.edit target _).edit wait _

private theorem Lodged.direct {s i c b} (h : Lodged g f)
    (run : opens.Facts.direct_namespace f g s i c = .ok (t,b)) : Lodged g t := by
  rw [opens.Facts.direct_namespace] at run
  obtain ⟨x,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  cases eq : x.row <;> simp only [eq] at run
  case none => cases Result.ok_injective run; exact h
  case some =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨x,_,_⟩,get,run⟩ := returned run
    have current : Lodged g x := by
      split at get
      · cases Result.ok_injective get; exact h
      split at get
      · cases Result.ok_injective get; exact h
      split at get
      · obtain ⟨_,_,get⟩ := returned get
        split at get
        · obtain ⟨⟨_,_,_⟩,look,get⟩ := returned get
          cases Result.ok_injective get
          exact row h look
        cases Result.ok_injective get; exact h
      cases Result.ok_injective get; exact h
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact current
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨y,step,run⟩ := returned run
    have held : Lodged g y := by
      split at step
      · obtain ⟨_,_,step⟩ := returned step
        obtain ⟨_,_,step⟩ := returned step
        obtain ⟨⟨_,_⟩,write,step⟩ := returned step
        cases Result.ok_injective step
        exact current.edit write _
      cases Result.ok_injective step; exact current
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact held.edit write _

/-- The three layers between two visits. -/
structure Layered (g : graph.Graph) (l : Layers) (f : «structure».Facts) : Prop where
  raw : Lodged g l.raw
  lower : Lodged g l.lower
  here : Lodged g f

set_option maxHeartbeats 1500000 in
/-- One visit keeps every stored handle of all three layers. -/
private theorem stepped {l k : Layers} {s u : scope.Scopes} {i : graph.Instance}
    {c d : Changes} (h : Layered g l f) (reads : Reads g) (seat : Seated g s) (fair : Fair g c)
    (run : Layers.step l g s f i c = .ok (k,u,t,d)) : Layered g k t ∧ Seated g u := by
  rw [Layers.step] at run
  obtain ⟨own,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r1,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r2,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l1,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l2,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r3,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r4,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,r6,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l3,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l4,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l6,run⟩ := returned run
  obtain ⟨⟨_,_⟩,l7,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f1,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f2,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f3,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,f4,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,f6,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨raw,lower,formation⟩ := h
  obtain ⟨a,fa⟩ := ((raw.edit r1 _).edit r2 _).project fair seat.levels r3
  have fa := ((fa.same (providers_log r4)).same (transport_log r5)).same (direct_log r6)
  obtain ⟨b,fb⟩ := (((lower.edit l1 _).edit l2 _).edit l3 _).project fa seat.levels l4
  have fb := ((fb.same (providers_log l5)).same (transport_log l6)).same (direct_log l7)
  obtain ⟨e,_⟩ := (formation.edit f1 _).project fb seat.levels f2
  obtain ⟨e,seat⟩ := (e.providers f3).detect reads seat f4
  exact ⟨⟨((a.providers r4).transport r5).direct r6,((b.providers l5).transport l6).direct l7,
    (e.transport f5).direct f6⟩,seat⟩

private theorem queued (g : graph.Graph) (reads : Reads g) :
    ∀ s q l x m, Layered g l x → Seated g s →
      Returns (fun p => Layered g p.2.2.1 p.2.2.2.1 ∧ Seated g p.2.1)
        (Queue.process_loop s q g l x m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l x m, Layered g l x → Seated g s →
      Returns (fun p => Layered g p.2.2.1 p.2.2.2.1 ∧ Seated g p.2.1) (loop s q l x m))
  · frame_admissible
  intro loop ih s q l x m h seat p run
  dsimp only at run
  obtain ⟨⟨o,q1⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨h,seat⟩
  | some i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,m1⟩,_,run⟩ := returned run
    cases b with
    | false => cases Result.ok_injective run; exact ⟨h,seat⟩
    | true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,new,run⟩ := returned run
      obtain ⟨⟨l1,s1,f1,d1⟩,step,run⟩ := returned run
      obtain ⟨here,next⟩ := stepped h reads seat (fair_new new) step
      obtain ⟨⟨kept,m2⟩,_,run⟩ := returned run
      cases kept with
      | false => cases Result.ok_injective run; exact ⟨here,next⟩
      | true =>
        obtain ⟨⟨q2,m3⟩,_,run⟩ := returned run
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          exact ih _ _ _ _ _ here next p run
        · exact ih _ _ _ _ _ here next p run

/-- A whole run of the queue. -/
theorem processed {q w : Queue} {s u : scope.Scopes} {l k : Layers} {m c : budget.Meter}
    (h : Layered g l f) (reads : Reads g) (seat : Seated g s)
    (run : Queue.process q g s l f m = .ok (w,u,k,t,c)) : Layered g k t ∧ Seated g u :=
  queued g reads s q l f m h seat (w,u,k,t,c) run

private theorem visits (s : scope.Scopes) (repeated : Bool) :
    ∀ path x q marks mode, Lodged g x →
      Returns (fun p => Lodged g p.1) (visit_loop1 path s x q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ path x q marks mode, Lodged g x →
      Returns (fun p => Lodged g p.1) (loop path x q marks mode))
  · frame_admissible
  intro loop ih path x q marks mode h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some item =>
    obtain ⟨id,member⟩ := item
    obtain ⟨_,_,run⟩ := returned run
    cases repeated with
    | false => exact ih j _ _ _ _ h _ run
    | true =>
      cases mode with
      | Target | Surface | Direct =>
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        exact ih j _ _ _ _ (h.edit write _) _ run
      | Receiver =>
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨y,step,run⟩ := returned run
        have held : Lodged g y := by
          split at step
          · obtain ⟨⟨_,_⟩,flag,step⟩ := returned step
            cases Result.ok_injective step
            exact (h.edit write _).edit flag _
          cases Result.ok_injective step
          exact h.edit write _
        obtain ⟨_,_,run⟩ := returned run
        exact ih j _ _ _ _ held _ run
      | DirectReceiver =>
        cases member with
        | false => exact ih j _ _ _ _ h _ run
        | true =>
          obtain ⟨⟨_,_⟩,write,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          exact ih j _ _ _ _ (h.edit write _) _ run

private theorem Lodged.visit {s q marks id mode u v} (h : Lodged g f)
    (run : solve.visit g s f q marks id mode = .ok (t,u,v)) : Lodged g t := by
  rw [solve.visit] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact visits s _ _ f q _ mode h (t,u,v) run

private theorem colours (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (mode : solve.Path) : ∀ it x q ms, Lodged g x → Returns (fun p => Lodged g p.1)
      (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it x q ms, Lodged g x →
      Returns (fun p => Lodged g p.1) (loop it x q ms))
  · frame_admissible
  intro loop ih it x q ms h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨flag,_,run⟩ := returned run
    cases flag with
    | false => exact ih j _ _ _ h _ run
    | true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
      exact ih j _ _ _ (h.visit step) _ run

/-- One cycle pass keeps the handles of its layer. -/
theorem cycled {s : scope.Scopes} {q w : Queue} {mode : solve.Path}
    (h : Lodged g f) (run : solve.cycles g s f q mode = .ok (t,w)) : Lodged g t := by
  rw [cycles] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact colours g _ _ _ _ _ _ _ _ _ _ _ _ _ mode _ _ _ _ h (t,w) run

private theorem marker_kept {x y : Summary} {i : graph.Instance}
    (run : Summary.keep_marker x i = .ok y) :
    y.detected = x.detected ∧ y.inputs = x.inputs := by
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

private theorem markers (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it l x q, Lodged g l.raw ∧ Lodged g l.lower ∧ Lodged g x →
      Returns (fun p => Lodged g p.1.raw ∧ Lodged g p.1.lower ∧ Lodged g p.2.1)
      (Layers.keep_markers_loop it l g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q) := by
  apply Layers.keep_markers_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it l x q, Lodged g l.raw ∧ Lodged g l.lower ∧ Lodged g x →
      Returns (fun p => Lodged g p.1.raw ∧ Lodged g p.1.lower ∧ Lodged g p.2.1) (loop it l x q))
  · frame_admissible
  intro loop ih it l x q h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨flag,_,run⟩ := returned run
    cases flag with
    | false => exact ih j l x q h _ run
    | true =>
      obtain ⟨⟨_,_⟩,one,run⟩ := returned run
      obtain ⟨_,first,run⟩ := returned run
      obtain ⟨⟨_,_⟩,two,run⟩ := returned run
      obtain ⟨_,second,run⟩ := returned run
      obtain ⟨⟨_,_⟩,three,run⟩ := returned run
      obtain ⟨_,third,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact ih j _ _ _ ⟨h.1.edit one _ (marker_kept first),h.2.1.edit two _ (marker_kept second),
        h.2.2.edit three _ (marker_kept third)⟩ _ run

/-- The pass over unresolved markers keeps the handles of every layer. -/
theorem marked_layers {s : scope.Scopes} {q w : Queue} {l k : Layers}
    (h : Lodged g l.raw ∧ Lodged g l.lower ∧ Lodged g f)
    (run : Layers.keep_markers l g s f q = .ok (k,t,w)) :
    Lodged g k.raw ∧ Lodged g k.lower ∧ Lodged g t := by
  rw [Layers.keep_markers] at run
  obtain ⟨_,_,run⟩ := returned run
  exact markers g _ _ _ _ _ _ _ _ _ _ _ _ _ _ l f q h (k,t,w) run

end RustM4.Configured.SourceLocating

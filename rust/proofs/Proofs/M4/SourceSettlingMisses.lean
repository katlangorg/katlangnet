import Proofs.M4.SourceSettlingFacts
import Proofs.M4.SourceScheduledRewritingRounds

/-! The miss of a summary names a body. Only the search for a direct namespace
writes one, either its own body or the miss of its target. All other steps of
the solver keep the misses of each layer. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)
open SourceScheduledSettlement (Within)

/-- Each body has a summary, and a miss names a body. -/
def Traced (g : graph.Graph) (f : «structure».Facts) : Prop :=
  f.summaries.val.length = g.bodies.val.length ∧ ∀ x ∈ f.summaries.val, Within g x.direct_miss

variable {g : graph.Graph} {f t : «structure».Facts}

private theorem Traced.low {i : graph.Instance} {x back} (h : Traced g f)
    (run : Facts.edit f i = .ok (x,back)) : i.val < g.bodies.val.length := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  cases read : f.summaries.val[i.val]? with
  | none => simp [Facts.edit,lift,alloc.vec.Vec.deref_mut,get,read] at run
  | some _ => exact h.1 ▸ (List.getElem?_eq_some_iff.mp read).choose

private theorem Traced.write {i : graph.Instance} {x back} (h : Traced g f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary) (fine : Within g v.direct_miss) :
    Traced g (back v) := by
  rw [(SourceScheduledRewriting.edited_at run).2]
  refine ⟨?_,fun y hit => ?_⟩
  · change (RustM3.write f.summaries i v).val.length = _
    rw [RustM3.write_val,List.length_set]
    exact h.1
  change y ∈ (RustM3.write f.summaries i v).val at hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact h.2 y hit
  · exact fine

theorem Traced.edit {i : graph.Instance} {x back} (h : Traced g f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary)
    (same : v.direct_miss = x.direct_miss := by exact rfl) : Traced g (back v) :=
  h.write run v (by
    rw [same]
    exact h.2 x (SourceScheduledRewriting.edited_at run).1)

private theorem Traced.references (h : Traced g f) (step : References f t) : Traced g t := by
  rw [show t = _ from step]
  exact h

theorem Traced.refer {i x back} (h : Traced g f) (run : Facts.at f i = .ok (x,back))
    (v : Reference) : Traced g (back v) :=
  h.references (References.write (show References f f from rfl) run v)

private theorem scan (g : graph.Graph) (s : scope.Scopes) (owner : graph.Instance) :
    ∀ it x c ps seen closed, Traced g x →
      Returns (fun p => Traced g p.1) (opens.Facts.providers_loop it x g s owner c ps seen closed)
          := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c ps seen closed, Traced g x →
      Returns (fun p => Traced g p.1) (loop it x c ps seen closed))
  · frame_admissible
  intro loop ih it x c ps seen closed h out run
  dsimp only at run
  obtain ⟨⟨node,next⟩,_,run⟩ := returned run
  cases node
  · cases Result.ok_injective run
    exact h
  obtain ⟨⟨answer,y,_⟩,target,run⟩ := returned run
  have recorded := h.references (path_record target)
  cases answer <;> try exact ih next y _ _ _ _ recorded out run
  obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
  cases fresh
  · exact ih next y _ _ _ _ recorded out run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,keys⟩,_,run⟩ := returned run
  exact ih next {y with offers := {y.offers with provided := keys}} _ _ _ _ recorded out run

private theorem Traced.providers {s i c d} (h : Traced g f)
    (run : opens.Facts.providers f g s i c = .ok (t,d)) : Traced g t := by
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
  have scanned : Traced g x := scan g s i _ f c _ _ _ h (x,id,c',ps,closed) looped
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact scanned.edit write _

private theorem answers :
    ∀ x c i, Traced g x → Returns (fun p => Traced g p.1) (opens.Facts.keep_loop x c i) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ x c i, Traced g x → Returns (fun p => Traced g p.1) (loop x c i))
  · frame_admissible
  intro loop ih x c i h p run
  dsimp only at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some _ =>
    obtain ⟨⟨_,k⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact ih {x with offers := {x.offers with answers := k}} _ _ h _ run

private theorem Traced.keep {c r} (h : Traced g f)
    (run : opens.Facts.keep f c = .ok (t,r)) : Traced g t := by
  rw [opens.Facts.keep] at run
  obtain ⟨⟨x,b,v,i,j,w,k,l⟩,step,run⟩ := returned run
  have held : Traced g x := answers f c _ h (x,b,v,i,j,w,k,l) step
  change (if (l != 0#usize) = true then Result.ok (x,_) else Result.ok (x,_)) =
    Result.ok (t,r) at run
  split at run <;> cases Result.ok_injective run <;> exact held

set_option maxHeartbeats 2400000 in
private theorem recorded (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance) :
    ∀ it x c, Traced g x → Returns (fun p => Traced g p.1) (queries.Facts.reads_loop it x g s i c)
        := by
  apply queries.Facts.reads_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it x c, Traced g x → Returns (fun p => Traced g p.1) (loop it x c))
  · frame_admissible
  intro loop ih it x c h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨e,_,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;> try exact ih j x c h p run
    all_goals
      obtain ⟨site,_,run⟩ := returned run
      cases site with
      | none => exact ih j x c h p run
      | some _ =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨r,_⟩,_,run⟩ := returned run
        obtain ⟨⟨y,_,_,_⟩,chosen,run⟩ := returned run
        have same : x = y := by
          cases r <;> try exact (Prod.mk.inj (Result.ok_injective chosen)).1
          obtain ⟨_,_,chosen⟩ := returned chosen
          exact (Prod.mk.inj (Result.ok_injective chosen)).1
        subst y
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨⟨_,_⟩,keep,run⟩ := returned run
        exact ih j _ _ ((h.refer write _).keep keep) p run

private theorem Traced.reads {s i c r} (h : Traced g f)
    (run : queries.Facts.reads f g s i c = .ok (t,r)) : Traced g t := by
  rw [queries.Facts.reads] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact recorded g s i _ _ _ h (t,r) run

set_option maxHeartbeats 1500000 in
private theorem Traced.expression {s n c r} (h : Traced g f)
    (run : queries.Facts.expression f g s n c = .ok (t,r)) : Traced g t := by
  rw [queries.Facts.expression] at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨⟨y,_,_⟩,step,run⟩ := returned run
  have held : Traced g y := by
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
        exact h.refer write _
      simp only [ite_eq_right selected] at step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      cases Result.ok_injective step
      exact h.refer write _
  obtain ⟨⟨_,_⟩,receiver,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,written,run⟩ := returned run
  cases Result.ok_injective run
  exact (held.refer receiver _).refer written _

private theorem nodes (g : graph.Graph) (s : scope.Scopes) (ns : alloc.vec.Vec graph.Node) :
    ∀ x c j, Traced g x →
      Returns (fun p => Traced g p.1) (queries.Facts.project_loop x g s c ns j) := by
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c j, Traced g x → Returns (fun p => Traced g p.1) (loop x c j))
  · frame_admissible
  intro loop ih x c j h p run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih _ _ _ h _ run
    | some n =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ _ (h.expression step) _ run
  cases Result.ok_injective run
  exact h

private theorem Traced.project {s i c r} (h : Traced g f)
    (run : queries.Facts.project f g s i c = .ok (t,r)) : Traced g t := by
  rw [queries.Facts.project] at run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨l,_,run⟩ := returned run
  exact nodes g s l.occurrences _ _ _ (h.reads read) (t,r) run

private theorem Traced.detect {s i c u d} (h : Traced g f)
    (run : inputs.Facts.detect f g s i c = .ok (t,u,d)) : Traced g t := by
  unfold inputs.Facts.detect at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,write,run⟩ := returned run
  obtain ⟨⟨_,y⟩,changed,run⟩ := returned run
  have old : x = y := by
    split at changed
    · exact (Prod.mk.inj (Result.ok_injective changed)).2
    obtain ⟨_,_,changed⟩ := returned changed
    exact (Prod.mk.inj (Result.ok_injective changed)).2
  subst y
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact h.edit write _

private theorem Traced.endpoint {i n e} (h : Traced g f)
    (run : queries.Facts.set_endpoint f g i n e = .ok t) : Traced g t := by
  unfold queries.Facts.set_endpoint at run
  obtain ⟨⟨x,_⟩,step,run⟩ := returned run
  have held : Traced g x := by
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
private theorem Traced.transport {i b c r} (h : Traced g f)
    (run : queries.Facts.transport f g i b c = .ok (t,r)) : Traced g t := by
  rw [queries.Facts.transport] at run
  obtain ⟨x,_,run⟩ := returned run
  cases eq : x.row <;> simp only [eq] at run
  case none => cases Result.ok_injective run; exact h
  case some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨x,_⟩,extent,run⟩ := returned run
    have hx : Traced g x := by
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
    have hy : Traced g y := by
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
    have hz : Traced g w := by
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

private theorem row {s i n c b r} (h : Traced g f)
    (run : opens.Facts.direct_row f g s i n c = .ok (r,t,b)) : Traced g t := by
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

private theorem Traced.direct {s i c b} (h : Traced g f)
    (run : opens.Facts.direct_namespace f g s i c = .ok (t,b)) : Traced g t := by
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
    have current : Traced g x := by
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
    have held : Traced g y := by
      split at step
      · obtain ⟨w,_,step⟩ := returned step
        obtain ⟨last,found,step⟩ := returned step
        obtain ⟨⟨_,_⟩,write,step⟩ := returned step
        cases Result.ok_injective step
        refine current.write write _ ?_
        have own := current.low write
        cases target : w.direct_target <;> simp only [target] at found
        · cases Result.ok_injective found
          exact own
        · obtain ⟨y,read,found⟩ := returned found
          have known := current.2 y (SourceScheduledRewriting.summary_mem read)
          cases miss : y.direct_miss <;> simp only [miss] at found <;>
            cases Result.ok_injective found
          · exact own
          · rw [miss] at known
            exact known
      cases Result.ok_injective step; exact current
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact held.edit write _

/-- The three layers between two visits. -/
structure Calm (g : graph.Graph) (l : Layers) (f : «structure».Facts) : Prop where
  raw : Traced g l.raw
  lower : Traced g l.lower
  here : Traced g f

set_option maxHeartbeats 1500000 in
/-- One visit keeps the misses of all three layers. -/
private theorem stepped {l k : Layers} {s u : scope.Scopes} {i : graph.Instance}
    {c d : Changes} (h : Calm g l f) (run : Layers.step l g s f i c = .ok (k,u,t,d)) :
    Calm g k t := by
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
  exact ⟨((((((raw.edit r1 _).edit r2 _).project r3).providers r4).transport r5).direct r6),
    (((((((lower.edit l1 _).edit l2 _).edit l3 _).project l4).providers l5).transport l6).direct
        l7),
    (((((formation.edit f1 _).project f2).providers f3).detect f4).transport f5).direct f6⟩

private theorem queued (g : graph.Graph) : ∀ s q l x m, Calm g l x →
    Returns (fun p => Calm g p.2.2.1 p.2.2.2.1) (Queue.process_loop s q g l x m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l x m, Calm g l x →
      Returns (fun p => Calm g p.2.2.1 p.2.2.2.1) (loop s q l x m))
  · frame_admissible
  intro loop ih s q l x m h p run
  dsimp only at run
  obtain ⟨⟨o,q1⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,m1⟩,_,run⟩ := returned run
    cases b with
    | false => cases Result.ok_injective run; exact h
    | true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨l1,s1,f1,d1⟩,step,run⟩ := returned run
      have here := stepped h step
      obtain ⟨⟨kept,m2⟩,_,run⟩ := returned run
      cases kept with
      | false => cases Result.ok_injective run; exact here
      | true =>
        obtain ⟨⟨q2,m3⟩,_,run⟩ := returned run
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          exact ih _ _ _ _ _ here p run
        · exact ih _ _ _ _ _ here p run

/-- A whole run of the queue. -/
private theorem processed {q w : Queue} {s u : scope.Scopes} {l k : Layers} {m c : budget.Meter}
    (h : Calm g l f) (run : Queue.process q g s l f m = .ok (w,u,k,t,c)) : Calm g k t :=
  queued g s q l f m h (w,u,k,t,c) run

private theorem visits (s : scope.Scopes) (repeated : Bool) :
    ∀ path x q marks mode, Traced g x →
      Returns (fun p => Traced g p.1) (visit_loop1 path s x q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ path x q marks mode, Traced g x →
      Returns (fun p => Traced g p.1) (loop path x q marks mode))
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
        have held : Traced g y := by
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

private theorem Traced.visit {s q marks id mode u v} (h : Traced g f)
    (run : solve.visit g s f q marks id mode = .ok (t,u,v)) : Traced g t := by
  rw [solve.visit] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact visits s _ _ f q _ mode h (t,u,v) run

private theorem colours (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (mode : solve.Path) : ∀ it x q ms, Traced g x → Returns (fun p => Traced g p.1)
      (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it x q ms, Traced g x →
      Returns (fun p => Traced g p.1) (loop it x q ms))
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

/-- One cycle pass keeps the misses of its layer. -/
private theorem cycled {s : scope.Scopes} {q w : Queue} {mode : solve.Path}
    (h : Traced g f) (run : solve.cycles g s f q mode = .ok (t,w)) : Traced g t := by
  rw [cycles] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact colours g _ _ _ _ _ _ _ _ _ _ _ _ _ mode _ _ _ _ h (t,w) run

/-- A held marker leaves the miss of a summary. -/
theorem marker_kept {x y : Summary} {i : graph.Instance}
    (run : Summary.keep_marker x i = .ok y) : y.direct_miss = x.direct_miss := by
  cases Result.ok_injective run
  rfl

private theorem markers (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it l x q, Traced g l.raw ∧ Traced g l.lower ∧ Traced g x →
      Returns (fun p => Traced g p.1.raw ∧ Traced g p.1.lower ∧ Traced g p.2.1)
      (Layers.keep_markers_loop it l g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q) := by
  apply Layers.keep_markers_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it l x q, Traced g l.raw ∧ Traced g l.lower ∧ Traced g x →
      Returns (fun p => Traced g p.1.raw ∧ Traced g p.1.lower ∧ Traced g p.2.1) (loop it l x q))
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

/-- The pass over unresolved markers keeps the misses of every layer. -/
theorem marked {s : scope.Scopes} {q w : Queue} {l k : Layers}
    (h : Traced g l.raw ∧ Traced g l.lower ∧ Traced g f)
    (run : Layers.keep_markers l g s f q = .ok (k,t,w)) :
    Traced g k.raw ∧ Traced g k.lower ∧ Traced g t := by
  rw [Layers.keep_markers] at run
  obtain ⟨_,_,run⟩ := returned run
  exact markers g _ _ _ _ _ _ _ _ _ _ _ _ _ _ l f q h (k,t,w) run

private theorem last_targets (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x c, Traced g x → Returns (fun p => Traced g p.1)
      (project_final_loop0_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x c, Traced g x → Returns (fun p => Traced g p.1) (loop it x c))
  · frame_admissible
  intro loop ih it x c h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨⟨_,_,_⟩,target,run⟩ := returned run
    exact ih j _ _ (h.references (path_record target)) _ run

private theorem last_bodies (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x m, Traced g x → Returns (fun p => Traced g p.1)
      (project_final_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m) := by
  apply project_final_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x m, Traced g x → Returns (fun p => Traced g p.1) (loop it x m))
  · frame_admissible
  intro loop ih it x m h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
    cases paid with
    | false => cases Result.ok_injective run; exact h
    | true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,project,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,targets,run⟩ := returned run
      have next := last_targets g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h.project project) _ targets
      obtain ⟨⟨kept,_⟩,_,run⟩ := returned run
      cases kept with
      | false => cases Result.ok_injective run; exact next
      | true => exact ih j _ _ next _ run

private theorem recovered (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Traced g x → Returns (Traced g)
      (deferred.Facts.recover_opened_loop it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Traced g x → Returns (Traced g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih j x h _ run
    obtain ⟨y,_,run⟩ := returned run
    split at run
    · exact ih j x h _ run
    split at run
    case isFalse => exact ih j x h _ run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case isFalse => exact ih j x h _ run
    cases row : y.row <;> simp only [row] at run
    case none => exact ih j x h _ run
    case some =>
      obtain ⟨r,_,run⟩ := returned run
      cases found : r.resolution <;> simp only [found] at run <;> try exact ih j x h _ run
      split at run
      · exact ih j x h _ run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,known⟩,_,run⟩ := returned run
      cases known with
      | false => exact ih j x h _ run
      | true =>
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨_,ends,run⟩ := returned run
        exact ih j _ ((h.edit write _).endpoint ends) _ run

/-- The end of the solver keeps the misses of its facts. -/
theorem finished {s u : scope.Scopes} {m c : budget.Meter} (h : Traced g f)
    (run : finish g s f m = .ok (u,t,c)) : Traced g t := by
  unfold solve.finish at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,last,run⟩ := returned run
  have held : Traced g x := by
    rw [project_final] at last
    obtain ⟨_,_,last⟩ := returned last
    exact last_bodies g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ last
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    exact held
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact held
    · obtain ⟨_,back,run⟩ := returned run
      cases Result.ok_injective run
      rw [deferred.Facts.recover_opened] at back
      obtain ⟨_,_,back⟩ := returned back
      have last := recovered g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held _ back
      exact last
  · cases Result.ok_injective run
    exact held


private theorem alike {g : graph.Graph} {f t : «structure».Facts}
    (h : SourceScheduledResolution.Native.Alike f t) (s : Traced g f) : Traced g t := by
  unfold Traced
  rw [h.2]
  exact s

private theorem last {g : graph.Graph} {s : scope.Scopes} {l : Layers} {f : «structure».Facts}
    {q : Queue} (h : Calm g l f) (m : budget.Meter) :
    Returns (fun p : «structure».Facts × Layers × budget.Meter × Queue =>
        Calm g p.2.1 p.1) (do
        let c := core.option.Option.is_none m.failure
        let (f8,l8,q8) ← if c = true then do
            let (l9,f9,q9) ← Layers.keep_markers l g s f q
            .ok (f9,l9,q9)
          else .ok (f,l,q)
        .ok (f8,l8,m,q8)) := by
  intro p run
  obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
  cases Result.ok_injective run
  split at step
  · obtain ⟨⟨_,_,_⟩,mark,step⟩ := returned step
    cases Result.ok_injective step
    obtain ⟨one,two,three⟩ := marked ⟨h.raw,h.lower,h.here⟩ mark
    exact ⟨one,two,three⟩
  cases Result.ok_injective step
  exact h

private theorem marks {g : graph.Graph} {s : scope.Scopes} {l : Layers} {f : «structure».Facts}
    {q : Queue} (h : Calm g l f) (go : Bool) (m : budget.Meter) :
    Returns (fun p : «structure».Facts × Layers × budget.Meter × Queue =>
        Calm g p.2.1 p.1) (if go = true then do
        let c := core.option.Option.is_none m.failure
        let (f8,l8,q8) ← if c = true then do
            let (l9,f9,q9) ← Layers.keep_markers l g s f q
            .ok (f9,l9,q9)
          else .ok (f,l,q)
        .ok (f8,l8,m,q8)
      else .ok (f,l,m,q)) := by
  intro p run
  split at run
  · exact last h m p run
  cases Result.ok_injective run
  exact h

set_option maxHeartbeats 3000000 in
/-- Every result of the loop keeps the misses of its start. -/
theorem looped (g : graph.Graph) (count : Usize) : ∀ s x l m q, Calm g l x →
    Returns (fun p => Calm g p.2.2.1 p.2.1) (run_loop0 g s x l m count q) := by
  apply run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s x l m q, Calm g l x →
      Returns (fun p => Calm g p.2.2.1 p.2.1) (loop s x l m q))
  · frame_admissible
  intro loop ih s x l m q h p run
  dsimp only at run
  have leave : ∀ {s : scope.Scopes} {l : Layers} {x : «structure».Facts} {m : budget.Meter}
      {q : Queue} {p}, Calm g l x → (do
      let o ← alloc.vec.Vec.is_empty q.entries
      if o = true then .ok (s,x,l,m) else loop s x l m q) = .ok p →
      Calm g p.2.2.1 p.2.1 := by
    intro s l x m q p h run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact h
    exact ih _ _ _ _ _ h _ run
  obtain ⟨⟨_,_,_,_,_⟩,first,run⟩ := returned run
  have h := processed h first
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  obtain ⟨⟨_,_⟩,c1,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c2,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c3,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c4,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c5,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c6,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c7,run⟩ := returned run
  obtain ⟨⟨_,_⟩,c8,run⟩ := returned run
  have raw := cycled (cycled (cycled h.raw c1) c2) c7
  have lower := cycled (cycled (cycled h.lower c3) c4) c8
  have here := cycled (cycled h.here c5) c6
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x1,x2,x3,_⟩,more,run⟩ := returned run
  have all : Traced g x2 ∧ Traced g x3 ∧ Traced g x1 := by
    split at more
    · obtain ⟨⟨_,_⟩,d1,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d2,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d3,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d4,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d5,more⟩ := returned more
      obtain ⟨⟨_,_⟩,d6,more⟩ := returned more
      cases Result.ok_injective more
      exact ⟨cycled (cycled raw d1) d4,cycled (cycled lower d2) d5,cycled (cycled here d3) d6⟩
    cases Result.ok_injective more
    exact ⟨raw,lower,here⟩
  clear raw lower here
  have calm : Calm g ⟨x2,x3⟩ x1 := ⟨all.1,all.2.1,all.2.2⟩
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · split at run
    · obtain ⟨⟨_,_,_⟩,o1,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,o2,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,o3,run⟩ := returned run
      have calm : Calm g ⟨_,_⟩ _ := ⟨alike (SourceScheduledResolution.Native.observed o1) all.1,
        alike (SourceScheduledResolution.Native.observed o2) all.2.1,
        alike (SourceScheduledResolution.Native.observed o3) all.2.2⟩
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
        exact leave (marks calm _ _ _ mark) run
      obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
      exact leave (last calm _ _ mark) run
    obtain ⟨⟨_,_,_⟩,mark,run⟩ := returned run
    cases Result.ok_injective mark
    exact leave calm run
  obtain ⟨⟨_,_,_,_⟩,mark,run⟩ := returned run
  cases Result.ok_injective mark
  exact leave calm run

end RustM4.Configured.SourceSettling

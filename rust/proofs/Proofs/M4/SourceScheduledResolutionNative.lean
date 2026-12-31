import Proofs.M4.QueueKeys
import Proofs.M4.RootQueue
import Proofs.M4.CycleKeys
import Proofs.M4.MarkerKeys
import Proofs.M4.SourceReachedSettlementClose
import Proofs.M4.SourceReachedSettlementVotes

/-! Only agreement excludes a name. A visit of the queue, a cycle pass and the
pass over unresolved markers never touch the table of excluded names, in any
of the three layers. They also never keep more names of a body in its summary
than the level of the body has reads. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)
open SourceScheduledSettlement (span)
open SourceReachedSettlement
open SourceReachedSettlement.Still (counted_votes counted_chosen counted_unknown)

namespace Native

/-- No summary keeps more names than its level has reads. -/
def Brief (z : scope.Scopes) (f : «structure».Facts) : Prop :=
  ∀ (i : graph.Instance) x, f.summaries.val[i.val]? = some x →
    x.inputs.val.length ≤ span z i ∧ x.undecided.val.length ≤ span z i

/-- The table of excluded names is the given one, and every summary is brief. -/
def Same (z : scope.Scopes) (a : prelude.Prelude) (f : «structure».Facts) : Prop :=
  f.prelude = a ∧ Brief z f

variable {z : scope.Scopes} {a b e : prelude.Prelude} {f t : «structure».Facts}

theorem Same.write {i : graph.Instance} {x back} (h : Same z a f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary)
    (few : v.inputs.val.length ≤ span z i ∧ v.undecided.val.length ≤ span z i) :
    Same z a (back v) := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  cases read : f.summaries.val[i.val]? with
  | none => simp [Facts.edit,lift,alloc.vec.Vec.deref_mut,get,read] at run
  | some _ =>
    simp only [Facts.edit,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
    cases Result.ok_injective run
    refine ⟨h.1,fun j y hit => ?_⟩
    change (RustM3.write f.summaries i v).val[j.val]? = some y at hit
    rw [RustM3.write_val,List.getElem?_set] at hit
    split at hit
    · next here =>
      have same : j = i := UScalar.eq_of_val_eq here.symm
      subst same
      split at hit
      · cases hit; exact few
      · simp at hit
    · exact h.2 j y hit

theorem Same.edit {i : graph.Instance} {x back} (h : Same z a f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary)
    (same : v.inputs = x.inputs ∧ v.undecided = x.undecided := by exact ⟨rfl,rfl⟩) :
    Same z a (back v) := by
  refine h.write run v ?_
  rw [same.1,same.2]
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  cases read : f.summaries.val[i.val]? with
  | none => simp [Facts.edit,lift,alloc.vec.Vec.deref_mut,get,read] at run
  | some _ =>
    simp only [Facts.edit,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
    cases Result.ok_injective run
    exact h.2 i _ read

private theorem Same.references (h : Same z a f) (step : References f t) : Same z a t := by
  rw [show t = _ from step]
  exact h

private theorem Same.refer {i x back} (h : Same z a f) (run : Facts.at f i = .ok (x,back))
    (v : Reference) : Same z a (back v) :=
  h.references (References.write (show References f f from rfl) run v)

private theorem scan (g : graph.Graph) (s : scope.Scopes) (owner : graph.Instance) :
    ∀ it x c ps seen closed, Same z a x →
      Returns (fun p => Same z a p.1) (opens.Facts.providers_loop it x g s owner c ps seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c ps seen closed, Same z a x →
      Returns (fun p => Same z a p.1) (loop it x c ps seen closed))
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

private theorem Same.providers {g s i c d} (h : Same z a f)
    (run : opens.Facts.providers f g s i c = .ok (t,d)) : Same z a t := by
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
  have scanned : Same z a x := scan g s i _ f c _ _ _ h (x,id,c',ps,closed) looped
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact scanned.edit write _

private theorem answers :
    ∀ x c i, Same z a x → Returns (fun p => Same z a p.1) (opens.Facts.keep_loop x c i) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ x c i, Same z a x → Returns (fun p => Same z a p.1) (loop x c i))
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

private theorem Same.keep {c r} (h : Same z a f)
    (run : opens.Facts.keep f c = .ok (t,r)) : Same z a t := by
  rw [opens.Facts.keep] at run
  obtain ⟨⟨x,b,v,i,j,w,k,l⟩,step,run⟩ := returned run
  have held : Same z a x := answers f c _ h (x,b,v,i,j,w,k,l) step
  change (if (l != 0#usize) = true then Result.ok (x,_) else Result.ok (x,_)) =
    Result.ok (t,r) at run
  split at run <;> cases Result.ok_injective run <;> exact held

set_option maxHeartbeats 2400000 in
private theorem recorded (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance) :
    ∀ it x c, Same z a x → Returns (fun p => Same z a p.1) (queries.Facts.reads_loop it x g s i c) := by
  apply queries.Facts.reads_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it x c, Same z a x → Returns (fun p => Same z a p.1) (loop it x c))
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

private theorem Same.reads {g s i c r} (h : Same z a f)
    (run : queries.Facts.reads f g s i c = .ok (t,r)) : Same z a t := by
  rw [queries.Facts.reads] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact recorded g s i _ _ _ h (t,r) run

set_option maxHeartbeats 1500000 in
private theorem Same.expression {g s n c r} (h : Same z a f)
    (run : queries.Facts.expression f g s n c = .ok (t,r)) : Same z a t := by
  rw [queries.Facts.expression] at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨⟨y,_,_⟩,step,run⟩ := returned run
  have held : Same z a y := by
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
    ∀ x c j, Same z a x →
      Returns (fun p => Same z a p.1) (queries.Facts.project_loop x g s c ns j) := by
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c j, Same z a x → Returns (fun p => Same z a p.1) (loop x c j))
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

private theorem Same.project {g s i c r} (h : Same z a f)
    (run : queries.Facts.project f g s i c = .ok (t,r)) : Same z a t := by
  rw [queries.Facts.project] at run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨l,_,run⟩ := returned run
  exact nodes g s l.occurrences _ _ _ (h.reads read) (t,r) run

private theorem Same.detect {g s i c u d} (h : Same z a f) (at_ : ∀ i, span s i = span z i)
    (run : inputs.Facts.detect f g s i c = .ok (t,u,d)) : Same z a t := by
  unfold inputs.Facts.detect at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact h
  obtain ⟨_,counted,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,open_,run⟩ := returned run
  obtain ⟨_,chosen,run⟩ := returned run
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
  have few := counted_votes counted
  rw [at_ i] at few
  exact h.write write _ ⟨(counted_chosen chosen).trans few.2,(counted_unknown open_).trans few.1⟩

private theorem Same.endpoint {g i n e} (h : Same z a f)
    (run : queries.Facts.set_endpoint f g i n e = .ok t) : Same z a t := by
  unfold queries.Facts.set_endpoint at run
  obtain ⟨⟨x,_⟩,step,run⟩ := returned run
  have held : Same z a x := by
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
private theorem Same.transport {g i b c r} (h : Same z a f)
    (run : queries.Facts.transport f g i b c = .ok (t,r)) : Same z a t := by
  rw [queries.Facts.transport] at run
  obtain ⟨x,_,run⟩ := returned run
  cases eq : x.row <;> simp only [eq] at run
  case none => cases Result.ok_injective run; exact h
  case some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨x,_⟩,extent,run⟩ := returned run
    have hx : Same z a x := by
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
    have hy : Same z a y := by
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
    have hz : Same z a w := by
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

private theorem row {g s i n c b r} (h : Same z a f)
    (run : opens.Facts.direct_row f g s i n c = .ok (r,t,b)) : Same z a t := by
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

private theorem Same.direct {g s i c b} (h : Same z a f)
    (run : opens.Facts.direct_namespace f g s i c = .ok (t,b)) : Same z a t := by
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
    have current : Same z a x := by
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
    have held : Same z a y := by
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
structure Calm (z : scope.Scopes) (a b e : prelude.Prelude) (s : scope.Scopes) (l : Layers)
    (f : «structure».Facts) : Prop where
  spans : ∀ i, span s i = span z i
  raw : Same z a l.raw
  lower : Same z b l.lower
  here : Same z e f

private theorem tracked {s u : scope.Scopes} (h : Tracks u s) (i : graph.Instance) :
    span u i = span s i := by
  have hit := congrArg (fun ls : List scope.Level => ls[i.val]?) h.levels
  simp only [List.getElem?_map] at hit
  unfold span
  cases one : u.levels.val[i.val]? <;> cases two : s.levels.val[i.val]? <;>
    simp only [one,two,Option.map_some,Option.map_none] at hit ⊢ <;> try cases hit
  have same := congrArg (fun l : scope.Level => l.occurrences.val.length) (Option.some.inj hit)
  exact same

set_option maxHeartbeats 1500000 in
/-- One visit leaves the table of excluded names in all three layers. -/
theorem stepped {g : graph.Graph} {l k : Layers} {s u : scope.Scopes} {i : graph.Instance}
    {c d : Changes} (h : Calm z a b e s l f) (run : Layers.step l g s f i c = .ok (k,u,t,d)) :
    Calm z a b e u k t := by
  have spans : ∀ i, span u i = span z i := fun i =>
    (tracked ((UpdateTrace.layer s g l s f _ c (.refl s) (k,u,t,d) run).tracks (.refl s)) i).trans (h.spans i)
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
  obtain ⟨at_,raw,lower,formation⟩ := h
  exact ⟨spans,((((((raw.edit r1 _).edit r2 _).project r3).providers r4).transport r5).direct r6),
    (((((((lower.edit l1 _).edit l2 _).edit l3 _).project l4).providers l5).transport l6).direct l7),
    (((((formation.edit f1 _).project f2).providers f3).detect at_ f4).transport f5).direct f6⟩

private theorem halted {m t : budget.Meter} {why : budget.Stop}
    (run : budget.Meter.stop m why = .ok t) : t.failure ≠ none := by
  obtain ⟨_,again,_,dead⟩ := SourceScheduledSettlement.finishes (Agreed.halt_runs m why)
  cases Result.ok_injective (again.symm.trans run)
  exact dead

private theorem allocated_clean {m t : budget.Meter} {b : Bool} {n : Usize}
    (run : budget.Meter.allocate m n = .ok (b,t)) (clean : t.failure = none) :
    m.failure = none := by
  rw [budget.Meter.allocate] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,step,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨_,rfl⟩ := last
  split at step
  · exact (halted step clean).elim
  obtain ⟨_,_,step⟩ := returned step
  cases Result.ok_injective step
  exact clean

private theorem read_clean {m t : budget.Meter} {b : Bool} {n : Usize}
    (run : budget.Meter.read m n = .ok (b,t)) (clean : t.failure = none) :
    m.failure = none := by
  rw [budget.Meter.read] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,step,run⟩ := returned run
  have last := Result.ok_injective run
  simp only [Prod.mk.injEq] at last
  obtain ⟨_,rfl⟩ := last
  split at step
  · exact (halted step clean).elim
  obtain ⟨_,_,step⟩ := returned step
  cases Result.ok_injective step
  exact clean

private theorem settled_clean {m t : budget.Meter} {b : Bool} {c : Changes}
    (run : Changes.settle c m = .ok (b,t)) (clean : t.failure = none) : m.failure = none := by
  rw [Changes.settle] at run
  obtain ⟨⟨ok_,u⟩,read,run⟩ := returned run
  cases ok_ with
  | false =>
    cases Result.ok_injective run
    exact read_clean read clean
  | true =>
    obtain ⟨_,_,run⟩ := returned run
    exact read_clean read (allocated_clean run clean)

private theorem subscribed_clean (s : scope.Scopes) (i : graph.Instance) :
    ∀ it q m, Returns (fun p => p.2.failure = none → m.failure = none)
      (Queue.subscribe_loop it q s i m) := by
  apply Queue.subscribe_loop.fixpoint_induct s i
    (motive := fun loop => ∀ it q m,
      Returns (fun p => p.2.failure = none → m.failure = none) (loop it q m))
  · frame_admissible
  intro loop ih it q m p run
  dsimp only at run
  obtain ⟨⟨o,next⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact id
  | some dep =>
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨seat,_,run⟩ := returned run
      cases seat with
      | none => exact ih _ _ _ _ run
      | some k =>
        obtain ⟨⟨b,_⟩,_,run⟩ := returned run
        cases b with
        | false => exact ih _ _ _ _ run
        | true =>
          obtain ⟨⟨_,_⟩,_,run⟩ := returned run
          obtain ⟨⟨slot,_⟩,_,run⟩ := returned run
          cases slot with
          | none => exact ih _ _ _ _ run
          | some _ =>
            obtain ⟨⟨paid,_⟩,pay,run⟩ := returned run
            cases paid with
            | false =>
              cases Result.ok_injective run
              exact allocated_clean pay
            | true =>
              obtain ⟨_,_,run⟩ := returned run
              exact fun clean => allocated_clean pay (ih _ _ _ _ run clean)
    · exact ih _ _ _ _ run

theorem spent_clean {m t : budget.Meter} {b : Bool} {n : Usize}
    (run : budget.Meter.spend m n = .ok (b,t)) : Agreed.Worked m t := by
  obtain ⟨⟨_,_⟩,again,more,_⟩ := SourceScheduledSettlement.finishes (Agreed.spend_runs m n)
  cases Result.ok_injective (again.symm.trans run)
  exact more

private theorem queued (g : graph.Graph) : ∀ s q l x m, Calm z a b e s l x →
    Returns (fun p => Calm z a b e p.2.1 p.2.2.1 p.2.2.2.1 ∧
      (p.2.2.2.2.failure = none → m.failure = none)) (Queue.process_loop s q g l x m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l x m, Calm z a b e s l x →
      Returns (fun p => Calm z a b e p.2.1 p.2.2.1 p.2.2.2.1 ∧
        (p.2.2.2.2.failure = none → m.failure = none)) (loop s q l x m))
  · frame_admissible
  intro loop ih s q l x m h p run
  dsimp only at run
  obtain ⟨⟨o,q1⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨h,id⟩
  | some i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,m1⟩,pay,run⟩ := returned run
    have one := (spent_clean pay).clean
    cases b with
    | false => cases Result.ok_injective run; exact ⟨h,one⟩
    | true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨l1,s1,f1,d1⟩,step,run⟩ := returned run
      have here := stepped h step
      obtain ⟨⟨kept,m2⟩,settle,run⟩ := returned run
      have two := settled_clean settle
      cases kept with
      | false =>
        cases Result.ok_injective run
        exact ⟨here,fun clean => one (two clean)⟩
      | true =>
        obtain ⟨⟨q2,m3⟩,wait,run⟩ := returned run
        have three : m3.failure = none → m2.failure = none := by
          rw [Queue.subscribe] at wait
          obtain ⟨_,_,wait⟩ := returned wait
          exact subscribed_clean s1 i _ _ _ _ wait
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          obtain ⟨last,d⟩ := ih _ _ _ _ _ here p run
          exact ⟨last,fun clean => one (two (three (d clean)))⟩
        · obtain ⟨last,d⟩ := ih _ _ _ _ _ here p run
          exact ⟨last,fun clean => one (two (three (d clean)))⟩

/-- A whole run of the queue leaves the excluded names of every layer, and it
never clears a failure of the meter. -/
theorem processed {g : graph.Graph} {q w : Queue} {s u : scope.Scopes} {l k : Layers}
    {m c : budget.Meter} (h : Calm z a b e s l f)
    (run : Queue.process q g s l f m = .ok (w,u,k,t,c)) :
    Calm z a b e u k t ∧ (c.failure = none → m.failure = none) :=
  queued g s q l f m h (w,u,k,t,c) run

private theorem visits (s : scope.Scopes) (repeated : Bool) :
    ∀ path x q marks mode, Same z a x →
      Returns (fun p => Same z a p.1) (visit_loop1 path s x q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ path x q marks mode, Same z a x →
      Returns (fun p => Same z a p.1) (loop path x q marks mode))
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
        have held : Same z a y := by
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

private theorem Same.visit {g s q marks id mode u v} (h : Same z a f)
    (run : solve.visit g s f q marks id mode = .ok (t,u,v)) : Same z a t := by
  rw [solve.visit] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact visits s _ _ f q _ mode h (t,u,v) run

private theorem colours (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (mode : solve.Path) : ∀ it x q ms, Same z a x → Returns (fun p => Same z a p.1)
      (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it x q ms, Same z a x →
      Returns (fun p => Same z a p.1) (loop it x q ms))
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

/-- One cycle pass leaves the excluded names of its layer. -/
theorem cycled {g : graph.Graph} {s : scope.Scopes} {q w : Queue} {mode : solve.Path}
    (h : Same z a f) (run : solve.cycles g s f q mode = .ok (t,w)) : Same z a t := by
  rw [cycles] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact colours g _ _ _ _ _ _ _ _ _ _ _ _ _ mode _ _ _ _ h (t,w) run

/-- A held marker leaves the names of a summary. -/
theorem marker_kept {x y : Summary} {i : graph.Instance}
    (run : Summary.keep_marker x i = .ok y) :
    y.inputs = x.inputs ∧ y.undecided = x.undecided := by
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

private theorem markers (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it l x q, Same z a l.raw ∧ Same z b l.lower ∧ Same z e x →
      Returns (fun p => Same z a p.1.raw ∧ Same z b p.1.lower ∧ Same z e p.2.1)
      (Layers.keep_markers_loop it l g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q) := by
  apply Layers.keep_markers_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it l x q, Same z a l.raw ∧ Same z b l.lower ∧ Same z e x →
      Returns (fun p => Same z a p.1.raw ∧ Same z b p.1.lower ∧ Same z e p.2.1) (loop it l x q))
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

/-- The pass over unresolved markers leaves the excluded names of every layer. -/
theorem marked {g : graph.Graph} {s : scope.Scopes} {q w : Queue} {l k : Layers}
    (h : Same z a l.raw ∧ Same z b l.lower ∧ Same z e f)
    (run : Layers.keep_markers l g s f q = .ok (k,t,w)) :
    Same z a k.raw ∧ Same z b k.lower ∧ Same z e t := by
  rw [Layers.keep_markers] at run
  obtain ⟨_,_,run⟩ := returned run
  exact markers g _ _ _ _ _ _ _ _ _ _ _ _ _ _ l f q h (k,t,w) run

private theorem last_targets (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x c, Same z a x → Returns (fun p => Same z a p.1)
      (project_final_loop0_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x c, Same z a x → Returns (fun p => Same z a p.1) (loop it x c))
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
    ∀ it x m, Same z a x → Returns (fun p => Same z a p.1)
      (project_final_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m) := by
  apply project_final_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x m, Same z a x → Returns (fun p => Same z a p.1) (loop it x m))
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
    ∀ it x, Same z a x → Returns (Same z a)
      (deferred.Facts.recover_opened_loop it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Same z a x → Returns (Same z a) (loop it x))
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

/-- The end of the solver leaves the excluded names of its facts, and it keeps
the bound on the names of every summary. -/
theorem finished {g : graph.Graph} {s u : scope.Scopes} {m c : budget.Meter} (h : Same z a f)
    (run : finish g s f m = .ok (u,t,c)) : Same z a t := by
  rw [finish] at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,last,run⟩ := returned run
  have held : Same z a x := by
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

end Native

end RustM4.Configured.SourceScheduledResolution

import Proofs.M4.SourceSheetMovesSpare

/-! The bind rules follow SourceRecordingLone, with different
invariants. A reference write must preserve its resolution unless
this level visited its address. Each new scope must keep excluding
all the addresses in P. -/

namespace RustM4.Sheet.SourceSheetMoves.Offsite

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Configured.SourceScheduledRewriting (edited_at)
open Configured.SourceAnswering (at_read)
open Configured.SourceSettling (Placed)
open Ownership.Settlement

variable {P : graph.Node → Prop} {g : graph.Graph} {s : scope.Scopes} {f x t : «structure».Facts}
  {α β γ : Type} {n : graph.Node} {c d : Changes} {i : graph.Instance}

/-- The facts inside a result. -/
private class Holds (α : Type) where
  holds : (graph.Node → Prop) → α → Prop

private instance : Holds «structure».Facts := ⟨Spare⟩
private instance : Holds Layers := ⟨fun P l => Spare P l.raw ∧ Spare P l.lower⟩
private instance (priority := low) {α : Type} : Holds α := ⟨fun _ _ => True⟩
private instance {α β : Type} [Holds α] [Holds β] : Holds (α × β) :=
  ⟨fun P x => Holds.holds P x.1 ∧ Holds.holds P x.2⟩

private abbrev Keeps [Holds α] (P : graph.Node → Prop) (m : Result α) : Prop :=
  Returns (Holds.holds P) m

private def Puts (P : graph.Node → Prop) (back : Summary → «structure».Facts) : Prop :=
  ∀ v, Spare P (back v)

private def Fits (P : graph.Node → Prop) (x : Reference) (back : Reference → «structure».Facts) : Prop :=
  ∀ v : Reference, v.resolution = x.resolution → Spare P (back v)

private theorem Puts.put {back : Summary → «structure».Facts} (h : Puts P back) {v : Summary} :
    Spare P (back v) := h v

private theorem Fits.put {x : Reference} {back : Reference → «structure».Facts}
    (h : Fits P x back) {v : Reference} (eq : v.resolution = x.resolution) :
    Spare P (back v) := h v eq

private theorem edit_then [Holds γ] {i : graph.Instance}
    {k : Summary → (Summary → «structure».Facts) → Result γ} (h : Spare P f)
    (next : ∀ x back, Puts P back → Keeps P (k x back)) :
    Keeps P (Aeneas.Std.bind (Facts.edit f i) (Aeneas.Std.uncurry k)) := by
  intro out run
  obtain ⟨⟨x,back⟩,edit,run⟩ := returned run
  obtain ⟨_,rfl⟩ := edited_at edit
  refine next x _ ?_ out run
  exact fun _ => h

private theorem at_then [Holds γ] {n : graph.Node}
    {k : Reference → (Reference → «structure».Facts) → Result γ} (h : Spare P f)
    (next : ∀ x back, Fits P x back → Keeps P (k x back)) :
    Keeps P (Aeneas.Std.bind (Facts.at f n) (Aeneas.Std.uncurry k)) := by
  intro out run
  obtain ⟨⟨x,back⟩,edit,run⟩ := returned run

  exact next x back (fun v eq => h.write edit v (fun _ => eq)) out run

private theorem pair_then [Holds α] [Holds β] [Holds γ] {m : Result (α × β)}
    {k : α → β → Result γ} (one : Keeps P m)
    (next : ∀ a b, Holds.holds P a → Holds.holds P b → Keeps P (k a b)) :
    Keeps P (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) := by
  intro out run
  obtain ⟨⟨a,b⟩,first,run⟩ := returned run
  exact next a b (one _ first).1 (one _ first).2 out run

private theorem then_ [Holds α] [Holds γ] {m : Result α} {k : α → Result γ} (one : Keeps P m)
    (next : ∀ a, Holds.holds P a → Keeps P (k a)) : Keeps P (Aeneas.Std.bind m k) := by
  intro out run
  obtain ⟨a,first,run⟩ := returned run
  exact next a (one _ first) out run

private theorem apart [Holds α] [Holds β] [Holds γ] {p : α × β} {k : α → β → Result γ}
    (one : Holds.holds P p)
    (next : ∀ a b, Holds.holds P a → Holds.holds P b → Keeps P (k a b)) :
    Keeps P (Aeneas.Std.uncurry k p) := next p.1 p.2 one.1 one.2

/-- A result without facts. -/
private class Free (α : Type) [Holds α] : Prop where
  all : ∀ (P : graph.Node → Prop) (a : α), Holds.holds P a

private instance {α : Type} : Free α := ⟨fun _ _ => trivial⟩
private instance {α β : Type} [Holds α] [Holds β] [Free α] [Free β] : Free (α × β) :=
  ⟨fun P a => ⟨Free.all P a.1,Free.all P a.2⟩⟩

private theorem free [Holds α] [Free α] {m : Result α} : Keeps P m := fun _ _ => Free.all P _

private theorem ended [Holds α] {a : α} (h : Holds.holds P a) : Keeps P (.ok a) := by
  intro out run
  cases Result.ok_injective run
  exact h

private theorem both [Holds α] [Holds β] {a : α} {b : β} (one : Holds.holds P a)
    (two : Holds.holds P b) : Holds.holds P (a,b) := ⟨one,two⟩

private theorem free_value [Holds α] [Free α] {a : α} : Holds.holds P a := Free.all P a

private theorem layers_raw {l : Layers} (h : Holds.holds P l) : Spare P l.raw := h.1

private theorem layers_lower {l : Layers} (h : Holds.holds P l) : Spare P l.lower := h.2

private theorem layers_value {x y : «structure».Facts} (one : Spare P x) (two : Spare P y) :
    Holds.holds P (⟨x,y⟩ : Layers) := ⟨one,two⟩

private theorem facts_value (h : Spare P f) : Holds.holds P f := h

/-- The invariants of one state or summary follow from a known one. -/
local macro "lone" : tactic => `(tactic| first
  | assumption
  | exact Puts.put (by assumption)
  | exact Fits.put (by assumption) rfl
  | exact layers_raw (by assumption)
  | exact layers_lower (by assumption))

/-- The invariants of a whole result. -/
local macro "lones" : tactic => `(tactic| repeat' first
  | exact free_value
  | (refine facts_value ?_; lone)
  | assumption
  | (refine layers_value ?_ ?_ <;> lone)
  | refine both ?_ ?_)

/-- The invariants that a call needs. -/
local macro "known" : tactic => `(tactic| focus first | lone | (lones; done))

/-- One known call, or the end of a function with such a call. -/
local macro "row" e:term : tactic => `(tactic| first
  | ((with_reducible refine pair_then ($e ?_) ?_); known; intro _ _ _ _)
  | ((with_reducible refine then_ ($e ?_) ?_); known; intro _ _)
  | ((with_reducible refine $e ?_); known))

/-- One step that no lemma about a call covers. -/
local macro "row_step" : tactic => `(tactic| first
  | ((with_reducible refine ended ?_); known)
  | ((with_reducible refine apart ?_ ?_); (first | assumption | exact free_value); intro _ _ _ _)
  | ((with_reducible refine edit_then ?_ ?_); known; intro _ _ _)
  | ((with_reducible refine at_then ?_ ?_); known; intro _ _ _)
  | ((with_reducible refine pair_then free ?_); intro _ _ _ _)
  | ((with_reducible refine then_ free ?_); intro _ _)
  | dsimp only
  | ((with_reducible refine pair_then ?_ ?_); rotate_left; intro _ _ _ _)
  | ((with_reducible refine then_ ?_ ?_); rotate_left; intro _ _)
  | split)

local syntax "rowed" "[" term,* "]" : tactic
local macro_rules
  | `(tactic| rowed []) => `(tactic| row_step)
  | `(tactic| rowed [$e]) => `(tactic| first | row $e | row_step)
  | `(tactic| rowed [$e,$es,*]) => `(tactic| first | row $e | rowed [$es,*])

/-- The walk through one function, with lemmas for its calls. -/
local macro "rows" "[" es:term,* "]" : tactic => `(tactic| repeat' rowed [$es,*])

private theorem target_rows (h : Spare P f) : Keeps P (opens.Facts.target f g s n c) := by
  rintro ⟨_,_,_⟩ run
  exact ⟨trivial,h.target run,trivial⟩

private theorem providers_loop_rows (g : graph.Graph) (s : scope.Scopes) (owner : graph.Instance) :
    ∀ it x c ps seen closed, Spare P x →
      Keeps P (opens.Facts.providers_loop it x g s owner c ps seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c ps seen closed, Spare P x →
      Keeps P (loop it x c ps seen closed))
  · frame_admissible
  intro loop ih it x c ps seen closed h
  dsimp only
  rows [target_rows, ih _ _ _ _ _ _]

private theorem providers_rows (h : Spare P f) : Keeps P (opens.Facts.providers f g s i c) := by
  unfold opens.Facts.providers
  rows [providers_loop_rows _ _ _ _ _ _ _ _ _]

private theorem keep_loop_rows : ∀ x c i, Spare P x → Keeps P (opens.Facts.keep_loop x c i) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ x c i, Spare P x → Keeps P (loop x c i))
  · frame_admissible
  intro loop ih x c i h
  dsimp only
  rows [ih _ _ _]

private theorem keep_rows (h : Spare P f) : Keeps P (opens.Facts.keep f c) := by
  unfold opens.Facts.keep
  rows [keep_loop_rows _ _ _]

private theorem reads_loop_rows {it} {xs : List graph.Node} (rest : Rest it xs)
    (skip : ∀ n ∈ xs, ¬P n) (h : Spare P f) :
    Keeps P (queries.Facts.reads_loop it f g s i c) := by
  induction xs generalizing it f c with
  | nil =>
    intro out run
    rw [queries.Facts.reads_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨h,trivial⟩
  | cons n xs ih =>
    obtain ⟨j,get,tail⟩ := more rest
    have next := fun k (hk : k ∈ xs) => skip k (List.mem_cons_of_mem _ hk)
    intro p run
    rw [queries.Facts.reads_loop,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨e,_,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;> try exact ih tail next h p run
    all_goals
      obtain ⟨site,_,run⟩ := returned run
      cases site with
      | none => exact ih tail next h p run
      | some _ =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨r,_⟩,_,run⟩ := returned run
        obtain ⟨⟨y,_,_,_⟩,chosen,run⟩ := returned run
        have same : f = y := by
          cases r <;> try exact (Prod.mk.inj (Result.ok_injective chosen)).1
          obtain ⟨_,_,chosen⟩ := returned chosen
          exact (Prod.mk.inj (Result.ok_injective chosen)).1
        subst y
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨⟨_,_⟩,keep,run⟩ := returned run
        refine ih tail next (keep_rows ?_ _ keep).1 p run
        exact h.write write _ (fun hn => (skip n List.mem_cons_self hn).elim)

private theorem reads_rows (away : Away P s) (h : Spare P f) : Keeps P (queries.Facts.reads f g s i c) := by
  intro p run
  unfold queries.Facts.reads at run
  obtain ⟨l,get,run⟩ := returned run
  obtain ⟨_,start,run⟩ := returned run
  cases Result.ok_injective start
  have mem := List.mem_of_getElem? ((Configured.SourceScheduledTables.level_iff l).mp get)
  exact reads_loop_rows (xs := l.occurrences.val) (by simp [Rest])
    (fun n hn hp => away n hp ⟨l,mem,hn⟩) h p run

private theorem expression_rows (h : Spare P f) : Keeps P (queries.Facts.expression f g s n c) := by
  unfold queries.Facts.expression
  rows []

private theorem project_loop_rows (g : graph.Graph) (s : scope.Scopes)
    (ns : alloc.vec.Vec graph.Node) : ∀ x c j, Spare P x →
      Keeps P (queries.Facts.project_loop x g s c ns j) := by
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c j, Spare P x → Keeps P (loop x c j))
  · frame_admissible
  intro loop ih x c j h
  dsimp only
  rows [expression_rows, ih _ _ _]

private theorem project_rows (away : Away P s) (h : Spare P f) : Keeps P (queries.Facts.project f g s i c) := by
  unfold queries.Facts.project
  rows [reads_rows away, project_loop_rows _ _ _ _ _ _]

private theorem detect_rows (h : Spare P f) : Keeps P (inputs.Facts.detect f g s i c) := by
  unfold inputs.Facts.detect
  rows []

private theorem endpoint_rows {e} (h : Spare P f) :
    Keeps P (queries.Facts.set_endpoint f g i n e) := by
  unfold queries.Facts.set_endpoint
  rows []

private theorem transport_rows {b} (h : Spare P f) :
    Keeps P (queries.Facts.transport f g i b c) := by
  unfold queries.Facts.transport
  rows [endpoint_rows]

private theorem direct_row_rows (h : Spare P f) : Keeps P (opens.Facts.direct_row f g s i n c) := by
  unfold opens.Facts.direct_row
  rows []

private theorem direct_rows (h : Spare P f) : Keeps P (opens.Facts.direct_namespace f g s i c) := by
  unfold opens.Facts.direct_namespace
  rows [direct_row_rows]

private theorem order_loop_rows (g : graph.Graph) (s : scope.Scopes) :
    ∀ it x, Spare P x → Keeps P (order.Facts.order_loop it x g s) := by
  apply order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Spare P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [ih _ _]

private theorem reorder_rows (h : Spare P f) : Keeps P (inputs.Facts.reorder_inputs f g s i) := by
  unfold inputs.Facts.reorder_inputs
  rows []

private theorem order_rows (h : Spare P f) : Keeps P (order.Facts.order f g s i) := by
  unfold order.Facts.order
  rows [order_loop_rows _ _ _ _, reorder_rows]

private theorem spread_rows (g : graph.Graph) :
    ∀ it x, Spare P x → Keeps P (order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Spare P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [ih _ _]

private theorem spreads_rows (g : graph.Graph) :
    ∀ it x, Spare P x → Keeps P (order.Facts.order_inputs_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Spare P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [spread_rows _ _ _, ih _ _]

private theorem orders_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Spare P x → Keeps P
      (order.Facts.order_inputs_loop1 it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Spare P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [order_rows, ih _ _]

private theorem inputs_rows (h : Spare P f) : Keeps P (order.Facts.order_inputs f g s) := by
  unfold order.Facts.order_inputs
  rows [spreads_rows _ _ _, orders_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]

theorem Spare.ordered {v} (h : Spare P f) (run : order.Facts.order_inputs f g s = .ok (t,v)) :
    Spare P t := (inputs_rows h _ run).1

private theorem visit_loop_rows (s : scope.Scopes) (repeated : Bool) :
    ∀ path x q marks mode, Spare P x → Keeps P (visit_loop1 path s x q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ path x q marks mode, Spare P x → Keeps P (loop path x q marks mode))
  · frame_admissible
  intro loop ih path x q marks mode h
  dsimp only
  rows [ih _ _ _ _ _]

private theorem visit_rows {q marks mode} (h : Spare P f) :
    Keeps P (solve.visit g s f q marks i mode) := by
  unfold solve.visit
  rows [visit_loop_rows _ _ _ _ _ _ _]

private theorem cycles_loop_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (mode : solve.Path) : ∀ it x q ms, Spare P x →
      Keeps P (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it x q ms, Spare P x → Keeps P (loop it x q ms))
  · frame_admissible
  intro loop ih it x q ms h
  dsimp only
  rows [visit_rows, ih _ _ _ _]

private theorem cycles_rows {q mode} (h : Spare P f) : Keeps P (cycles g s f q mode) := by
  unfold cycles
  rows [cycles_loop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]

private theorem markers_loop_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it l x q, Holds.holds P (l,x) → Keeps P
      (Layers.keep_markers_loop it l g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q) := by
  apply Layers.keep_markers_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it l x q, Holds.holds P (l,x) → Keeps P (loop it l x q))
  · frame_admissible
  intro loop ih it l x q ⟨w,h⟩
  dsimp only
  rows [ih _ _ _ _]

private theorem markers_rows {l : Layers} {q} (h : Holds.holds P (l,f)) :
    Keeps P (Layers.keep_markers l g s f q) := by
  unfold Layers.keep_markers
  rows [markers_loop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]

private theorem targets_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x c, Spare P x → Keeps P
      (project_final_loop0_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x c, Spare P x → Keeps P (loop it x c))
  · frame_admissible
  intro loop ih it x c h
  dsimp only
  rows [target_rows, ih _ _ _]

private theorem final_loop_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (away : Away P ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩) :
    ∀ it x m, Spare P x → Keeps P
      (project_final_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m) := by
  apply project_final_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x m, Spare P x → Keeps P (loop it x m))
  · frame_admissible
  intro loop ih it x m h
  dsimp only
  rows [project_rows away, targets_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, ih _ _ _]

private theorem final_rows {m} (away : Away P s) (h : Spare P f) : Keeps P (project_final g s f m) := by
  unfold project_final
  rows [final_loop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ away _ _ _]

private theorem recover_loop_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Spare P x → Keeps P
      (deferred.Facts.recover_opened_loop it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Spare P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [endpoint_rows, ih _ _]

private theorem recover_rows (h : Spare P f) : Keeps P (deferred.Facts.recover_opened f g s) := by
  unfold deferred.Facts.recover_opened
  rows [recover_loop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]

private theorem finish_rows {m u v} (h : Spare P f) (away : Away P s)
    (run : solve.finish g s f m = .ok (u,t,v)) : Spare P t := by
  unfold solve.finish at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,heads,run⟩ := returned run
  obtain ⟨⟨_,_⟩,last,run⟩ := returned run
  have next := away.next (Trace.heads s g f s _ _ (.refl s) _ heads)
  have old := (final_rows next h _ last).1
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run; exact old
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact old
    obtain ⟨_,step,run⟩ := returned run
    cases Result.ok_injective run
    have same := recover_rows old _ step
    exact same
  cases Result.ok_injective run
  exact old

private theorem observe_rows {m o} (h : Spare P f) : Keeps P (agreement.observe g s f m o) := by
  rintro ⟨_,_,_⟩ run
  exact ⟨trivial,h.observed run,trivial⟩

private instance : Holds scope.Scopes := ⟨Away⟩

private theorem detect_scopes (away : Away P s) (h : Spare P f) :
    Keeps P (inputs.Facts.detect f g s i c) := by
  rintro ⟨_,_,_⟩ run
  exact ⟨(detect_rows h _ run).1,away.next (Trace.detected s f g s i c (.refl _) _ run),trivial⟩

private theorem step_rows {l : Layers} (away : Away P s) (h : Holds.holds P (l,f)) :
    Keeps P (Layers.step l g s f i c) := by
  obtain ⟨w,h⟩ := h
  unfold Layers.step
  rows [project_rows away, providers_rows, transport_rows, direct_rows, detect_scopes away]

private theorem process_loop_rows (g : graph.Graph) : ∀ s q l x m, Away P s → Holds.holds P (l,x) →
    Keeps P (Queue.process_loop s q g l x m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l x m, Away P s → Holds.holds P (l,x) → Keeps P (loop s q l x m))
  · frame_admissible
  intro loop ih s q l x m away ⟨w,h⟩
  dsimp only
  rows [step_rows away]
  all_goals refine ih _ _ _ _ _ ?_ ?_ <;> known

private theorem process_rows {l : Layers} {q m} (away : Away P s) (h : Holds.holds P (l,f)) :
    Keeps P (Queue.process q g s l f m) := process_loop_rows g s q l f m away h

set_option maxHeartbeats 1500000 in
private theorem loop_rows (g : graph.Graph) (count : Usize) : ∀ s x l m q, Away P s → Holds.holds P (l,x) →
    Keeps P (run_loop0 g s x l m count q) := by
  apply run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s x l m q, Away P s → Holds.holds P (l,x) → Keeps P (loop s x l m q))
  · frame_admissible
  intro loop ih s x l m q away ⟨w,h⟩
  dsimp only
  rows [process_rows away, cycles_rows, observe_rows, markers_rows]
  all_goals refine ih _ _ _ _ _ ?_ ?_ <;> known

theorem solved {g : graph.Graph} {z s : scope.Scopes} {x v f : «structure».Facts}
    {m b : budget.Meter} {k} (extend : Facts.extend x g z = .ok v)
    (first : Spare P v) (seat : Away P z)
    (run : solve.run g z v ⟨x,x⟩ m = .ok (s,f,k,b)) : Spare P f := by
  unfold solve.run at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨entered,_⟩,_,run⟩ := returned run
  cases entered with
  | false => cases Result.ok_injective run; exact first
  | true =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
  cases paid with
  | false => cases Result.ok_injective run; exact first
  | true =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  cases Result.ok_injective (one.symm.trans extend)
  obtain ⟨_,two,run⟩ := returned run
  cases Result.ok_injective (two.symm.trans extend)
  obtain ⟨⟨_,_,_,_⟩,loop,run⟩ := returned run
  have result := loop_rows g _ _ _ _ _ _ seat ⟨⟨first,first⟩,first⟩ _ loop
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨_,_,_⟩,done,run⟩ := returned run
    cases Result.ok_injective run
    exact finish_rows result.2.1 result.1 done
  cases Result.ok_injective run
  exact result.2.1

end RustM4.Sheet.SourceSheetMoves.Offsite

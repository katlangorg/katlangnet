import Proofs.M4.SourceScheduledRewritingRounds

/-! The row of a summary comes from the first extension. The solver reads it
and never writes it, so a fact about all first rows holds for every settled
summary. The tactic `rows` walks through a function of the solver, one step at
a time, with the lemmas about the functions that it calls. -/

namespace RustM4.Configured.SourceRecording

open Aeneas.Std katlang_kernel Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open SourceScheduledRewriting (edited_at summary_mem marker_kept)

/-- The row of one summary has the property. -/
def Owned (P : graph.Node → Prop) (x : Summary) : Prop := ∀ n, x.row = some n → P n

/-- The rows of all summaries have the property. -/
def Lone (P : graph.Node → Prop) (f : «structure».Facts) : Prop := ∀ x ∈ f.summaries.val, Owned P x

variable {P : graph.Node → Prop} {f : «structure».Facts} {α β γ : Type}

/-- The facts inside a result. -/
private class Holds (α : Type) where
  holds : (graph.Node → Prop) → α → Prop

private instance : Holds «structure».Facts := ⟨Lone⟩
private instance : Holds Summary := ⟨Owned⟩
private instance : Holds Layers := ⟨fun P l => Lone P l.raw ∧ Lone P l.lower⟩
private instance (priority := low) {α : Type} : Holds α := ⟨fun _ _ => True⟩
private instance {α β : Type} [Holds α] [Holds β] : Holds (α × β) :=
  ⟨fun P x => Holds.holds P x.1 ∧ Holds.holds P x.2⟩

private abbrev Keeps [Holds α] (P : graph.Node → Prop) (m : Result α) : Prop :=
  Returns (Holds.holds P) m

/-- A summary can be written back when its row has the property. -/
private def Puts (P : graph.Node → Prop) (back : Summary → «structure».Facts) : Prop :=
  ∀ v, Owned P v → Lone P (back v)

/-- Every reference can be written back. -/
private def Fits (P : graph.Node → Prop) (back : Reference → «structure».Facts) : Prop :=
  ∀ v, Lone P (back v)

private theorem Puts.put {back : Summary → «structure».Facts} (h : Puts P back) {v : Summary}
    (fine : Owned P v) : Lone P (back v) := h v fine

private theorem Fits.put {back : Reference → «structure».Facts} (h : Fits P back) {v : Reference} :
    Lone P (back v) := h v

private theorem edit_then [Holds γ] {i : graph.Instance}
    {k : Summary → (Summary → «structure».Facts) → Result γ} (h : Lone P f)
    (next : ∀ x back, Owned P x → Puts P back → Keeps P (k x back)) :
    Keeps P (Aeneas.Std.bind (Facts.edit f i) (Aeneas.Std.uncurry k)) := by
  intro out run
  obtain ⟨⟨x,back⟩,edit,run⟩ := returned run
  obtain ⟨old,rfl⟩ := edited_at edit
  refine next x _ (h x old) (fun v fine y hit => ?_) out run
  change y ∈ (RustM3.write f.summaries i v).val at hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact h y hit
  · exact fine

private theorem Lone.references {t : «structure».Facts} (h : Lone P f) (step : References f t) :
    Lone P t := by
  rw [show t = _ from step]
  exact h

private theorem at_then [Holds γ] {n : graph.Node}
    {k : Reference → (Reference → «structure».Facts) → Result γ} (h : Lone P f)
    (next : ∀ x back, Fits P back → Keeps P (k x back)) :
    Keeps P (Aeneas.Std.bind (Facts.at f n) (Aeneas.Std.uncurry k)) := by
  intro out run
  obtain ⟨⟨x,back⟩,edit,run⟩ := returned run
  exact next x back (fun v => h.references (References.write (show References f f from rfl) edit v))
    out run

private theorem summary_rows {i : graph.Instance} (h : Lone P f) : Keeps P (Facts.summary f i) :=
  fun x run => h x (summary_mem run)

private theorem marker_rows {x : Summary} {i : graph.Instance} (h : Owned P x) :
    Keeps P (Summary.keep_marker x i) := fun _ run n eq => h n ((marker_kept run).1 ▸ eq)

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

private theorem layers_raw {l : Layers} (h : Holds.holds P l) : Lone P l.raw := h.1

private theorem layers_lower {l : Layers} (h : Holds.holds P l) : Lone P l.lower := h.2

private theorem layers_value {x y : «structure».Facts} (one : Lone P x) (two : Lone P y) :
    Holds.holds P (⟨x,y⟩ : Layers) := ⟨one,two⟩

private theorem facts_value (h : Lone P f) : Holds.holds P f := h

private theorem summary_value {x : Summary} (h : Owned P x) : Holds.holds P x := h

/-- The rows of one state or summary follow from a known one. -/
local macro "lone" : tactic => `(tactic| first
  | assumption
  | exact Puts.put (by assumption) (by assumption)
  | exact Fits.put (by assumption)
  | exact layers_raw (by assumption)
  | exact layers_lower (by assumption))

/-- The rows of a whole result. -/
local macro "lones" : tactic => `(tactic| repeat' first
  | exact free_value
  | (refine facts_value ?_; lone)
  | (refine summary_value ?_; lone)
  | assumption
  | (refine layers_value ?_ ?_ <;> lone)
  | refine both ?_ ?_)

/-- The rows that a call needs. -/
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
  | ((with_reducible refine edit_then ?_ ?_); known; intro _ _ _ _)
  | ((with_reducible refine at_then ?_ ?_); known; intro _ _ _)
  | row summary_rows
  | row marker_rows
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

variable {g : graph.Graph} {s : scope.Scopes} {i : graph.Instance} {n : graph.Node} {c : Changes}

private theorem target_rows (h : Lone P f) : Keeps P (opens.Facts.target f g s n c) :=
  fun _ run => ⟨trivial,h.references (path_record run),trivial⟩

private theorem providers_loop_rows (g : graph.Graph) (s : scope.Scopes) (owner : graph.Instance) :
    ∀ it x c ps seen closed, Lone P x →
      Keeps P (opens.Facts.providers_loop it x g s owner c ps seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c ps seen closed, Lone P x →
      Keeps P (loop it x c ps seen closed))
  · frame_admissible
  intro loop ih it x c ps seen closed h
  dsimp only
  rows [target_rows, ih _ _ _ _ _ _]

private theorem providers_rows (h : Lone P f) : Keeps P (opens.Facts.providers f g s i c) := by
  unfold opens.Facts.providers
  rows [providers_loop_rows _ _ _ _ _ _ _ _ _]

private theorem keep_loop_rows : ∀ x c i, Lone P x → Keeps P (opens.Facts.keep_loop x c i) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ x c i, Lone P x → Keeps P (loop x c i))
  · frame_admissible
  intro loop ih x c i h
  dsimp only
  rows [ih _ _ _]

private theorem keep_rows (h : Lone P f) : Keeps P (opens.Facts.keep f c) := by
  unfold opens.Facts.keep
  rows [keep_loop_rows _ _ _]

private theorem reads_loop_rows (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance) :
    ∀ it x c, Lone P x → Keeps P (queries.Facts.reads_loop it x g s i c) := by
  apply queries.Facts.reads_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it x c, Lone P x → Keeps P (loop it x c))
  · frame_admissible
  intro loop ih it x c h
  dsimp only
  rows [keep_rows, ih _ _ _]

private theorem reads_rows (h : Lone P f) : Keeps P (queries.Facts.reads f g s i c) := by
  unfold queries.Facts.reads
  rows [reads_loop_rows _ _ _ _ _ _]

private theorem expression_rows (h : Lone P f) : Keeps P (queries.Facts.expression f g s n c) := by
  unfold queries.Facts.expression
  rows []

private theorem project_loop_rows (g : graph.Graph) (s : scope.Scopes)
    (ns : alloc.vec.Vec graph.Node) : ∀ x c j, Lone P x →
      Keeps P (queries.Facts.project_loop x g s c ns j) := by
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c j, Lone P x → Keeps P (loop x c j))
  · frame_admissible
  intro loop ih x c j h
  dsimp only
  rows [expression_rows, ih _ _ _]

private theorem project_rows (h : Lone P f) : Keeps P (queries.Facts.project f g s i c) := by
  unfold queries.Facts.project
  rows [reads_rows, project_loop_rows _ _ _ _ _ _]

private theorem detect_rows (h : Lone P f) : Keeps P (inputs.Facts.detect f g s i c) := by
  unfold inputs.Facts.detect
  rows []

private theorem endpoint_rows {e} (h : Lone P f) :
    Keeps P (queries.Facts.set_endpoint f g i n e) := by
  unfold queries.Facts.set_endpoint
  rows []

private theorem transport_rows {b} (h : Lone P f) :
    Keeps P (queries.Facts.transport f g i b c) := by
  unfold queries.Facts.transport
  rows [endpoint_rows]

private theorem direct_row_rows (h : Lone P f) : Keeps P (opens.Facts.direct_row f g s i n c) := by
  unfold opens.Facts.direct_row
  rows []

private theorem direct_rows (h : Lone P f) : Keeps P (opens.Facts.direct_namespace f g s i c) := by
  unfold opens.Facts.direct_namespace
  rows [direct_row_rows]

private theorem step_rows {l : Layers} (h : Holds.holds P (l,f)) :
    Keeps P (Layers.step l g s f i c) := by
  obtain ⟨w,h⟩ := h
  unfold Layers.step
  rows [project_rows, providers_rows, transport_rows, direct_rows, detect_rows]

private theorem process_loop_rows (g : graph.Graph) : ∀ s q l x m, Holds.holds P (l,x) →
    Keeps P (Queue.process_loop s q g l x m) := by
  apply Queue.process_loop.fixpoint_induct g
    (motive := fun loop => ∀ s q l x m, Holds.holds P (l,x) → Keeps P (loop s q l x m))
  · frame_admissible
  intro loop ih s q l x m ⟨w,h⟩
  dsimp only
  rows [step_rows, ih _ _ _ _ _]

private theorem process_rows {l : Layers} {q m} (h : Holds.holds P (l,f)) :
    Keeps P (Queue.process q g s l f m) := process_loop_rows g s q l f m h

private theorem visit_loop_rows (s : scope.Scopes) (repeated : Bool) :
    ∀ path x q marks mode, Lone P x → Keeps P (visit_loop1 path s x q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ path x q marks mode, Lone P x → Keeps P (loop path x q marks mode))
  · frame_admissible
  intro loop ih path x q marks mode h
  dsimp only
  rows [ih _ _ _ _ _]

private theorem visit_rows {q marks mode} (h : Lone P f) :
    Keeps P (solve.visit g s f q marks i mode) := by
  unfold solve.visit
  rows [visit_loop_rows _ _ _ _ _ _ _]

private theorem cycles_loop_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (mode : solve.Path) : ∀ it x q ms, Lone P x →
      Keeps P (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it x q ms, Lone P x → Keeps P (loop it x q ms))
  · frame_admissible
  intro loop ih it x q ms h
  dsimp only
  rows [visit_rows, ih _ _ _ _]

private theorem cycles_rows {q mode} (h : Lone P f) : Keeps P (cycles g s f q mode) := by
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
    ∀ it x c, Lone P x → Keeps P
      (project_final_loop0_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x c, Lone P x → Keeps P (loop it x c))
  · frame_admissible
  intro loop ih it x c h
  dsimp only
  rows [target_rows, ih _ _ _]

private theorem final_loop_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x m, Lone P x → Keeps P
      (project_final_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m) := by
  apply project_final_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x m, Lone P x → Keeps P (loop it x m))
  · frame_admissible
  intro loop ih it x m h
  dsimp only
  rows [project_rows, targets_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, ih _ _ _]

private theorem final_rows {m} (h : Lone P f) : Keeps P (project_final g s f m) := by
  unfold project_final
  rows [final_loop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]

private theorem recover_loop_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Lone P x → Keeps P
      (deferred.Facts.recover_opened_loop it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Lone P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [endpoint_rows, ih _ _]

private theorem recover_rows (h : Lone P f) : Keeps P (deferred.Facts.recover_opened f g s) := by
  unfold deferred.Facts.recover_opened
  rows [recover_loop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]

private theorem finish_rows {m} (h : Lone P f) : Keeps P (finish g s f m) := by
  unfold solve.finish
  rows [final_rows, recover_rows]

private theorem observe_rows {m o} (h : Lone P f) : Keeps P (agreement.observe g s f m o) := by
  rintro ⟨_,t,_⟩ run
  have same := (SourceScheduledResolution.Native.observed run).2
  exact ⟨trivial,fun x hit => h x (same ▸ hit),trivial⟩

set_option maxHeartbeats 1500000 in
private theorem loop_rows (g : graph.Graph) (count : Usize) : ∀ s x l m q, Holds.holds P (l,x) →
    Keeps P (run_loop0 g s x l m count q) := by
  apply run_loop0.fixpoint_induct g count
    (motive := fun loop => ∀ s x l m q, Holds.holds P (l,x) → Keeps P (loop s x l m q))
  · frame_admissible
  intro loop ih s x l m q ⟨w,h⟩
  dsimp only
  rows [process_rows, cycles_rows, observe_rows, markers_rows, ih _ _ _ _ _]

private theorem extend_rows (first : Returns (Lone P) (Facts.extend f g s)) (_ : Lone P f) :
    Keeps P (Facts.extend f g s) := first

private theorem run_rows {x m} (first : Returns (Lone P) (Facts.extend x g s)) (w : Lone P x)
    (h : Lone P f) : Keeps P (solve.run g s f ⟨x,x⟩ m) := by
  unfold solve.run
  rows [extend_rows first, loop_rows _ _ _ _ _ _ _, finish_rows]

private theorem order_loop_rows (g : graph.Graph) (s : scope.Scopes) :
    ∀ it x, Lone P x → Keeps P (order.Facts.order_loop it x g s) := by
  apply order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Lone P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [ih _ _]

private theorem reorder_rows (h : Lone P f) : Keeps P (inputs.Facts.reorder_inputs f g s i) := by
  unfold inputs.Facts.reorder_inputs
  rows []

private theorem order_rows (h : Lone P f) : Keeps P (order.Facts.order f g s i) := by
  unfold order.Facts.order
  rows [order_loop_rows _ _ _ _, reorder_rows]

private theorem spread_rows (g : graph.Graph) :
    ∀ it x, Lone P x → Keeps P (order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Lone P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [ih _ _]

private theorem spreads_rows (g : graph.Graph) :
    ∀ it x, Lone P x → Keeps P (order.Facts.order_inputs_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Lone P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [spread_rows _ _ _, ih _ _]

private theorem orders_rows (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Lone P x → Keeps P
      (order.Facts.order_inputs_loop1 it x g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Lone P x → Keeps P (loop it x))
  · frame_admissible
  intro loop ih it x h
  dsimp only
  rows [order_rows, ih _ _]

private theorem inputs_rows (h : Lone P f) : Keeps P (order.Facts.order_inputs f g s) := by
  unfold order.Facts.order_inputs
  rows [spreads_rows _ _ _, orders_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]

/-- A settlement keeps the rows that the first extension of the facts has read. -/
theorem settle_rows {m : budget.Meter} (h : Lone P f)
    (first : Returns (Lone P) (Facts.extend f g s)) :
    Returns (fun p => Lone P p.2.1) («structure».settle g s f ⟨f,f⟩ m) := by
  have all : Keeps P («structure».settle g s f ⟨f,f⟩ m) := by
    unfold «structure».settle
    rows [extend_rows first, run_rows first h, inputs_rows]
  exact fun p run => (all p run).2.1

end RustM4.Configured.SourceRecording

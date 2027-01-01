import Proofs.M4.SourceAnsweringBase

/-! Only a lookup of opened names adds an answer to the record of changes, and
it stores the record directly afterwards. Every other step passes the record
on. So a layer of the solver starts with an empty record. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

/-- The answers in a result that are not stored yet. -/
class Logged (α : Type) where
  log : α → alloc.vec.Vec opens.Answer

instance : Logged Changes := ⟨(·.answers)⟩
instance (priority := low) Logged.last {α β : Type} [Logged β] : Logged (α × β) :=
  ⟨fun p => Logged.log p.2⟩
instance {β : Type} : Logged (Changes × β) := ⟨fun p => p.1.answers⟩

/-- A returned result has this record of answers. -/
def Logs {α : Type} [Logged α] (a : alloc.vec.Vec opens.Answer) (m : Result α) : Prop :=
  Returns (fun p => Logged.log p = a) m

variable {α β : Type} {a : alloc.vec.Vec opens.Answer}

private theorem Logs.ok [Logged α] {x : α} (h : Logged.log x = a) : Logs a (.ok x) := by
  intro y run
  cases Result.ok_injective run
  exact h

private theorem Logs.bind [Logged α] [Logged β] {m : Result α} {f : α → Result β} (h : Logs a m)
    (rest : ∀ x, Logged.log x = a → Logs a (f x)) : Logs a (Aeneas.Std.bind m f) := by
  intro y run
  obtain ⟨x,first,run⟩ := returned run
  exact rest x (h x first) y run

private theorem Logs.skip [Logged β] {m : Result α} {f : α → Result β}
    (rest : ∀ x, Logs a (f x)) : Logs a (Aeneas.Std.bind m f) := by
  intro y run
  obtain ⟨x,_,run⟩ := returned run
  exact rest x y run

/-- A step that is known to pass the record on. -/
local syntax "known" : tactic
local macro_rules | `(tactic| known) => `(tactic| assumption)

/-- Walks through a function that passes its record on. -/
local macro "passes" : tactic => `(tactic| repeat' first
  | known
  | (refine Logs.ok ?_; first | assumption | rfl)
  | (refine Logs.bind ?_ ?_; rotate_left;
      (first | (simp only [Prod.forall,uncurry_apply_pair]; intros) | intros); rotate_left)
  | (refine Logs.skip ?_; first | (simp only [Prod.forall,uncurry_apply_pair]; intros) | intro)
  | split)

variable {f : Facts} {g : graph.Graph} {s : scope.Scopes} {c : Changes} {i : graph.Instance}
  {n : graph.Node} {w : graph.Name}

/-- A wait passes the record on. -/
theorem waited (h : c.answers = a) : Logs a (Changes.wait c i) := by
  unfold Changes.wait
  passes
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine waited ?_); assumption))

private theorem reserved {k : Usize} (h : c.answers = a) : Logs a (Changes.reserve c k) := by
  unfold Changes.reserve
  passes
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine reserved ?_); assumption))

/-- A charge passes the record on. -/
theorem charged (h : c.answers = a) : Logs a (Changes.read c) := reserved h
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine charged ?_); assumption))

private theorem observed {v : Namespace} (h : c.answers = a) : Logs a (Changes.observe c i v) := by
  unfold Changes.observe
  passes
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine observed ?_); assumption))

private theorem received {r : Resolution} (h : c.answers = a) :
    Logs a (queries.receiver_of_binding g f r c) := by
  unfold queries.receiver_of_binding
  passes
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine received ?_); assumption))

private theorem navigated {r : Route} (h : c.answers = a) :
    Logs a (queries.Facts.navigated f g r c) := by
  unfold queries.Facts.navigated
  passes
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine navigated ?_); assumption))

private theorem expressed (h : c.answers = a) : Logs a (queries.Facts.expression f g s n c) := by
  unfold queries.Facts.expression
  passes
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine expressed ?_); assumption))

private theorem expressions {ns : alloc.vec.Vec graph.Node} {k : Usize} (h : c.answers = a) :
    Logs a (queries.Facts.project_loop f g s c ns k) := by
  suffices all : ∀ f c k, c.answers = a → Logs a (queries.Facts.project_loop f g s c ns k) from
    all _ _ _ h
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ f c k, c.answers = a → Logs a (loop f c k))
  · frame_admissible
  intro loop ih f c k h
  dsimp only
  passes <;> exact ih _ _ _ ‹_›

private theorem gaining {o : Option graph.Instance} {k : scope.Chain} (h : c.answers = a) :
    Logs a (queries.may_gain_parameter_loop o f s w k c) := by
  revert o
  apply queries.may_gain_parameter_loop.fixpoint_induct f s w k c
    (motive := fun loop => ∀ o, Logs a (loop o))
  · frame_admissible
  intro loop ih o
  dsimp only
  passes <;> exact ih _

/-- The question for a later parameter passes the record on. -/
theorem gains {k : scope.Chain} (h : c.answers = a) :
    Logs a (queries.may_gain_parameter f s i w k c) := by
  unfold queries.may_gain_parameter
  refine Logs.skip fun _ => Logs.skip fun _ => gaining h
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine gains ?_); assumption))

private theorem structured (h : c.answers = a) : Logs a (queries.Facts.structural f g i c) := by
  unfold queries.Facts.structural
  passes
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine structured ?_); assumption))

private theorem alternatives (h : c.answers = a) :
    Logs a (queries.Facts.cycle_alternatives f g i n c) := by
  unfold queries.Facts.cycle_alternatives
  passes
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine alternatives ?_); assumption))

private theorem destined {b : Bool} (h : c.answers = a) :
    Logs a (queries.Facts.destination f g i n b c) := by
  unfold queries.Facts.destination
  passes
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine destined ?_); assumption))

private theorem extended (h : c.answers = a) : Logs a (queries.Facts.extent f g i n c) := by
  unfold queries.Facts.extent
  passes
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine extended ?_); assumption))

/-- Transport passes the record on. -/
theorem transported {b : Bool} (h : c.answers = a) :
    Logs a (queries.Facts.transport f g i b c) := by
  unfold queries.Facts.transport
  passes

private theorem spaces {o : Open} (h : c.answers = a) :
    Logs a (opens.Facts.open_namespace f o c) := by
  unfold opens.Facts.open_namespace
  passes
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine spaces ?_); assumption))

private theorem targets {st : walk.Pending graph.Node} {o : Open} (h : c.answers = a) :
    Logs a (opens.Facts.target_loop st f g s c o) := by
  suffices all : ∀ st f c o, c.answers = a → Logs a (opens.Facts.target_loop st f g s c o) from
    all _ _ _ _ h
  apply opens.Facts.target_loop.fixpoint_induct g s
    (motive := fun loop => ∀ st f c o, c.answers = a → Logs a (loop st f c o))
  · frame_admissible
  intro loop ih st f c o h
  dsimp only
  passes
  exact ih _ _ _ _ ‹_›

local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine targets ?_); assumption))

private theorem targeting (h : c.answers = a) : Logs a (opens.Facts.target f g s n c) := by
  unfold opens.Facts.target
  passes
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine targeting ?_); assumption))

private theorem listing {it : core.slice.iter.Iter graph.Node} {ps : alloc.vec.Vec Provider}
    {seen : scope.Index Unit} {b : Bool} (h : c.answers = a) :
    Logs a (opens.Facts.providers_loop it f g s i c ps seen b) := by
  suffices all : ∀ it f c ps seen b, c.answers = a →
      Logs a (opens.Facts.providers_loop it f g s i c ps seen b) from all _ _ _ _ _ _ h
  apply opens.Facts.providers_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it f c ps seen b, c.answers = a → Logs a (loop it f c ps seen b))
  · frame_admissible
  intro loop ih it f c ps seen b h
  dsimp only
  passes <;> exact ih _ _ _ _ _ _ ‹_›
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine listing ?_); assumption))

/-- The list of providers passes the record on. -/
theorem listed (h : c.answers = a) : Logs a (opens.Facts.providers f g s i c) := by
  unfold opens.Facts.providers
  passes

private theorem capturing (h : c.answers = a) : Logs a (opens.Facts.captured f s i w c) := by
  unfold opens.Facts.captured
  passes
local macro_rules
  | `(tactic| known) => `(tactic| ((with_reducible refine capturing ?_); assumption))

private theorem named {st : walk.Pending graph.Name} {last : graph.Instance}
    {target wait : Option graph.Instance} {current : Namespace} {stopped : Bool}
    (h : c.answers = a) :
    Logs a (opens.Facts.direct_row_loop3 st f g s i c last target wait current stopped) := by
  suffices all : ∀ st c last target wait current stopped, c.answers = a →
      Logs a (opens.Facts.direct_row_loop3 st f g s i c last target wait current stopped) from
    all _ _ _ _ _ _ _ h
  apply opens.Facts.direct_row_loop3.fixpoint_induct f g s i
    (motive := fun loop => ∀ st c last target wait current stopped, c.answers = a →
      Logs a (loop st c last target wait current stopped))
  · frame_admissible
  intro loop ih st c last target wait current stopped h
  dsimp only
  passes <;> exact ih _ _ _ _ _ _ _ ‹_›
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine named ?_); assumption))

private theorem opened {st : walk.Pending graph.Name} {last : graph.Instance}
    {target wait : Option graph.Instance} {current : Namespace} {stopped : Bool} (h : c.answers = a)
    {i1 i2 : graph.Instance} {i3 : Usize} {n1 n2 n3 n4 : graph.Name} {v1 : alloc.vec.Vec Summary}
    {v2 : alloc.vec.Vec Reference} {b1 b2 : Bool} {t1 t2 t3 : scope.Index Unit}
    {t4 t5 : scope.Index graph.Member} {o : opens.Offers} :
    Logs a (opens.Facts.direct_row_loop1 st i1 i2 i3 n1 n2 n3 n4 v1 v2 b1 t1 t2 t3 t4 t5 o b2 g s i
      c last target wait current stopped) := by
  suffices all : ∀ st c last target wait current stopped, c.answers = a →
      Logs a (opens.Facts.direct_row_loop1 st i1 i2 i3 n1 n2 n3 n4 v1 v2 b1 t1 t2 t3 t4 t5 o b2 g s
        i c last target wait current stopped) from all _ _ _ _ _ _ _ h
  apply opens.Facts.direct_row_loop1.fixpoint_induct i1 i2 i3 n1 n2 n3 n4 v1 v2 b1 t1 t2 t3 t4 t5 o
    b2 g s i (motive := fun loop => ∀ st c last target wait current stopped, c.answers = a →
      Logs a (loop st c last target wait current stopped))
  · frame_admissible
  intro loop ih st c last target wait current stopped h
  dsimp only
  passes <;> exact ih _ _ _ _ _ _ _ ‹_›
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine opened ?_); assumption))

private theorem rowed (h : c.answers = a) : Logs a (opens.Facts.direct_row f g s i n c) := by
  unfold opens.Facts.direct_row
  passes
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine rowed ?_); assumption))

/-- The direct namespace passes the record on. -/
theorem directed (h : c.answers = a) : Logs a (opens.Facts.direct_namespace f g s i c) := by
  unfold opens.Facts.direct_namespace
  passes

private theorem storing {k : Usize} : Returns (fun p => p.2.2.2.2.2.1 = c.answers ∧
    c.answers.val[p.2.2.2.2.2.2.2.val]? = none) (opens.Facts.keep_loop f c k) := by
  suffices all : ∀ f d k, d.answers = c.answers → Returns (fun p => p.2.2.2.2.2.1 = c.answers ∧
      c.answers.val[p.2.2.2.2.2.2.2.val]? = none) (opens.Facts.keep_loop f d k) from all _ _ _ rfl
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ f d k, d.answers = c.answers →
      Returns (fun p => p.2.2.2.2.2.1 = c.answers ∧
        c.answers.val[p.2.2.2.2.2.2.2.val]? = none) (loop f d k))
  · frame_admissible
  intro loop ih f d k same x run
  dsimp only at run
  obtain ⟨o,read,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨same,same ▸ item_read read⟩
  | some e =>
    obtain ⟨⟨b,t⟩,_,run⟩ := returned run
    obtain ⟨m,_,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    refine ih _ _ _ ?_ x run
    exact same

/-- Nothing is left in the record after the answers are stored. -/
theorem stored : Returns (fun p => p.2.answers.val = []) (opens.Facts.keep f c) := by
  intro x run
  unfold opens.Facts.keep at run
  obtain ⟨⟨f1,b,v,r,l,a,k,i⟩,walk,run⟩ := returned run
  obtain ⟨same,last⟩ := storing _ walk
  dsimp only at same last
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    rfl
  next zero =>
    cases Result.ok_injective run
    have first : i.val = 0 := by simpa using zero
    rw [first] at last
    simpa [same] using List.getElem?_eq_none_iff.mp last

/-- One read of a name, with its own record of answers. -/
private theorem reading {it : core.slice.iter.Iter graph.Node} (h : c.answers.val = []) :
    Returns (fun p => p.2.answers.val = []) (queries.Facts.reads_loop it f g s i c) := by
  suffices all : ∀ it f c, c.answers.val = [] →
      Returns (fun p => p.2.answers.val = []) (queries.Facts.reads_loop it f g s i c) from
    all _ _ _ h
  apply queries.Facts.reads_loop.fixpoint_induct g s i (motive := fun loop => ∀ it f c,
    c.answers.val = [] → Returns (fun p => p.2.answers.val = []) (loop it f c))
  · frame_admissible
  intro loop ih it f c h x run
  dsimp only at run
  obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact h
  | some n =>
    obtain ⟨e,_,run⟩ := returned run
    split at run
    all_goals first
      | exact ih _ _ _ h x run
      | obtain ⟨o,_,run⟩ := returned run
        cases o with
        | none => exact ih _ _ _ h x run
        | some o =>
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,_,run⟩ := returned run
          obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,keep,run⟩ := returned run
          exact ih _ _ _ (stored _ keep) x run

/-- Nothing is left in the record after a projection. -/
theorem projected (h : c.answers.val = []) :
    Returns (fun p => p.2.answers.val = []) (queries.Facts.project f g s i c) := by
  intro x run
  unfold queries.Facts.project at run
  obtain ⟨⟨f1,c1⟩,first,run⟩ := returned run
  obtain ⟨l,_,run⟩ := returned run
  unfold queries.Facts.reads at first
  obtain ⟨_,_,first⟩ := returned first
  obtain ⟨_,_,first⟩ := returned first
  have last : x.2.answers = c1.answers := expressions rfl x run
  rw [last]
  exact reading h _ first

end RustM4.Configured.SourceAnswering

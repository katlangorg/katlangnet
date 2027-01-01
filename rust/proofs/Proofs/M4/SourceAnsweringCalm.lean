import Proofs.M4.SourceAnsweringBase

/-! The parts of a fact that the proof about saved answers reads, and the
steps of the solver that leave all of them alone. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

/-- The part of a summary that the proof reads. -/
def core (a : Summary) :=
  (a.providers,a.closed,a.row,a.transparent,a.complete,a.has_input,a.direct)

/-- Two facts agree on every part that the proof reads. -/
structure Calm (f x : Facts) : Prop where
  prelude : x.prelude = f.prelude
  offered : x.offered = f.offered
  absent : x.absent = f.absent
  offers : x.offers = f.offers
  refs : ∀ n : Nat, (x.references.val[n]?).map (fun r => (r.resolution,r.open)) =
    (f.references.val[n]?).map fun r => (r.resolution,r.open)
  sums : ∀ n : Nat, (x.summaries.val[n]?).map core = (f.summaries.val[n]?).map core

variable {f x y : Facts} {g : graph.Graph} {s : scope.Scopes} {c : Changes} {i : graph.Instance}
  {n : graph.Node} {w : graph.Name}

theorem Calm.refl (f : Facts) : Calm f f := ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem Calm.trans (h : Calm f x) (k : Calm x y) : Calm f y :=
  ⟨k.prelude.trans h.prelude,k.offered.trans h.offered,k.absent.trans h.absent,
    k.offers.trans h.offers,fun n => (k.refs n).trans (h.refs n),
    fun n => (k.sums n).trans (h.sums n)⟩

theorem Calm.ref (h : Calm f x) {n : Nat} {r} (read : x.references.val[n]? = some r) :
    ∃ q, f.references.val[n]? = some q ∧ q.resolution = r.resolution ∧ q.open = r.open := by
  have same := h.refs n
  rw [read] at same
  cases old : f.references.val[n]? with
  | none => simp [old] at same
  | some q =>
    simp only [old,Option.map_some,Option.some.injEq,Prod.mk.injEq] at same
    exact ⟨q,rfl,same.1.symm,same.2.symm⟩

theorem Calm.sum (h : Calm f x) {n : Nat} {a} (read : x.summaries.val[n]? = some a) :
    ∃ b, f.summaries.val[n]? = some b ∧ core a = core b := by
  have same := h.sums n
  rw [read] at same
  cases old : f.summaries.val[n]? with
  | none => simp [old] at same
  | some b =>
    simp only [old,Option.map_some,Option.some.injEq] at same
    exact ⟨b,rfl,same⟩

theorem Calm.symm (h : Calm f x) : Calm x f :=
  ⟨h.prelude.symm,h.offered.symm,h.absent.symm,h.offers.symm,fun n => (h.refs n).symm,
    fun n => (h.sums n).symm⟩

private theorem map_write {α β : Type} {v : alloc.vec.Vec α} {i : Usize} {a b : α} {k : α → β}
    (read : v.val[i.val]? = some a) (same : k b = k a) (n : Nat) :
    ((RustM3.write v i b).val[n]?).map k = (v.val[n]?).map k := by
  rw [RustM3.write_val,List.getElem?_set]
  split
  next h =>
    subst h
    split
    · simp [read,same]
    next out => simp [List.getElem?_eq_none (Nat.le_of_not_lt out)]
  · rfl

/-- A write to a reference starts with a read of it. -/
theorem at_read {r : Reference} {back} (run : Facts.at f n = .ok (r,back)) :
    f.references.val[n.val]? = some r ∧
      back = fun v => {f with references := RustM3.write f.references n v} := by
  refine ⟨?_,(SourceLocating.at_write run).2⟩
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Reference)
      f.references.slice n = .ok (f.references.val[n.val]?,f.references.slice.set_opt n) :=
    RustM3.update _ _
  cases read : f.references.val[n.val]? with
  | none => simp [Facts.at,lift,alloc.vec.Vec.deref_mut,get,read] at run
  | some q =>
    simp only [Facts.at,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
    rw [(Prod.mk.inj (Result.ok_injective run)).1]

theorem Calm.write {r : Reference} {back} (h : Calm f x) (run : Facts.at x n = .ok (r,back)) :
    ∀ v, v.resolution = r.resolution → v.open = r.open → Calm f (back v) := by
  intro v one two
  rw [(at_read run).2]
  exact h.trans ⟨rfl,rfl,rfl,rfl,map_write (at_read run).1 (by rw [one,two]),fun _ => rfl⟩

theorem Calm.edit {a : Summary} {back} (h : Calm f x) (run : Facts.edit x i = .ok (a,back)) :
    ∀ v, core v = core a → Calm f (back v) := by
  intro v same
  obtain ⟨read,rest⟩ := Lookup.Census.edited run v
  rw [rest]
  exact h.trans ⟨rfl,rfl,rfl,rfl,fun _ => rfl,map_write read same⟩

/-- The facts in a result. -/
private class Held (α : Type) where
  facts : α → Facts

private instance Held.one : Held Facts := ⟨fun f => f⟩
private instance (priority := low) Held.last {α β : Type} [Held β] : Held (α × β) :=
  ⟨fun p => Held.facts p.2⟩
private instance Held.first {β : Type} : Held (Facts × β) := ⟨fun p => p.1⟩

/-- A step that changes no fact that the proof reads. -/
private def Calms {α : Type} [Held α] (f : Facts) (m : Result α) : Prop :=
  Returns (fun p => Calm f (Held.facts p)) m

variable {α β : Type}

private theorem Calms.ok [Held α] {p : α} (h : Calm f (Held.facts p)) : Calms f (.ok p) := by
  intro y run
  cases Result.ok_injective run
  exact h

private theorem Calms.bind [Held α] [Held β] {m : Result α} {k : α → Result β} (h : Calms f m)
    (rest : ∀ x, Calm f (Held.facts x) → Calms f (k x)) : Calms f (Aeneas.Std.bind m k) := by
  intro y run
  obtain ⟨x,first,run⟩ := returned run
  exact rest x (h x first) y run

private theorem Calms.skip [Held β] {m : Result α} {k : α → Result β} (rest : ∀ x, Calms f (k x)) :
    Calms f (Aeneas.Std.bind m k) := by
  intro y run
  obtain ⟨x,_,run⟩ := returned run
  exact rest x y run

private theorem Calms.at [Held β] {k : Reference × (Reference → Facts) → Result β} (h : Calm f x)
    (rest : ∀ r back, (∀ v, v.resolution = r.resolution → v.open = r.open → Calm f (back v)) →
      Calms f (k (r,back))) : Calms f (Aeneas.Std.bind (Facts.at x n) k) := by
  intro y run
  obtain ⟨⟨r,back⟩,first,run⟩ := returned run
  exact rest r back (h.write first) y run

private theorem Calms.edit [Held β] {k : Summary × (Summary → Facts) → Result β} (h : Calm f x)
    (rest : ∀ a back, (∀ v, core v = core a → Calm f (back v)) → Calms f (k (a,back))) :
    Calms f (Aeneas.Std.bind (Facts.edit x i) k) := by
  intro y run
  obtain ⟨⟨a,back⟩,first,run⟩ := returned run
  exact rest a back (h.edit first) y run

/-- A fact that is known to agree. -/
local macro "agrees" : tactic => `(tactic| first
  | assumption
  | (dsimp only [Held.facts,Held.one,Held.first,Held.last]; apply_assumption <;> rfl)
  | (apply_assumption <;> rfl))

/-- A step that is known to leave the facts alone. -/
local syntax "known" : tactic
local macro_rules | `(tactic| known) => `(tactic| assumption)

local macro "calmly" : tactic => `(tactic| repeat' first
  | known
  | (refine Calms.ok ?_; agrees)
  | (refine Calms.at (by agrees) ?_; intro _ _ _; try dsimp only)
  | (refine Calms.edit (by agrees) ?_; intro _ _ _; try dsimp only)
  | (refine Calms.bind ?_ ?_; rotate_left;
      (first | (simp only [Prod.forall,uncurry_apply_pair]; intros) | intros); rotate_left)
  | (refine Calms.skip ?_; first | (simp only [Prod.forall,uncurry_apply_pair]; intros) | intro)
  | split)

private theorem expression (h : Calm f x) : Calms f (queries.Facts.expression x g s n c) := by
  unfold queries.Facts.expression
  calmly
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine expression ?_); agrees))

private theorem expressions {ns : alloc.vec.Vec graph.Node} {k : Usize} (h : Calm f x) :
    Calms f (queries.Facts.project_loop x g s c ns k) := by
  suffices all : ∀ x c k, Calm f x → Calms f (queries.Facts.project_loop x g s c ns k) from
    all _ _ _ h
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c k, Calm f x → Calms f (loop x c k))
  · frame_admissible
  intro loop ih x c k h
  dsimp only
  calmly <;> exact ih _ _ _ ‹_›

/-- The pass over the expressions of a level changes no fact that the proof reads. -/
theorem calm_expressions {ns : alloc.vec.Vec graph.Node} {k : Usize} {d}
    (run : queries.Facts.project_loop f g s c ns k = .ok (x,d)) : Calm f x :=
  expressions (.refl f) _ run

private theorem set_endpoint {e : Endpoint} (h : Calm f x) :
    Calms f (queries.Facts.set_endpoint x g i n e) := by
  unfold queries.Facts.set_endpoint
  calmly
local macro_rules | `(tactic| known) => `(tactic| ((with_reducible refine set_endpoint ?_); agrees))

/-- Transport changes no fact that the proof reads. -/
theorem calm_transport {b : Bool} {d} (run : queries.Facts.transport f g i b c = .ok (x,d)) :
    Calm f x := by
  suffices all : Calms f (queries.Facts.transport f g i b c) from all _ run
  have := Calm.refl f
  unfold queries.Facts.transport
  calmly

/-- The row of a reference changes no fact that the proof reads. -/
theorem calm_row {v d} (run : opens.Facts.direct_row f g s i n c = .ok (v,x,d)) : Calm f x := by
  suffices all : Calms f (opens.Facts.direct_row f g s i n c) from all _ run
  have := Calm.refl f
  unfold opens.Facts.direct_row
  calmly

end RustM4.Configured.SourceAnswering

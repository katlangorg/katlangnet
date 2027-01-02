import Proofs.M4.ListedMembers

/-! The ordinary body rewrite can install parameters and publish rows in
several containers. Track both the pending flag and the exact kind at
each address. The placement frame deliberately forgets the latter.
Alias conversion is a separate operation after this pass. -/

namespace RustM4.SourceAdmission.SourceAliasAvailability

open Aeneas.Std katlang_kernel Access.Root Access.Placement
open Access.Placement.Pass (Output)

private def tags (g : graph.Graph) (i : graph.Instance) :=
  g.bodies.val[i.val]?.map fun a => (a.pending, a.kind)

private abbrev Keeps (g : graph.Graph) {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => tags (Output.arena p) = tags g) call

variable {g : graph.Graph} {α β : Type}

private theorem finish [Output α] (a : α) (same : tags (Output.arena a) = tags g) :
    Keeps g (.ok a) := by
  intro b run
  cases Result.ok_injective run
  exact same

private theorem skip [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Keeps g (k a)) : Keeps g (Aeneas.Std.bind m k) := by
  intro out run
  obtain ⟨a,_,step⟩ := returned run
  exact tail a out step

private theorem chain [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Keeps g m) (tail : ∀ a, Keeps (Output.arena a) (k a)) :
    Keeps g (Aeneas.Std.bind m k) := by
  intro out run
  obtain ⟨a,call,step⟩ := returned run
  exact (tail a out step).trans (first a call)

/-- Both signature installation and row publication write back through
the closure for the original slot. Each must preserve both fields. -/
private theorem editing [Output β] {i}
    {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (tail : ∀ a back, (∀ b : graph.Algorithm, b.pending = a.pending → b.kind = a.kind →
      tags (back b) = tags g) → Keeps g (k (a,back))) :
    Keeps g (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro out run
  obtain ⟨⟨a,back⟩,call,step⟩ := returned run
  refine tail a back ?_ out step
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  intro b flag kind
  funext j
  unfold tags
  by_cases same : j = i
  · subst j
    rw [Lowering.put_self read,read]
    simp only [Option.map_some,flag,kind]
  rw [Lowering.put_other _ same]

local macro "keep_tags" : tactic => `(tactic|
  first
  | (apply finish; rfl)
  | (apply finish; apply_assumption; rfl; rfl)
  | (apply editing; intro; intro; intro)
  | (apply chain; rotate_left; port_arg)
  | (apply skip; port_arg)
  | split
  | simp only [Pass.uncurryPair,Function.uncurry])

private theorem rows (g xs) : Keeps g (graph.Graph.bundle g xs) := by
  unfold graph.Graph.bundle
  repeat' keep_tags

private theorem node (g term site) : Keeps g (graph.Graph.expression g term site) := by
  unfold graph.Graph.expression
  repeat' keep_tags

private theorem bundle (m g r) : Keeps g (overlay.Map.bundle m g r) := by
  unfold overlay.Map.bundle
  repeat' first | apply rows | keep_tags

private theorem copied (m g n expr) : Keeps g (overlay.Map.from m g n expr) := by
  unfold overlay.Map.from
  repeat' keep_tags

private theorem comparison (m g tail) : Keeps g (overlay.Map.comparison m g tail) := by
  unfold overlay.Map.comparison
  repeat' keep_tags

set_option maxHeartbeats 850000 in
private theorem children (m g n) : Keeps g (overlay.Map.children m g n) := by
  unfold overlay.Map.children
  repeat' first | apply copied | apply comparison | apply bundle | keep_tags

private theorem spread (m g r site) : Keeps g (overlay.Map.spread m g r site) := by
  unfold overlay.Map.spread
  repeat' first | apply node | keep_tags

private theorem publish (m g i) : Keeps g (overlay.Map.publish m g i) := by
  unfold overlay.Map.publish
  repeat' first | apply bundle | keep_tags

private theorem generated (g m term origin) : Keeps g (rewrite.generated g m term origin) := by
  unfold rewrite.generated
  repeat' first | apply node | keep_tags

private theorem put (g r n) : Keeps g (rewrite.put g r n) := by
  unfold rewrite.put
  repeat' keep_tags

set_option maxHeartbeats 1200000 in
private theorem emit (builder g m kind own parent) :
    Keeps g (rewrite.Builder.emit builder g m kind own parent) := by
  unfold rewrite.Builder.emit
  repeat' first | apply generated | apply put | apply rows | keep_tags

set_option maxHeartbeats 680000 in
private theorem group (g m items list) : Keeps g (rewrite.group g m items list) := by
  unfold rewrite.group
  repeat' first | apply generated | keep_tags

set_option maxHeartbeats 1200000 in
private theorem partLoop (ps stop) : ∀ builder g m,
    Keeps g (rewrite.Builder.part_loop builder g m ps stop) := by
  apply rewrite.Builder.part_loop.fixpoint_induct ps stop
    (motive := fun loop => ∀ builder g m, Keeps g (loop builder g m))
  · frame_admissible
  intro loop ih builder g m
  dsimp only
  repeat' first | apply ih | apply emit | apply group | apply put | keep_tags

private theorem part (builder g m ps start stop) :
    Keeps g (rewrite.Builder.part builder g m ps start stop) := by
  unfold rewrite.Builder.part
  repeat' first | apply rows | apply partLoop | keep_tags

private theorem build (builder g m ps) : Keeps g (rewrite.Builder.build builder g m ps) := by
  unfold rewrite.Builder.build
  repeat' first | apply part | keep_tags

set_option maxHeartbeats 680000 in
private theorem invoke (g m n args) : Keeps g (rewrite.invoke g m n args) := by
  unfold rewrite.invoke
  repeat' first | apply copied | keep_tags

set_option maxHeartbeats 2300000 in
private theorem forward (w g m s sel place t) :
    Keeps g (rewrite.forward.Rewrites.forward w g m s sel place t) := by
  unfold rewrite.forward.Rewrites.forward
  repeat' first | apply build | apply invoke | keep_tags

private theorem suffix (w g m builder ps form) :
    Keeps g (rewrite.Rewrites.suffix w g m builder ps form) := by
  unfold rewrite.Rewrites.suffix
  repeat' first | apply part | keep_tags

private theorem composedLoop (first tail) : ∀ g j,
    Keeps g (rewrite.Rewrites.composed_loop g first tail j) := by
  apply rewrite.Rewrites.composed_loop.fixpoint_induct first tail
    (motive := fun loop => ∀ g j, Keeps g (loop g j))
  · frame_admissible
  intro loop ih g j
  dsimp only
  repeat' first | apply ih | apply put | keep_tags

private theorem composed (w g m builder ps form) :
    Keeps g (rewrite.Rewrites.composed w g m builder ps form) := by
  unfold rewrite.Rewrites.composed
  repeat' first | apply part | apply suffix | apply composedLoop | keep_tags

set_option maxHeartbeats 680000 in
private theorem share (w g m builder sel owner d) :
    Keeps g (rewrite.Rewrites.share w g m builder sel owner d) := by
  unfold rewrite.Rewrites.share
  repeat' first | apply build | apply composed | keep_tags

set_option maxHeartbeats 680000 in
private theorem demanded (w g m s sel place t) :
    Keeps g (rewrite.Rewrites.demanded w g m s sel place t) := by
  unfold rewrite.Rewrites.demanded
  repeat' first | apply share | keep_tags

private theorem insertCall (w g m i d callee args) :
    Keeps g (rewrite.Rewrites.insert_call w g m i d callee args) := by
  unfold rewrite.Rewrites.insert_call
  repeat' first | apply invoke | keep_tags

set_option maxHeartbeats 4000000 in
private theorem receiver (g m sel n out) :
    Keeps g (rewrite.Rewrites.lifted_receiver g m sel n out) := by
  unfold rewrite.Rewrites.lifted_receiver
  repeat' first | apply spread | apply rows | apply copied | keep_tags

set_option maxHeartbeats 1200000 in
private theorem occurrence (w g m s sel place t) :
    Keeps g (rewrite.Rewrites.occurrence w g m s sel place t) := by
  unfold rewrite.Rewrites.occurrence
  repeat' first
    | apply forward
    | apply children
    | apply demanded
    | apply insertCall
    | apply receiver
    | apply spread
    | keep_tags

set_option maxHeartbeats 350000 in
private theorem install (w g sel i t) : Keeps g (rewrite.Rewrites.install w g sel i t) := by
  unfold rewrite.Rewrites.install
  repeat' keep_tags

/- Both paths publish the written containers. Only the second visits
the occurrences in reverse order, stopping when the meter fails. -/
private theorem publishWithoutOrder (m i) : ∀ it g prev,
    Keeps g (rewrite.Rewrites.body_loop0 it g m i prev) := by
  apply rewrite.Rewrites.body_loop0.fixpoint_induct m i
    (motive := fun loop => ∀ it g prev, Keeps g (loop it g prev))
  · frame_admissible
  intro loop ih it g prev
  dsimp only
  repeat' first | apply ih | apply publish | keep_tags

set_option maxHeartbeats 1200000 in
private theorem reverseRows (s b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 order) : ∀
    w g m i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j,
    Keeps g (rewrite.Rewrites.body_loop1 w g m s b v v1 i v2 v3 v4 v5 v6 v7 i1 t
      i2 v8 v9 v10 v11 i3 i4 o i5 i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 order j) := by
  intro w g m i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j
  generalize eq : j.val = k
  induction k generalizing w g m i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j with
  | zero =>
    have zero : ¬ j > 0#usize := by simp [UScalar.lt_equiv,eq]
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_right zero]
    keep_tags
  | succ k step =>
    have low : 0#usize < j := by simp [UScalar.lt_equiv,eq]
    have dec : (core.num.Usize.saturating_sub j 1#usize).val = k := by
      simp [RustM3.sub_val,eq]
    have ih := fun w g m i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 =>
      step w g m i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 _ dec
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_left low]
    simp only [lift,bind_ok]
    repeat' first | apply ih | apply occurrence | keep_tags

private theorem publishAfterOrder (m i) : ∀ it g prev,
    Keeps g (rewrite.Rewrites.body_loop2 it g m i prev) := by
  apply rewrite.Rewrites.body_loop2.fixpoint_induct m i
    (motive := fun loop => ∀ it g prev, Keeps g (loop it g prev))
  · frame_admissible
  intro loop ih it g prev
  dsimp only
  repeat' first | apply ih | apply publish | keep_tags

set_option maxHeartbeats 680000 in
private theorem rewritten (w g m s sel i t) :
    Keeps g (rewrite.Rewrites.body w g m s sel i t) := by
  unfold rewrite.Rewrites.body
  repeat' first
    | apply install
    | apply publishWithoutOrder
    | apply reverseRows
    | apply publishAfterOrder
    | apply publish
    | keep_tags

/-- The body read after ordinary rewriting still has the kind and
pending flag of the body at that very address on entry. -/
theorem body {w m s sel i t z h u v}
    (call : rewrite.Rewrites.body w g m s sel i t = .ok (z,h,u,v))
    (j : graph.Instance) (b : graph.Algorithm) (read : h.bodies.val[j.val]? = some b) :
    ∃ a, g.bodies.val[j.val]? = some a ∧ a.pending = b.pending ∧ a.kind = b.kind := by
  have same : tags h = tags g := rewritten _ _ _ _ _ _ _ _ call
  have atJ := congrFun same.symm j
  simp only [tags,read,Option.map_some] at atJ
  obtain ⟨a,prior,eq⟩ := Option.map_eq_some_iff.mp atJ
  exact ⟨a,prior,Prod.mk.inj eq⟩

end RustM4.SourceAdmission.SourceAliasAvailability

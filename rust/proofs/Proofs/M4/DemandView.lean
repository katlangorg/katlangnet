import Proofs.M4.PlacementCalls
import Proofs.M4.RootSlot
import Proofs.M4.Priority

/-! A successful demand lookup still sees the same key after a shared
argument bundle is built and its call is inserted. Only old nodes need
to be readable. No termination assumption about other views is used. -/

namespace RustM4.Lifting.DemandView

open Aeneas.Std katlang_kernel Access.Root Access.Placement
open Access.Placement.Pass (Output)

variable {g h j : graph.Graph} {m u v : overlay.Map} {α β : Type}

private structure Extends (g : graph.Graph) (m : overlay.Map)
    (h : graph.Graph) (u : overlay.Map) : Prop where
  nodes : g.nodes.val <+: h.nodes.val
  named : u.named = m.named

private theorem Extends.refl (g m) : Extends g m g m := ⟨List.prefix_refl _,rfl⟩

private theorem Extends.trans (a : Extends g m h u) (b : Extends h u j v) :
    Extends g m j v := ⟨a.nodes.trans b.nodes,b.named.trans a.named⟩

/-- A graph-only call carries the incoming map through unchanged. -/
private class Overlay (α : Type) where
  after : overlay.Map → α → overlay.Map

private instance : Overlay graph.Graph := ⟨fun m _ => m⟩
private instance : Overlay overlay.Map := ⟨fun _ u => u⟩
private instance {β : Type} : Overlay (overlay.Map × β) := ⟨fun _ p => p.1⟩
private instance (priority := low) {α β : Type} [Overlay β] : Overlay (α × β) :=
  ⟨fun m p => Overlay.after m p.2⟩

private abbrev KeepsView (g : graph.Graph) (m : overlay.Map)
    {α : Type} [Output α] [Overlay α] (call : Result α) :=
  Returns (fun p => Extends g m (Output.arena p) (Overlay.after m p)) call

private theorem finish [Output α] [Overlay α] (a : α)
    (same : Extends g m (Output.arena a) (Overlay.after m a)) :
    KeepsView g m (.ok a) := by
  intro b run
  cases Result.ok_injective run
  exact same

private theorem skip [Output β] [Overlay β] {x : Result α} {k : α → Result β}
    (tail : ∀ a, KeepsView g m (k a)) : KeepsView g m (Aeneas.Std.bind x k) := by
  intro out run
  obtain ⟨a,_,step⟩ := returned run
  exact tail a out step

private theorem chain [Output α] [Overlay α] [Output β] [Overlay β]
    {x : Result α} {k : α → Result β}
    (first : KeepsView g m x)
    (endMap : ∀ (a : α) (b : β), Overlay.after (Overlay.after m a) b = Overlay.after m b)
    (tail : ∀ a, KeepsView (Output.arena a) (Overlay.after m a) (k a)) :
    KeepsView g m (Aeneas.Std.bind x k) := by
  intro out run
  obtain ⟨a,call,step⟩ := returned run
  have next := tail a out step
  dsimp only at next
  rw [endMap] at next
  exact (first a call).trans next

local macro "keep_view" : tactic => `(tactic|
  first
  | (apply finish; exact Extends.refl _ _)
  | (apply finish; exact ⟨List.prefix_refl _,rfl⟩)
  | (apply chain; rotate_left; exact fun _ _ => rfl; port_arg)
  | (apply skip; port_arg)
  | split
  | simp only [Pass.uncurryPair,Function.uncurry])

private theorem rows (m g xs) : KeepsView g m (graph.Graph.bundle g xs) := by
  unfold graph.Graph.bundle
  repeat' keep_view

private theorem associated {z a} (call : overlay.Map.associate m z a = .ok u) :
    u.named = m.named := by
  unfold overlay.Map.associate at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem stamped {z r x} (call : overlay.Map.stamp m z r x = .ok u) :
    u.named = m.named := by
  unfold overlay.Map.stamp at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨p,_⟩,_,call⟩ := returned call
  cases p <;> cases Result.ok_injective call <;> rfl

private theorem copied (m g n expr) : KeepsView g m (overlay.Map.from m g n expr) := by
  rintro ⟨_,_,_⟩ call
  unfold overlay.Map.from at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,add,call⟩ := returned call
  obtain ⟨_,write,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨⟨_,(appended push).symm⟩,(stamped write).trans (associated add)⟩

private theorem generated (g m term origin) : KeepsView g m (rewrite.generated g m term origin) := by
  rintro ⟨_,_,_⟩ call
  unfold rewrite.generated at call
  obtain ⟨⟨_,_⟩,node,call⟩ := returned call
  obtain ⟨_,add,call⟩ := returned call
  cases Result.ok_injective call
  unfold graph.Graph.expression at node
  obtain ⟨_,push,node⟩ := returned node
  cases Result.ok_injective node
  exact ⟨⟨_,(appended push).symm⟩,associated add⟩

private theorem put (m g r n) : KeepsView g m (rewrite.put g r n) := by
  unfold rewrite.put
  repeat' keep_view

set_option maxHeartbeats 1200000 in
private theorem emit (builder g m kind own parent) :
    KeepsView g m (rewrite.Builder.emit builder g m kind own parent) := by
  unfold rewrite.Builder.emit
  repeat' first | apply generated | apply put | apply rows | keep_view

set_option maxHeartbeats 680000 in
private theorem group (g m items list) : KeepsView g m (rewrite.group g m items list) := by
  unfold rewrite.group
  repeat' first | apply generated | keep_view

set_option maxHeartbeats 1200000 in
private theorem partLoop (ps stop) : ∀ builder g m,
    KeepsView g m (rewrite.Builder.part_loop builder g m ps stop) := by
  apply rewrite.Builder.part_loop.fixpoint_induct ps stop
    (motive := fun loop => ∀ builder g m, KeepsView g m (loop builder g m))
  · frame_admissible
  intro loop ih builder g m
  dsimp only
  repeat' first | apply ih | apply emit | apply group | apply put | keep_view

private theorem part (builder g m ps start stop) :
    KeepsView g m (rewrite.Builder.part builder g m ps start stop) := by
  unfold rewrite.Builder.part
  repeat' first | apply rows | apply partLoop | keep_view

private theorem build (builder g m ps) : KeepsView g m (rewrite.Builder.build builder g m ps) := by
  unfold rewrite.Builder.build
  repeat' first | apply part | keep_view

set_option maxHeartbeats 680000 in
private theorem invoke (g m n args) : KeepsView g m (rewrite.invoke g m n args) := by
  unfold rewrite.invoke
  repeat' first | apply copied | keep_view

private theorem suffix (w g m builder ps form) :
    KeepsView g m (rewrite.Rewrites.suffix w g m builder ps form) := by
  unfold rewrite.Rewrites.suffix
  repeat' first | apply part | keep_view

private theorem composedLoop (m first tail) : ∀ g j,
    KeepsView g m (rewrite.Rewrites.composed_loop g first tail j) := by
  apply rewrite.Rewrites.composed_loop.fixpoint_induct first tail
    (motive := fun loop => ∀ g j, KeepsView g m (loop g j))
  · frame_admissible
  intro loop ih g j
  dsimp only
  repeat' first | apply ih | apply put | keep_view

private theorem composed (w g m builder ps form) :
    KeepsView g m (rewrite.Rewrites.composed w g m builder ps form) := by
  unfold rewrite.Rewrites.composed
  repeat' first | apply part | apply suffix | apply composedLoop | keep_view

set_option maxHeartbeats 680000 in
private theorem share (w g m builder sel owner d) :
    KeepsView g m (rewrite.Rewrites.share w g m builder sel owner d) := by
  unfold rewrite.Rewrites.share
  repeat' first | apply build | apply composed | keep_view

private theorem inserted (r g m i d n a) :
    KeepsView g m (rewrite.Rewrites.insert_call r g m i d n a) := by
  unfold rewrite.Rewrites.insert_call
  repeat' first | apply invoke | keep_view

private theorem Extends.read (more : Extends g m h u) {n x}
    (call : graph.Graph.expr g n = .ok x) : graph.Graph.expr h n = .ok x := by
  obtain ⟨xs,eq⟩ := more.nodes
  rw [Admit.expr_iff] at call ⊢
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp call).choose]
  exact call

private theorem Extends.plain (more : Extends g m h u) :
    ∀ n, Returns (fun p => «structure».plain_loop h n = .ok p) («structure».plain_loop g n) := by
  apply «structure».plain_loop.fixpoint_induct g
    (motive := fun loop => ∀ n, Returns (fun p => «structure».plain_loop h n = .ok p) (loop n))
  · frame_admissible
  intro loop ih n p call
  dsimp only at call
  obtain ⟨e,read,call⟩ := returned call
  rw [«structure».plain_loop.eq_def h,more.read read,bind_ok]
  cases term : e.term <;> simp only [term] at call ⊢ <;> first | exact call | exact ih _ _ call

private theorem Extends.naming (more : Extends g m h u) {n v}
    (call : overlay.Map.naming m g n = .ok v) : overlay.Map.naming u h n = .ok v := by
  unfold overlay.Map.naming at call ⊢
  obtain ⟨o,seen,call⟩ := returned call
  rw [more.named,seen,bind_ok]
  cases o with
  | none => exact call
  | some k =>
    obtain ⟨p,plain,call⟩ := returned call
    obtain ⟨e,read,call⟩ := returned call
    dsimp only
    rw [«structure».plain,more.plain k p plain,bind_ok,more.read read,bind_ok]
    exact call

private theorem Extends.letters (more : Extends g m h u) :
    ∀ o k, Returns (fun v => overlay.Map.view_key_loop o h k = .ok v)
      (overlay.Map.view_key_loop o g k) := by
  apply overlay.Map.view_key_loop.fixpoint_induct g
    (motive := fun loop => ∀ o k, Returns (fun v => overlay.Map.view_key_loop o h k = .ok v)
      (loop o k))
  · frame_admissible
  intro loop ih o k v call
  dsimp only at call
  rw [overlay.Map.view_key_loop.eq_def o h]
  cases o with
  | none => exact call
  | some e =>
    cases e <;> try exact ih _ _ _ call
    case Read =>
      obtain ⟨_,one,call⟩ := returned call
      obtain ⟨_,two,call⟩ := returned call
      dsimp only
      rw [one,bind_ok,two,bind_ok]
      exact ih _ _ _ call
    case Dot a b c d e =>
      cases d with
      | some _ => exact ih _ _ _ call
      | none =>
        obtain ⟨_,one,call⟩ := returned call
        obtain ⟨_,two,call⟩ := returned call
        obtain ⟨p,plain,call⟩ := returned call
        obtain ⟨_,read,call⟩ := returned call
        dsimp only
        rw [one,bind_ok,two,bind_ok,«structure».plain,more.plain a p plain,bind_ok,
          more.read read,bind_ok]
        exact ih _ _ _ call

private theorem Extends.key (more : Extends g m h u) {n k t}
    (call : overlay.Map.view_key m g n k = .ok t) : overlay.Map.view_key u h n k = .ok t := by
  unfold overlay.Map.view_key at call ⊢
  obtain ⟨o,seen,call⟩ := returned call
  obtain ⟨a,step,call⟩ := returned call
  rw [more.naming seen,bind_ok,more.letters o k a step,bind_ok]
  exact call

theorem share_key {r b s i d a w n k t}
    (run : rewrite.Rewrites.share r g m b s i d = .ok (a,w,h,u))
    (seen : overlay.Map.view_key m g n k = .ok t) : overlay.Map.view_key u h n k = .ok t :=
  Extends.key (share _ _ _ _ _ _ _ _ run) seen

theorem insert_key {r i d c a p w n k t}
    (run : rewrite.Rewrites.insert_call r g m i d c a = .ok (p,w,h,u))
    (seen : overlay.Map.view_key m g n k = .ok t) : overlay.Map.view_key u h n k = .ok t :=
  Extends.key (inserted _ _ _ _ _ _ _ _ run) seen

end RustM4.Lifting.DemandView

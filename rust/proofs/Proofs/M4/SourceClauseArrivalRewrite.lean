import Proofs.M4.SourceClauseArrivalDetect

/-! Follow a successful rewrite in the order actually returned by
selection. Updating forwarded occurrences grows the tables, publishing
a container keeps both widths, and an alias clears its output. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceRecording
open Access.Root

variable {S : graph.Node → Prop} {N : Nat} {g g0 h a : graph.Graph}
  {m u : overlay.Map} {i : graph.Instance} {O : graph.Instance → Prop}
  {sc : scope.Scopes} {fs : «structure».Facts} {Q : graph.Patterns → Prop}
  {e f : rewrite.Rewrites} {x y : budget.Meter} {s : signature.Selection}

private theorem install (p : Prices O a g) (live : O i)
    (call : rewrite.Rewrites.install e g s i = .ok (f,h)) : Prices O a h := by
  unfold rewrite.Rewrites.install at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact p
  | some k =>
    simp only [fetch,bind_ok] at call
    split at call
    · cases Result.ok_injective call
      exact p
    obtain ⟨⟨b,back⟩,edit,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact p.parameters live edit
    cases Result.ok_injective call
    exact p.parameters live edit

private theorem published0 {c : Usize} (xs : List scope.Row) : ∀ it g d h, Rest it xs →
    Pass S N Q g0 g m → Prices O a g → rewrite.Rewrites.body_loop0 it g m c d = .ok h →
      Pass S N Q g0 h m ∧ Longer g h ∧ Prices O a h := by
  induction xs with
  | nil =>
    intro it g d h rest T paid call
    rw [rewrite.Rewrites.body_loop0,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨T,.refl g,paid⟩
  | cons r rs ih =>
    intro it g d h rest T paid call
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.Rewrites.body_loop0,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨g1,publish,call⟩ := returned call
        obtain ⟨T1,G⟩ := T.publish publish
        obtain ⟨T2,G2,next⟩ := ih _ _ _ _ rest T1 (paid.publish T.placed publish) call
        exact ⟨T2,G.trans G2,next⟩
      · exact ih _ _ _ _ rest T paid call
    · exact ih _ _ _ _ rest T paid call

private theorem published2 {c : Usize} (xs : List scope.Row) : ∀ it g d h, Rest it xs →
    Pass S N Q g0 g m → Prices O a g → rewrite.Rewrites.body_loop2 it g m c d = .ok h →
      Pass S N Q g0 h m ∧ Longer g h ∧ Prices O a h := by
  induction xs with
  | nil =>
    intro it g d h rest T paid call
    rw [rewrite.Rewrites.body_loop2,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨T,.refl g,paid⟩
  | cons r rs ih =>
    intro it g d h rest T paid call
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.Rewrites.body_loop2,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨g1,publish,call⟩ := returned call
        obtain ⟨T1,G⟩ := T.publish publish
        obtain ⟨T2,G2,next⟩ := ih _ _ _ _ rest T1 (paid.publish T.placed publish) call
        exact ⟨T2,G.trans G2,next⟩
      · exact ih _ _ _ _ rest T paid call
    · exact ih _ _ _ _ rest T paid call

/-- The result of a pass over occurrences. -/
private abbrev Went (O : graph.Instance → Prop) (a : graph.Graph) (S : graph.Node → Prop) (N : Nat) (Q : graph.Patterns → Prop) (g0 : graph.Graph)
    (q : rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter) : Prop :=
  Pass S N Q g0 q.2.1 q.2.2.1 ∧ Kept S N Shut q.2.1 q.1 ∧ Prices O a q.2.1

set_option maxHeartbeats 1000000 in
private theorem occurrences (low : ∀ n ∈ (v : alloc.vec.Vec graph.Node).val, n.val < N)
    (c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o) :
    ∀ e g m x j, Pass S N Q g0 g m → Kept S N Shut g e → Prices O a g →
      Returns (Went O a S N Q g0)
      (rewrite.Rewrites.body_loop1 e g m sc c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4
        o i x v j) := by
  apply rewrite.Rewrites.body_loop1.fixpoint_induct sc c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9
    v10 v11 i3 i4 o i v
    (motive := fun loop => ∀ e g m x j, Pass S N Q g0 g m → Kept S N Shut g e → Prices O a g →
      Returns (Went O a S N Q g0) (loop e g m x j))
  · frame_admissible
  intro loop ih e g m x j T K paid q call
  dsimp only at call
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨T,K,paid⟩
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨T,K,paid⟩
  obtain ⟨j1,_,call⟩ := returned call
  simp only [fetch,bind_ok,deref_val] at call
  split at call
  · exact ih _ _ _ _ _ T K paid q call
  · rename_i n here
    obtain ⟨⟨e1,g1,m1,x1⟩,occurrence,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨T1,K1⟩ := made_occurrence T.placed K (low n (List.mem_of_getElem? here)) occurrence
    split at call
    · exact ih { e1 with stopped := some (i,some j1) } _ _ _ _ (T.step T1) (K1.same rfl rfl) (paid.step T1) q call
    · exact ih _ _ _ _ _ (T.step T1) K1 (paid.step T1) q call

/-- One rewritten body. -/
private theorem rewritten (paid : Prices O a g) (live : O i) (T : Pass S N Q g0 g m) (K : Kept S N Shut g e)
    (plans : ∀ x ∈ s.plans.val, Q x.parameters)
    (low : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N)
    (call : rewrite.Rewrites.body e g m sc s i x = .ok (f,h,u,y)) :
    Pass S N Q g0 h u ∧ Kept S N Shut h f ∧ Prices O a h := by
  unfold rewrite.Rewrites.body at call
  obtain ⟨⟨e1,g1⟩,head,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨T1,K1⟩ := (prior% SourceRecordingBodies Configured.SourceRecording.Pass.install) T K plans head
  have p1 := install paid live head
  simp only [fetch,bind_ok,deref_val] at call
  split at call
  · obtain ⟨l,_,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨g2,loop,call⟩ := returned call
    obtain ⟨g3,publish,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨T2,G2,p2⟩ := published0 _ _ _ _ _ (rest_start _) T1 p1 loop
    obtain ⟨T3,G3⟩ := T2.publish publish
    exact ⟨T3,K1.grow (G2.trans G3).any,p2.publish T2.placed publish⟩
  · rename_i v here
    obtain ⟨⟨e2,g2,m2,x2⟩,walk,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨T2,K2,p2⟩ := occurrences (low v (List.mem_of_getElem? here)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ T1 K1 p1 _ walk
    obtain ⟨l,_,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨g3,loop,call⟩ := returned call
    obtain ⟨g4,publish,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨T3,G3,p3⟩ := published2 _ _ _ _ _ (rest_start _) T2 p2 loop
    obtain ⟨T4,G4⟩ := T3.publish publish
    exact ⟨T4,K2.grow (G3.trans G4).any,p3.publish T3.placed publish⟩

private theorem process {v w : Applied.State} {ids}
    (path : Applied.Process sc fs s v ids w) (inside : ∀ i ∈ ids, O i)
    (low : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N)
    (T : Pass S N SourceRecording.Any g0 v.program v.map)
    (K : Kept S N Shut v.program v.log) (paid : Prices O a v.program)
    (empty : Priced g0 0#usize 0) : Prices O a w.program := by
  induction path with
  | nil => exact paid
  | skipped _ _ _ ih => exact ih (fun _ h => inside _ (.tail _ h)) T K paid
  | @cons v i rest z spent r g m b next level _ _ _ write convert _ ih =>
    obtain ⟨T1,K1,p1⟩ := rewritten paid (inside i List.mem_cons_self) T K (fun _ _ => trivial) low write
    obtain ⟨T2,G⟩ :=
      (prior% SourceRecordingBodies Configured.SourceRecording.Pass.alias) T1 convert
    have zero := empty.keep (h := g) (fun _ _ => T1.longer.rows _ _ not_false)
    exact ih (fun _ h => inside _ (.tail _ h)) T2 (K1.grow G.any)
      (p1.alias (inside i List.mem_cons_self) zero convert)

theorem rewriting {z meter log}
    (P : Sited S N Shut g m) (blank : Row S N Shut g 0#usize)
    (empty : Priced g 0#usize 0) (low : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N)
    (order : ∀ i ∈ s.system.order.val, O i)
    (start : Prices O a g) (new : rewrite.Rewrites.empty = .ok log)
    (path : Applied.Process sc fs s ⟨g,m,meter,log⟩ s.system.order.val z) :
    Prices O a z.program := by
  refine process path order low (.start P blank) ?_ start empty
  unfold rewrite.Rewrites.empty at new
  obtain ⟨_,_,new⟩ := returned new
  obtain ⟨_,_,new⟩ := returned new
  obtain ⟨t,table,new⟩ := returned new
  obtain ⟨_,_,new⟩ := returned new
  cases Result.ok_injective new
  unfold catalog.Table.new at table
  obtain ⟨_,_,table⟩ := returned table
  cases Result.ok_injective table
  exact ⟨by simp,by simp⟩

end RustM4.Configured.SourceClauseArrival

import Proofs.M4.SourceSealingRuns

/-! The marking of positions writes one flag of the uses and nothing else. This holds for every run
that returns, so no state is needed. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root Runs

variable {g : graph.Graph} {c d e : signature.Selection} {y z : signature.System}

theorem Flagged.refl (c : signature.Selection) : Flagged c c := ⟨rfl,rfl⟩

theorem Flagged.trans (x : Flagged c d) (y : Flagged d e) : Flagged c e :=
  ⟨by rw [y.1,x.1],y.2.trans x.2⟩

private instance : Chained Flagged := ⟨Flagged.trans⟩

/-- The same for the system alone. -/
private def Tuned (y z : signature.System) : Prop := z = {y with uses := z.uses} ∧
  z.uses.val.map (fun u => {u with spread_requires_call := false}) =
    y.uses.val.map fun u => {u with spread_requires_call := false}

private theorem Tuned.flagged (h : Tuned c.system y) : Flagged c {c with system := y} :=
  ⟨congrArg (fun z => ({c with system := z} : signature.Selection)) h.1,h.2⟩

/-- One use is read, and any other may take its place. -/
theorem at_known {n : graph.Node} {u : signature.Use} (read : y.uses.val[n.val]? = some u) :
    signature.System.at y n = .ok (u,fun v => {y with uses := RustM3.write y.uses n v}) := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice signature.Use)
      y.uses.slice n = .ok (y.uses.val[n.val]?,y.uses.slice.set_opt n) := RustM3.update _ _
  simp [signature.System.at,lift,alloc.vec.Vec.deref_mut,write,read]
  rfl

/-- One use that was read, and the writing of it. -/
theorem at_ran {n : graph.Node} {u : signature.Use} {back : signature.Use → signature.System}
    (run : signature.System.at y n = .ok (u,back)) : y.uses.val[n.val]? = some u ∧
      back = fun v => {y with uses := RustM3.write y.uses n v} := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice signature.Use)
      y.uses.slice n = .ok (y.uses.val[n.val]?,y.uses.slice.set_opt n) := RustM3.update _ _
  cases read : y.uses.val[n.val]? with
  | none => simp [signature.System.at,lift,alloc.vec.Vec.deref_mut,write,read] at run
  | some x =>
    cases Result.ok_injective ((at_known read).symm.trans run)
    exact ⟨rfl,rfl⟩

private theorem tuned_write {n : graph.Node} {u : signature.Use} (read : y.uses.val[n.val]? = some u) (b : Bool) :
    Tuned y {y with uses := RustM3.write y.uses n {u with spread_requires_call := b}} := by
  refine ⟨rfl,?_⟩
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp read
  dsimp only
  rw [RustM3.write_val,List.map_set]
  refine List.ext_getElem (by simp) fun i h h' => ?_
  simp only [List.getElem_set,List.getElem_map]
  split
  · subst_vars; rfl
  · rfl

private theorem slot_loop_flags : ∀ p y,
    Returns (fun x => Tuned y x.2) (signature.roles.markers.Cursor.slot_loop p y) := by
  apply signature.roles.markers.Cursor.slot_loop.fixpoint_induct
    (motive := fun loop => ∀ p y, Returns (fun x => Tuned y x.2) (loop p y))
  · frame_admissible
  · intro loop ih p y v run
    obtain ⟨⟨o,q⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    | some n =>
      obtain ⟨⟨u,back⟩,ask,run⟩ := returned run
      obtain ⟨read,rfl⟩ := at_ran ask
      have one := tuned_write read true
      have rest := ih _ _ v run
      exact ⟨by rw [rest.1],rest.2.trans one.2⟩

local macro "flag_step" : tactic => `(tactic| first
  | (apply finished; exact Flagged.refl _)
  | run_step)

private theorem slot_tells (k g r c p n i) : Tells Flagged c (signature.roles.markers.Cursor.slot k g r c p n i) := by
  have loop : ∀ {β : Type} [Leaves β] (q : walk.Pending graph.Node)
      (next : walk.Pending graph.Node × signature.System → Result β),
      (∀ x, Tuned c.system x.2 → Tells Flagged c (next x)) →
      Tells Flagged c (Aeneas.Std.bind (signature.roles.markers.Cursor.slot_loop q c.system) next) := by
    intro β _ q next h v run
    obtain ⟨x,go,last⟩ := returned run
    exact h x (slot_loop_flags _ _ x go) v last
  unfold signature.roles.markers.Cursor.slot
  repeat' first
    | (apply loop; rintro ⟨q,y⟩ tuned)
    | (apply finished; exact Tuned.flagged ‹_›)
    | flag_step

theorem slot_flags {k k' : signature.roles.markers.Cursor} {r : signature.roles.References}
    {p : signature.roles.potential.Potential} {n : graph.Node} {i : Usize} {b : Bool}
    (run : signature.roles.markers.Cursor.slot k g r c p n i = .ok (b,k',d)) : Flagged c d :=
  slot_tells _ _ _ _ _ _ _ _ run

private theorem scan_loop0_flags (g s f t p) : ∀ it k c i b,
    Tells Flagged c (signature.roles.markers.Cursor.scan_loop0 it k g s f t c p i b) := by
  apply signature.roles.markers.Cursor.scan_loop0.fixpoint_induct g s f t p
    (motive := fun loop => ∀ it k c i b, Tells Flagged c (loop it k c i b))
  · frame_admissible
  · intro loop ih it k c i b
    dsimp only
    repeat' first | apply ih | apply slot_tells | flag_step

private theorem scan_loop1_flags (g s f t p) : ∀ it k c i b,
    Tells Flagged c (signature.roles.markers.Cursor.scan_loop1 it k g s f t c p i b) := by
  apply signature.roles.markers.Cursor.scan_loop1.fixpoint_induct g s f t p
    (motive := fun loop => ∀ it k c i b, Tells Flagged c (loop it k c i b))
  · frame_admissible
  · intro loop ih it k c i b
    dsimp only
    repeat' first | apply ih | apply slot_tells | flag_step

private theorem scan_flags (k g r c p x) : Tells Flagged c (signature.roles.markers.Cursor.scan k g r c p x) := by
  unfold signature.roles.markers.Cursor.scan
  repeat' first | apply scan_loop0_flags | apply scan_loop1_flags | flag_step

private theorem sensitive_tells (c g r p n) :
    Tells Flagged c (signature.roles.markers.Selection.sensitive c g r p n) := by
  unfold signature.roles.markers.Selection.sensitive
  repeat' first | apply scan_flags | flag_step

theorem sensitive_flags {r : signature.roles.References} {p : signature.roles.potential.Potential} {n : graph.Node}
    (run : signature.roles.markers.Selection.sensitive c g r p n = .ok d) : Flagged c d :=
  sensitive_tells _ _ _ _ _ _ run

private theorem body_loop_flags (g p i s f t) : ∀ c j,
    Tells Flagged c (signature.roles.markers.Selection.sensitive_body_loop c g p i s f t j) := by
  apply signature.roles.markers.Selection.sensitive_body_loop.fixpoint_induct g p i s f t
    (motive := fun loop => ∀ c j, Tells Flagged c (loop c j))
  · frame_admissible
  · intro loop ih c j
    dsimp only
    repeat' first | apply ih | apply sensitive_tells | flag_step

theorem body_flags (c g s f t p i) :
    Returns (Flagged c) (signature.roles.markers.Selection.sensitive_body c g s f t p i) := by
  intro v run
  unfold signature.roles.markers.Selection.sensitive_body at run
  obtain ⟨x,go,last⟩ := returned run
  cases Result.ok_injective last
  exact body_loop_flags _ _ _ _ _ _ _ _ x go

private theorem marked_loop_flags (g s p v v1 b i i1 i2 i3 i4 o b1 t q) : ∀ c j,
    Tells Flagged c (signature.roles.markers.Selection.marked_loop c g s p v v1 b i i1 i2 i3 i4 o b1 t q j) := by
  apply signature.roles.markers.Selection.marked_loop.fixpoint_induct g s p v v1 b i i1 i2 i3 i4 o b1 t q
    (motive := fun loop => ∀ c j, Tells Flagged c (loop c j))
  · frame_admissible
  · intro loop ih c j
    have body : ∀ i f, Tells Flagged c (signature.roles.markers.Selection.sensitive_body c g s f t q i) :=
      fun i f => body_flags c g s f t q i
    dsimp only
    repeat' first | apply ih | apply body | flag_step

/-- Marking changes only the flag that a spread argument needs a call. -/
theorem marked_flags {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {m u : budget.Meter}
    (run : signature.roles.markers.Selection.marked c g s f t m = .ok (d,u)) : Flagged c d := by
  unfold signature.roles.markers.Selection.marked at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨b,m1⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨p,m2⟩,_,run⟩ := returned run
      obtain ⟨x,go,last⟩ := returned run
      cases Result.ok_injective last
      exact marked_loop_flags _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x go
    · cases Result.ok_injective run
      exact .refl c
  · cases Result.ok_injective run
    exact .refl c

end RustM4.Configured.SourceSealing

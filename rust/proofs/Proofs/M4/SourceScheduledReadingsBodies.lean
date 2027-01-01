import Proofs.M4.SourceScheduledReadingsRows

/-! The text of one body. Every output row starts one walk, and a container
keeps the expressions that it has expanded. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored
open exposure.clause (Clause Piece Part)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {c d : Clause} {P e r k m M : Nat} {i j : Usize} {id : graph.Instance} {n : graph.Node}

theorem Clear.see (h : Clear g P e r k c) {u : scope.Index Unit} (ok : Aligned u)
    (size : u.entries.val.length + left c.paths.clock ≤ Usize.max) :
    Clear g P e r k {c with seen := u} := {h with seen := ⟨ok,size⟩}

private theorem rows_loop (h : Mapped p g s f map) (sign : Signed p f) {F : Nat}
    (few : ∀ j, fan g j ≤ F) (wide : M ≤ Usize.max) {t : exposure.clause.Text}
    (low : t.site.val < p.bodies.val.length) : ∀ N (w : walk.Pending graph.Node) (c : Clause) m,
      left c.paths.clock < N → Clear g P e r k c → Pile (Stored g) M m w →
        m + F * left c.paths.clock ≤ M →
          Clause.rows_loop w c g s f map t ⦃ d => Clear g P e r k d ⦄ := by
  intro N
  induction N with
  | zero => intro w c m bad; omega
  | succ N ih =>
    intro w c m fuel ok pile room
    rw [Clause.rows_loop.eq_def]
    go pile.pop_runs as ⟨o,w1⟩ ⟨_,each⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl ok
    | some n =>
      obtain ⟨inside,d,same,rest⟩ := each n rfl
      dsimp only
      go spend_runs c.paths.clock as ⟨b,m1⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      split
      case isFalse => exact returns rfl (ok.tick (m := m1) (u := 0) (by omega))
      next paid =>
      have less := less paid
      have size := ok.seen.2
      have here := few n.val
      have pay : ∀ x, x ≤ left m1 → F * x + F ≤ F * left c.paths.clock := fun x le => by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left F (by omega)
      have now := pay _ le_rfl
      go insert_any ok.seen.1 t.container n () (by omega) as ⟨b1,u⟩ ⟨fine,old,new⟩
      simp only [uncurry_apply_pair]
      cases b1 with
      | false =>
        cases old rfl
        simp only [Bool.false_eq_true,↓reduceIte]
        exact ih w1 _ d (by dsimp only; omega) (ok.tick (m := m1) (u := 0) (by omega)) rest
          (by dsimp only; omega)
      | true =>
        obtain ⟨_,entries,_⟩ := new rfl
        simp only [↓reduceIte]
        have tall : u.entries.val.length = c.seen.entries.val.length + 1 := by
          rw [entries]
          simp
        have rich : Clear g P e r (k+2)
            {c with seen := u, paths := {c.paths with clock := m1}} :=
          (ok.tick (m := m1) (u := 1) (by omega)).see fine (by dsimp only; omega)
        go expression_runs h sign rich (t := t) low inside rest (by omega) wide
          as ⟨z,w2⟩ ⟨⟨fine1,on⟩,l,le1,more⟩
        simp only [uncurry_apply_pair]
        have fewer := on.left
        dsimp only at fewer
        have next := pay _ fewer
        exact ih w2 z l (by omega) fine1 more (by omega)

theorem rows_runs (h : Mapped p g s f map) (sign : Signed p f) (broad : Broad g)
    (ok : Clear g P e r k c) {t : exposure.clause.Text}
    (low : t.site.val < p.bodies.val.length) (inside : Stored g n) :
    Clause.rows c g ⟨s,f,map⟩ t n ⦃ d => Clear g P e r k d ⦄ := by
  obtain ⟨F,few,wide⟩ := broad
  unfold Clause.rows
  go pile_new (Stored g) (1 + F * 171798708224) as w none
  go none.push_runs inside (by omega) wide as w one
  have := Nat.mul_le_mul_left F ok.paid
  exact rows_loop h sign few wide low _ w c (0+1) (Nat.lt_succ_self _) ok one (by omega)

/-- Every copy of the output loop walks the rows in order. -/
private theorem written_steps (h : Mapped p g s f map) (sign : Signed p f)
    (broad : Broad g) {t : exposure.clause.Text}
    (low : t.site.val < p.bodies.val.length)
    {L : core.slice.iter.Iter graph.Node → Clause → Result Clause}
    (step : ∀ it c, L it c = (do
      let (o,jt) ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => .ok c
      | some n =>
        let d ← Clause.rows c g ⟨s,f,map⟩ t n
        L jt d)) :
    ∀ (xs : List graph.Node) it c, Rest it xs → (∀ x ∈ xs, Stored g x) → Clear g P e r k c →
      L it c ⦃ d => Clear g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [step,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    rw [step,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go rows_runs h sign broad ok (t := t) low (all x List.mem_cons_self) as d next
    exact ih jt d later (fun y hit => all y (List.mem_cons_of_mem _ hit)) next

theorem written_runs (h : Mapped p g s f map) (sign : Signed p f) (broad : Broad g)
    (ok : Clear g P e r k c) {t : exposure.clause.Text}
    (low : t.site.val < p.bodies.val.length) (inner : t.container.val < p.bodies.val.length) :
    Clause.written c g ⟨s,f,map⟩ t ⦃ d => Clear g P e r k d ⦄ := by
  unfold Clause.written
  go h.body inner as b ⟨read,fields⟩
  go h.property h.directive as q _
  go holding_runs h.toView inner q.name as b1 _
  split
  · obtain ⟨d,run,fine,_⟩ := finishes (changed_runs ok t.reader.value)
    exact returns run fine
  obtain ⟨_,out,_,_,target,_⟩ := fields
  have each : ∀ {L : core.slice.iter.Iter graph.Node → Clause → Result Clause}, (∀ it c, L it c = (do
      let (o,jt) ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => .ok c
      | some n =>
        let d ← Clause.rows c g ⟨s,f,map⟩ t n
        L jt d)) → (do
      let ys ← graph.Graph.bundle_items g b.output
      let it ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter ys
      L it c) ⦃ d => Clear g P e r k d ⦄ := by
    intro L step
    go bundle_runs out as ys ⟨zs,row,list⟩
    go slice_runs ys as it rest
    rw [list] at rest
    exact written_steps h sign broad low step zs.val it c rest
      (h.rows zs (List.mem_of_getElem? row)) ok
  cases eq : b.kind <;> rw [eq] at target
  case Alias x y z =>
    dsimp only
    exact rows_runs h sign broad ok low target
  case Inferred => exact each fun it c => Clause.written_loop0.eq_def ..
  case Written => exact each fun it c => Clause.written_loop1.eq_def ..
  case Branch => exact each fun it c => Clause.written_loop2.eq_def ..
  case Family => exact each fun it c => Clause.written_loop3.eq_def ..
  case Native => exact each fun it c => Clause.written_loop4.eq_def ..

end RustM4.Configured.SourceScheduledReadings

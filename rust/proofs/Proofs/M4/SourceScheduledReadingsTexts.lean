import Proofs.M4.SourceScheduledReadingsClause

/-! What one name brings into the clause reader. The walks along the levels
pay for each step, and every paid step brings at most two edges. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open exposure.clause (Clause Piece Part)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {c d : Clause} {P e r k : Nat} {i j : Usize} {id : graph.Instance} {n : graph.Node}

/-- `n` changed parts still wait for their readers. -/
structure Waits (c : Clause) (n : Nat) : Prop where
  pile : Pile (fun _ : Part => True) Usize.max n c.work
  few : n + still c ≤ c.changes.val.length

theorem Clear.changed (h : Clear g P e r k c) {v : alloc.vec.Vec Bool} {w : walk.Pending Part}
    (size : v.val.length = c.changes.val.length) {n : Nat}
    (waits : Waits {c with changes := v, work := w} n) :
    Clear g P e r k {c with changes := v, work := w} :=
  {h with
    twin := h.twin.trans size.symm
    parts := by have := h.parts; dsimp only; omega
    work := ⟨n,waits.pile,waits.few⟩}

/-- A part changes once, and then it waits once. -/
theorem change_runs (h : Clear g P e r k c) (i : Part) :
    Clause.change c i ⦃ d => Clear g P e r k d ∧ Later c d ∧ d.readers = c.readers ∧
      ∀ n, Waits c n → ∃ m, Waits d m ∧ m + 2 * still d ≤ n + 2 * still c ⦄ := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
      c.changes.slice i = .ok (c.changes.val[i.val]?,c.changes.slice.set_opt i) := RustM3.update _ _
  obtain ⟨n0,pile0,few0⟩ := h.work
  have w0 : Waits c n0 := ⟨pile0,few0⟩
  rcases Nat.lt_or_ge i.val c.changes.val.length with low | high
  · have read := List.getElem?_eq_getElem low
    have all : (RustM3.write c.changes i true).val = c.changes.val.set i.val true :=
      RustM3.write_val ..
    have size : (RustM3.write c.changes i true).val.length = c.changes.val.length := by
      rw [all,List.length_set]
    have count := List.count_set (a := true) (b := false) low
    cases slot : c.changes.val[i.val] with
    | true =>
      have same : ((RustM3.write c.changes i true).val.count false) = c.changes.val.count false := by
        rw [all,count,slot]
        simp
      have keep : ∀ n, Waits c n → Waits {c with changes := RustM3.write c.changes i true} n :=
        fun n w => ⟨w.pile,by have := w.few; simp only [still] at this ⊢; rw [same,size]; exact this⟩
      refine returns (x := {c with changes := RustM3.write c.changes i true}) ?_
        ⟨h.changed (w := c.work) size (keep n0 w0),⟨rfl,le_rfl⟩,rfl,
          fun n w => ⟨n,keep n w,by simp only [still]; rw [same]⟩⟩
      simp [Clause.change,lift,alloc.vec.Vec.deref_mut,write,read,slot]
      rfl
    | false =>
      have some_ : 0 < c.changes.val.count false :=
        List.count_pos_iff.mpr (slot ▸ List.getElem_mem low)
      have same : ((RustM3.write c.changes i true).val.count false) + 1 =
          c.changes.val.count false := by
        rw [all,count,slot]
        simp
        omega
      have top := h.parts
      have fit : n0 < Usize.max := by simp only [still] at few0; omega
      obtain ⟨w,push,_⟩ := finishes (pile0.push_runs (y := i) trivial fit le_rfl)
      have keep : ∀ n, Waits c n →
          Waits {c with changes := RustM3.write c.changes i true, work := w} (n+1) := by
        intro n old
        have few := old.few
        simp only [still] at few
        obtain ⟨w',push',next⟩ := finishes (old.pile.push_runs (y := i) trivial (by omega) le_rfl)
        cases Result.ok_injective (push.symm.trans push')
        exact ⟨next,by simp only [still]; rw [size]; omega⟩
      refine returns (x := {c with changes := RustM3.write c.changes i true, work := w}) ?_
        ⟨h.changed size (keep n0 w0),⟨rfl,le_rfl⟩,rfl,
          fun n old => ⟨n+1,keep n old,by simp only [still]; omega⟩⟩
      simp [Clause.change,lift,alloc.vec.Vec.deref_mut,write,read,slot,push]
      rfl
  · have same := RustM3.Slots.untouched c.changes i
    refine returns (x := c) ?_ ⟨h,.refl c,rfl,fun n w => ⟨n,w,le_rfl⟩⟩
    simp [Clause.change,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_none high]
    rw [same]

/-- The part of `change_runs` that most callers need. -/
theorem changed_runs (h : Clear g P e r k c) (i : Part) :
    Clause.change c i ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  obtain ⟨d,run,ok,on,_⟩ := finishes (change_runs h i)
  exact returns run ⟨ok,on⟩

theorem known_runs (h : Clear g P e r k c) (id : graph.Instance) :
    Clause.known c id ⦃ _ => True ⦄ := by
  unfold Clause.known
  go index_runs h.pieces.aligned id 0#usize as o _
  quick

theorem opened_runs (h : Clear g P e r k c) (id : graph.Instance) :
    Clause.opened c id ⦃ o => o = none ∨ ∃ q, o = some q ∧ Entry c.targets id 0#usize q ⦄ := by
  unfold Clause.opened
  go index_runs h.targets.aligned id 0#usize as o hit
  cases o with
  | none => exact returns rfl (.inl rfl)
  | some q => exact returns rfl (.inr ⟨q,rfl,hit q rfl⟩)

theorem list_runs (h : Clear g P e r k c) (id : graph.Instance) :
    Clause.list c id ⦃ _ => True ⦄ := by
  unfold Clause.list
  go index_runs h.lists.aligned id 0#usize as o _
  quick

theorem infers_runs (h : View p g s f) (low : id.val < p.bodies.val.length) :
    exposure.clause.infers g id ⦃ _ => True ⦄ := by
  unfold exposure.clause.infers
  go h.body low as b _
  quick

/-- A level of the walk upward. -/
def Inner (p : graph.Graph) (o : Option graph.Instance) : Prop :=
  ∀ i, o = some i → i.val < p.bodies.val.length

private theorem lookup_loop (h : View p g s f) (w : graph.Name) (q : Piece) :
    ∀ N (o : Option graph.Instance) (c : Clause), left c.paths.clock < N → Inner p o →
      Clear g P e r k c →
        Clause.lookup_loop o c s w q ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  intro N
  induction N with
  | zero => intro o c bad; omega
  | succ N ih =>
    intro o c fuel inner ok
    rw [Clause.lookup_loop.eq_def]
    cases o with
    | none => exact returns rfl ⟨ok,.refl c⟩
    | some i =>
      have low := inner i rfl
      dsimp only
      go spend_runs c.paths.clock as ⟨b,m⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      have same := later_tick (c := c) le
      have plain := ok.tick (m := m) (u := 0) (by omega)
      split
      case isFalse => exact returns rfl ⟨plain,same⟩
      next paid =>
      have less := less paid
      have rich := ok.tick (m := m) (u := 1) (by omega)
      have next : ∀ (o : Option graph.Instance) (d : Clause), Inner p o → Clear g P e r k d →
          Later {c with paths := {c.paths with clock := m}} d →
          Clause.lookup_loop o d s w q ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
        intro o d inner ok on
        have fuel' := on.left
        dsimp only at fuel'
        obtain ⟨z,run,ok',on'⟩ := finishes (ih o d (by omega) inner ok)
        exact returns run ⟨ok',(same.trans on).trans on'⟩
      have stop : Inner p none := fun _ no => by cases no
      go level_runs h.ground low as l ⟨read,_⟩
      have up : Inner p l.parent := fun j eq => parent_low h.ground low read eq
      split
      · exact next _ _ stop plain (.refl _)
      go opened_runs plain i as o _
      cases o with
      | none => exact next _ _ up plain (.refl _)
      | some t =>
        dsimp only
        go index_runs plain.modules.aligned i 0#usize as o _
        split
        · go changed_runs plain q.value as d ⟨ok1,on1⟩
          exact next _ _ stop ok1 on1
        · go between_runs rich t q true as d ⟨ok1,on1⟩
          go index_runs ok1.provided.1 i w as o _
          split
          · exact next _ _ stop ok1 on1
          · exact next _ _ up ok1 on1

theorem lookup_runs (h : View p g s f) (ok : Clear g P e r k c) (low : id.val < p.bodies.val.length)
    (w : graph.Name) (q : Piece) :
    Clause.lookup c s id w q ⦃ d => Clear g P e r k d ∧ Later c d ⦄ :=
  lookup_loop h w q _ _ c (Nat.lt_succ_self _) (fun _ same => by cases same; exact low) ok

private theorem parameter_loop (h : View p g s f) (w : graph.Name) (q : Piece) :
    ∀ N (o : Option graph.Instance) (c : Clause) (t : Option Part), left c.paths.clock < N →
      Inner p o → Clear g P e r (k+1) c →
        Clause.parameter_loop o c g s w q t ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  intro N
  induction N with
  | zero => intro o c t bad; omega
  | succ N ih =>
    intro o c t fuel inner ok
    rw [Clause.parameter_loop.eq_def]
    cases o with
    | none =>
      cases t with
      | none => exact returns rfl ⟨ok.weaken le_rfl (Nat.le_succ k),.refl c⟩
      | some t => exact edge_runs ok t q.value
    | some i =>
      have low := inner i rfl
      dsimp only
      go spend_runs c.paths.clock as ⟨b,m⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      have same := later_tick (c := c) le
      have plain := ok.tick (m := m) (u := 0) (by omega)
      split
      case isFalse => exact returns rfl ⟨plain.weaken le_rfl (Nat.le_succ k),same⟩
      next paid =>
      have less := less paid
      have next : ∀ (o : Option graph.Instance) (t : Option Part), Inner p o →
          Clause.parameter_loop o {c with paths := {c.paths with clock := m}} g s w q t
            ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
        intro o t inner
        obtain ⟨z,run,ok',on'⟩ := finishes
          (ih o {c with paths := {c.paths with clock := m}} t (by dsimp only; omega) inner plain)
        exact returns run ⟨ok',same.trans on'⟩
      have stop : Inner p none := fun _ no => by cases no
      go level_runs h.ground low as l ⟨read,_⟩
      have up : Inner p l.parent := fun j eq => parent_low h.ground low read eq
      split
      · exact next _ _ stop
      refine via (fun _ => True) ?_ fun o _ => ?_
      · unfold scope.Scopes.binding
        go level_runs h.ground low as l _
        dsimp only
        go index_runs h.ground.captures l.signature w as o _
        cases o with
        | none =>
          dsimp only
          go index_runs h.ground.inferred i w as o _
          quick
        | some _ => quick
      split
      · go infers_runs h low as b _
        split
        · go list_runs plain i as t _
          exact next _ _ stop
        · exact next _ _ stop
      · exact next _ _ up

theorem parameter_runs (h : View p g s f) (ok : Clear g P e r (k+1) c)
    (low : id.val < p.bodies.val.length) (w : graph.Name) (q : Piece) :
    Clause.parameter c g s id w q ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  unfold Clause.parameter
  go list_runs ok id as t _
  exact parameter_loop h w q _ _ c t (Nat.lt_succ_self _) (fun _ same => by cases same; exact low) ok

/-- What a name reads beyond its direct member. -/
private theorem outer_runs (h : View p g s f) (ok : Clear g P e r (k+1) c)
    (low : id.val < p.bodies.val.length) (w : graph.Name) (q : Piece) : (do
      let o ← Clause.list c id
      let (c1,q1) ← match o with
        | none => .ok (c,q)
        | some t => do
          let c2 ← Clause.edge c t q.value
          .ok (c2,q)
      Clause.lookup c1 s id w q1) ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  go list_runs ok id as t _
  refine via (fun x : Clause × Piece => Clear g P e r k x.1 ∧ Later c x.1) ?_ fun x hit => ?_
  · cases t with
    | none => exact returns rfl ⟨ok.weaken le_rfl (Nat.le_succ k),.refl c⟩
    | some t =>
      dsimp only
      go edge_runs ok t q.value as d hit
      exact returns rfl hit
  · obtain ⟨d,q1⟩ := x
    obtain ⟨one,on⟩ := hit
    simp only [uncurry_apply_pair]
    obtain ⟨z,run,two,on'⟩ := finishes (lookup_runs h one low w q1)
    exact returns run ⟨two,on.trans on'⟩

/-- The owner of a recorded parameter is a stored body. -/
def Signed (p : graph.Graph) (f : «structure».Facts) : Prop :=
  ∀ r ∈ f.references.val, ∀ o, r.resolution = .Parameter o → o.val < p.bodies.val.length

private theorem selected_runs (h : Mapped p g s f map) (sign : Signed p f) (low : Stored g n) :
    exposure.paths.selection f map n ⦃ r => Selected p r ∧
      ∀ o, r = .Parameter o → o.val < p.bodies.val.length ⦄ := by
  unfold exposure.paths.selection
  go h.source_runs low as o found
  cases o with
  | none => exact returns rfl ⟨trivial,by simp⟩
  | some raw =>
    obtain ⟨y,read⟩ : ∃ y, f.references.val[raw.val]? = some y :=
      ⟨_,List.getElem?_eq_getElem (h.held.references ▸ (found raw rfl).1)⟩
    have mem := List.mem_of_getElem? read
    dsimp only
    have run : «structure».Facts.reference f raw = .ok y := by
      simp [«structure».Facts.reference,fetch,read]
    rw [run,bind_ok]
    exact returns rfl ⟨(h.held.refers _ mem).resolution,sign _ mem⟩

theorem name_runs (h : Mapped p g s f map) (sign : Signed p f) (ok : Clear g P e r (k+2) c)
    (low : id.val < p.bodies.val.length) (inside : Stored g n) (q : Piece) (through : Bool) :
    Clause.name c g ⟨s,f,map⟩ id n q through ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  have idle : Clear g P e r k c := ok.weaken le_rfl (by omega)
  have one : Clear g P e r (k+1) c := ok.weaken le_rfl (by omega)
  unfold Clause.name
  go stored_runs inside as b read
  cases eq : b.term
  case Read w =>
    dsimp only
    go selected_runs h sign inside as t ⟨sel,owned⟩
    cases t
    case Direct m =>
      dsimp only
      go h.property sel as y ⟨_,_⟩
      go known_runs ok y.body as o _
      cases o with
      | none => exact returns rfl ⟨idle,.refl c⟩
      | some t => exact between_runs ok t q through
    case Parameter owner =>
      dsimp only
      go infers_runs h.toView (owned owner rfl) as b _
      split
      · go list_runs ok owner as o _
        cases o with
        | none => exact returns rfl ⟨idle,.refl c⟩
        | some t => exact edge_runs (k := k) one t q.value
      · exact returns rfl ⟨idle,.refl c⟩
    all_goals exact outer_runs h.toView one low w q
  all_goals exact returns rfl ⟨idle,.refl c⟩

theorem reading_runs (h : Mapped p g s f map) (sign : Signed p f) (ok : Clear g P e r (k+2) c)
    {t : exposure.clause.Text} (low : t.site.val < p.bodies.val.length) (inside : Stored g n) (through : Bool) :
    Clause.reading c g ⟨s,f,map⟩ t n through ⦃ d => Clear g P e r k d ∧ Later c d ⦄ := by
  unfold Clause.reading
  refine via (fun x : Clause × Piece => Clear g P e r (k+2) x.1 ∧ Later c x.1) ?_ fun x hit => ?_
  · split
    · go changed_runs ok t.reader.value as d hit
      exact returns rfl hit
    · exact returns rfl ⟨ok,.refl c⟩
  · obtain ⟨d,q⟩ := x
    obtain ⟨one,on⟩ := hit
    simp only [uncurry_apply_pair]
    obtain ⟨z,run,two,on'⟩ := finishes (name_runs h sign one low inside q through)
    exact returns run ⟨two,on.trans on'⟩

end RustM4.Configured.SourceScheduledReadings

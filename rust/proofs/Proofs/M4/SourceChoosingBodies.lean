import Proofs.M4.SourceChoosingRecord

/-! Every row of a body is walked once, and the nodes met on the way are
kept for the body. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {c : signature.Selection}

/-- The rows of every level hold trees, and all of them together are bounded. -/
structure Planted (g : graph.Graph) (s : scope.Scopes) (t : overlay.Map) (R : graph.Node → Prop)
    (W : graph.Instance → Nat) : Prop where
  rows : ∀ (i : graph.Instance) (v : scope.Level), s.levels.val[i.val]? = some v → ∃ w : scope.Row → Nat,
    (∀ x ∈ v.written.val, ∃ p, t.places.val[x.value.val]? = some p ∧ Tree g t R (w x) p.detected) ∧
      (v.written.val.map w).sum ≤ W i
  total : ∀ xs : List graph.Instance, xs.Nodup → (xs.map W).sum ≤ 134217728

theorem rows_runs (w : World g s f t R) (q : Lists g) {i : graph.Instance} (low : i.val < g.bodies.val.length)
    {v : scope.Level} (level : s.levels.val[i.val]? = some v) {a : scope.Row → Nat}
    (trees : ∀ x ∈ v.written.val, ∃ p, t.places.val[x.value.val]? = some p ∧ Tree g t R (a x) p.detected) :
    ∀ (xs : List scope.Row) (j : Usize) (c : signature.Selection) (m : budget.Meter) (l : alloc.vec.Vec graph.Node),
      v.written.val.drop j.val = xs → Good g c → Stored g t R l →
      c.gates.entries.val.length + 4 * (xs.map a).sum ≤ Usize.max →
      l.val.length + 4 * (xs.map a).sum ≤ Usize.max →
      signature.equations.Selection.references_loop0 c g s f t i m l j ⦃ d u o => Good g d ∧ Kin c d ∧
        Later m u ∧ Stored g t R o ∧ d.gates.entries.val.length ≤ c.gates.entries.val.length + 4 * (xs.map a).sum ∧
        o.val.length ≤ l.val.length + 4 * (xs.map a).sum ⦄ := by
  have get : scope.Scopes.level s i = .ok v := (SourceScheduledTables.level_iff _).mpr level
  intro xs
  induction xs with
  | nil =>
    intro j c m l rest good stored room space
    rw [signature.equations.Selection.references_loop0.eq_def,get,bind_ok]
    have out : v.written.val[j.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      have := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at this
      omega
    simp only [deref_val,fetch,out,bind_ok]
    exact returns rfl ⟨good,.refl c,.refl m,stored,by simp,by simp⟩
  | cons x xs ih =>
    intro j c m l rest good stored room space
    rw [signature.equations.Selection.references_loop0.eq_def,get,bind_ok]
    have at_j : v.written.val[j.val]? = some x := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less : j.val < v.written.val.length := (List.getElem?_eq_some_iff.mp at_j).1
    have next := follows j less v.written.property
    simp only [deref_val,fetch,at_j,bind_ok,lift]
    obtain ⟨p,place,tree⟩ := trees x (List.mem_of_getElem? at_j)
    simp only [List.map_cons,List.sum_cons] at room space ⊢
    have spot : overlay.Map.at t x.value = .ok p := by
      simp [overlay.Map.at,deref_val,fetch,place]
    rw [spot,bind_ok]
    let r : signature.roles.References := ⟨s,f,t⟩
    step with row_role_ref (r := r) w low tree.kept as ⟨role,_⟩
    step with walk_runs (r := r) w q good tree role stored (by omega) (by omega) m as ⟨d,o,u,ok,kin,later,stored',asked,size⟩
    have pos := tree.pos
    step with ih (core.num.Usize.saturating_add j 1#usize) d u o (by
      rw [next,←List.tail_drop,rest]; rfl) ok stored' (by omega) (by omega)
      as ⟨d',u',o',ok',kin',later',stored2,asked',size'⟩
    exact ⟨ok',kin.trans kin',later.trans later',stored2,by omega,by omega⟩

/-- The walked nodes become reads of the equation, in order. -/
theorem records_runs {k : signature.Key} : ∀ (xs : List graph.Node) (it : Iter graph.Node) (y : signature.System)
    (u : scope.Index Unit), Rest it xs → (∀ n ∈ xs, n.val < g.nodes.val.length) → Fit g y →
      k.val < y.equations.val.length → Aligned u → u.entries.val.length + xs.length ≤ Usize.max →
      reads y + xs.length ≤ Usize.max →
      signature.equations.Selection.references_loop1 it y k u ⦃ z => Fit g z ∧ Alike y z ∧
        reads z ≤ reads y + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it y u rest stored fits low table room space
    rw [signature.equations.Selection.references_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨fits,.refl y,by simp⟩
  | cons n xs ih =>
    intro it y u rest stored fits low table room space
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room space ⊢
    rw [signature.equations.Selection.references_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with record_use fits low (stored n (by simp)) table (by omega) (by omega)
      as ⟨z,v,fits',near,table',size,sum⟩
    step with ih it' z v rest' (fun n h => stored n (by simp [h])) fits' (near.length ▸ low) table'
      (by omega) (by omega) as ⟨z',fits2,near2,sum2⟩
    exact ⟨fits2,near.trans near2,by omega⟩

theorem projected_low {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    signature.equations.projected g i ⦃ _b => True ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, g.bodies.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem low⟩
  unfold signature.equations.projected
  rw [(Admit.body_iff ..).mpr read,bind_ok]
  step*

attribute [scoped step] projected_low

/-- What the surveys so far may have added: the asked gates and the reads. -/
structure Room (c : signature.Selection) (a b : Nat) : Prop where
  gates : c.gates.entries.val.length ≤ a
  reads : reads c.system ≤ b

/-- The nodes kept for a body have trees, and their number is bounded. -/
def Filed (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (W : graph.Instance → Nat)
    (y : signature.System) : Prop :=
  ∀ (i : graph.Instance) v, y.rows.val[i.val]? = some v → Stored g t R v ∧ v.val.length ≤ 4 * W i

/-- Only uses, reads, kept nodes and gates differ. -/
def Near (c d : signature.Selection) : Prop :=
  d = {c with
    system := {c.system with uses := d.system.uses, equations := d.system.equations, rows := d.system.rows}
    gates := d.gates} ∧
  d.system.equations.val.map (fun e => (e.owner,e.own,e.link)) =
    c.system.equations.val.map fun e => (e.owner,e.own,e.link)

theorem Near.refl (c : signature.Selection) : Near c c := ⟨rfl,rfl⟩

theorem Near.trans {a b c : signature.Selection} (x : Near a b) (y : Near b c) : Near a c :=
  ⟨by rw [y.1,x.1],y.2.trans x.2⟩

/-- The kept nodes of one body may be replaced. -/
theorem file_runs {W : graph.Instance → Nat} {y : signature.System} (h : Fit g y) (filed : Filed g t R W y)
    (i : graph.Instance) {l : alloc.vec.Vec graph.Node} (stored : Stored g t R l) (few : l.val.length ≤ 4 * W i) :
    Fit g {y with rows := RustM3.write y.rows i l} ∧ Filed g t R W {y with rows := RustM3.write y.rows i l} := by
  refine ⟨⟨h.uses,h.signatures,by simpa [RustM3.write_val] using h.rows,h.known,h.callees,h.owners,h.reads⟩,?_⟩
  intro j v read
  by_cases same : j = i
  · subst same
    simp only [RustM3.write_val,List.getElem?_set] at read
    simp only [ite_true] at read
    split at read
    · cases Option.some.inj read
      exact ⟨stored,few⟩
    · cases read
  · refine filed j v ?_
    have other : i.val ≠ j.val := fun eq => same (UScalar.eq_of_val_eq eq).symm
    simpa only [RustM3.write_val,List.getElem?_set_ne other] using read

/-- The body has an equation of its own. -/
def Keyed (y : signature.System) (i : graph.Instance) : Prop :=
  ∃ k, y.signatures.val[i.val]? = some (.Known (.Equation k))

theorem key_known {y : signature.System} (h : Fit g y) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    signature.System.key y i ⦃ o => ∀ k, o = some k → k.val < y.equations.val.length ∧
      y.signatures.val[i.val]? = some (.Known (.Equation k)) ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, y.signatures.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem (h.signatures ▸ low : i.val < y.signatures.val.length)⟩
  unfold signature.System.key signature.System.signature
  simp only [deref_val,fetch,read,bind_ok]
  cases x with
  | Known t =>
    cases t with
    | Equation e =>
      exact returns rfl (fun _ eq => by cases eq; exact ⟨h.known _ (List.mem_of_getElem? read),rfl⟩)
    | External p => exact returns rfl (by simp)
  | Family f => exact returns rfl (by simp)
  | Absent => exact returns rfl (by simp)

/-- One body is surveyed. Only a body with an equation gets reads, at most `n` of them. -/
theorem references_runs (w : World g s f t R) (q : Lists g) {W : graph.Instance → Nat} (p : Planted g s t R W)
    {i : graph.Instance} (low : i.val < g.bodies.val.length) (good : Good g c) (filed : Filed g t R W c.system)
    {a b n : Nat} (room : Room c a b) (fit : a + 4 * W i ≤ Usize.max) (few : Keyed c.system i → 4 * W i ≤ n)
    (space : b + n ≤ Usize.max) (m : budget.Meter) :
    signature.equations.Selection.references c g s f t i m ⦃ d u => Good g d ∧ Filed g t R W d.system ∧
      Near c d ∧ Later m u ∧ Room d (a + 4 * W i) (b + n) ⦄ := by
  unfold signature.equations.Selection.references
  step with projected_low low as ⟨skip⟩
  split
  · exact returns rfl ⟨good,filed,.refl c,.refl m,by have := room.gates; omega,by have := room.reads; omega⟩
  obtain ⟨v,level⟩ : ∃ v, s.levels.val[i.val]? = some v := ⟨_,List.getElem?_eq_getElem (w.levels ▸ low)⟩
  obtain ⟨e,trees,sum⟩ := p.rows i v level
  have gates := room.gates
  have many := room.reads
  step with rows_runs w q low level trees v.written.val 0#usize c m (alloc.vec.Vec.new graph.Node) (by simp) good
    (by intro n mem; simp at mem) (by omega) (by simp; omega) as ⟨c1,m1,l,ok,kin,later,stored,asked,size⟩
  have fits := ok.system
  have same : c1.system.equations = c.system.equations ∧ c1.system.rows = c.system.rows ∧
      c1.system.signatures = c.system.signatures := by
    rw [kin]; exact ⟨rfl,rfl,rfl⟩
  have old : reads c1.system = reads c.system := by unfold reads; rw [same.1]
  have filed1 : Filed g t R W c1.system := by intro j v mem; exact filed j v (same.2.1 ▸ mem)
  have small : l.val.length ≤ 4 * W i := by
    simp only [alloc.vec.Vec.new] at size
    simpa using size.trans (by simp; omega)
  have close : ∀ y : signature.System, Fit g y → Alike c1.system y → reads y ≤ b + n →
      Good g {c1 with system := {y with rows := RustM3.write y.rows i l}} ∧
        Filed g t R W {y with rows := RustM3.write y.rows i l} ∧
        Near c {c1 with system := {y with rows := RustM3.write y.rows i l}} ∧
        Later m m1 ∧ Room {c1 with system := {y with rows := RustM3.write y.rows i l}} (a + 4 * W i) (b + n) := by
    intro y fits near more
    have filed2 : Filed g t R W y := by
      intro j v mem
      rw [near.1] at mem
      exact filed1 j v mem
    obtain ⟨fits3,filed3⟩ := file_runs fits filed2 i stored small
    refine ⟨⟨fits3,ok.answers,ok.gates⟩,filed3,⟨?_,?_⟩,later,⟨?_,?_⟩⟩
    · rw [near.1,kin]
    · rw [←same.1]; exact near.2
    · dsimp only; omega
    · exact more
  have write : ∀ y : signature.System, core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec graph.Node)) y.rows.slice i = .ok (y.rows.val[i.val]?,y.rows.slice.set_opt i) :=
    fun _ => RustM3.update _ _
  have slot : ∀ y : signature.System, Fit g y → ∃ z, y.rows.val[i.val]? = some z := fun y fits =>
    ⟨_,List.getElem?_eq_getElem (fits.rows ▸ low : i.val < y.rows.val.length)⟩
  step with key_known fits low as ⟨o,known⟩
  split
  · obtain ⟨z,row⟩ := slot _ fits
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,write,row,uncurry_apply_pair]
    exact returns rfl (close _ fits (.refl _) (by omega))
  · rename_i k
    obtain ⟨u,start,table,empty,_⟩ := Ownership.empty Unit
    obtain ⟨below,stored'⟩ := known k rfl
    have own := few ⟨k,same.2.2 ▸ stored'⟩
    rw [start,bind_ok]
    simp only [core.slice.Slice.iter,bind_ok]
    step with records_runs l.val ⟨alloc.vec.Vec.deref l,0⟩ c1.system u
      (by simpa only [deref_val] using rest_start (alloc.vec.Vec.deref l))
      (fun n mem => by obtain ⟨_,tree⟩ := stored n mem; exact tree.kept.1) fits below table
      (by rw [empty]; simp) (by omega) as ⟨y,fits2,near2,sum2⟩
    obtain ⟨z,row⟩ := slot _ fits2
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,write,row,uncurry_apply_pair]
    exact returns rfl (close _ fits2 near2 (by omega))

attribute [scoped step] references_runs

end RustM4.Configured.SourceChoosing

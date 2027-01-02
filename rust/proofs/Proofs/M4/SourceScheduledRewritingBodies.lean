import Proofs.M4.SourceScheduledRewritingOccur
import Proofs.M4.SourceScheduledRewritingLevels

/-! One body of a rewrite: its new parameter list, its occurrences from the
last to the first, and the rows it publishes. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly)
open Patterns (Ready)

variable {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map} {n o : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j z e : Nat} {t : rewrite.Rewrites}
  {s : signature.Selection} {sc : scope.Scopes} {used : graph.Instance → Prop}
  {id : graph.Instance}

/-- What a map and its program keep while the bodies change. -/
structure Shifts (m : overlay.Map) (g : graph.Graph) (u : overlay.Map) (h : graph.Graph) : Prop where
  under : Under g h
  patterns : h.patterns = g.patterns
  named : u.named = m.named
  holds : Holds m u

theorem Shifts.refl (m : overlay.Map) (g : graph.Graph) : Shifts m g m g :=
  ⟨.refl g,rfl,rfl,.refl m⟩

theorem Shifts.trans (a : Shifts m g u h) (d : Shifts u h v k) : Shifts m g v k :=
  ⟨a.under.trans d.under,d.patterns.trans a.patterns,d.named.trans a.named,a.holds.trans d.holds⟩

theorem Moves.shift (a : Moves m g u h) : Shifts m g u h := ⟨a.under,a.patterns,a.named,a.holds⟩

/-! ## New parameter lists -/

/-- At most one new name per pattern, including when a charge fails. -/
theorem install_loop : ∀ (ys : List graph.Pattern)
    (w : walk.PatternWalk) (t : rewrite.Rewrites) (z : Nat) (mt : budget.Meter),
      Ready g w ys → Noted g t z →
      z + ys.length ≤ Usize.max →
      rewrite.Rewrites.install_loop g t id mt w ⦃ t' _mt => Noted g t' (z + ys.length) ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro w t z mt ready note room
    obtain ⟨d,get,_⟩ := Patterns.advance ready
    rw [rewrite.Rewrites.install_loop.eq_def,get,bind_ok]
    exact returns rfl note
  | cons a ys ih =>
    intro w t z mt ready note room
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    simp only [List.length_cons] at room ⊢
    rw [rewrite.Rewrites.install_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons,List.tail_cons] at next ⊢
    have skip := fun m => ih d t (z+1) m next (note.move (.refl g) (Nat.le_succ z)) (by omega)
    rw [show z + 1 + ys.length = z + (ys.length + 1) by omega] at skip
    cases kind : a.kind with
    | Bind b1 =>
      dsimp only
      obtain ⟨o,run,_⟩ := finishes (note.lifted.get id b1.name)
      rw [run,bind_ok]
      split
      · obtain ⟨paid,mt1,run⟩ := allocate_ends mt 1#usize
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        split
        · obtain ⟨⟨f,l⟩,run,few,_⟩ := finishes (note.lifted.insert id b1.name
            ({owner := id, mode := b1.mode} : rewrite.Source) (by omega))
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          have up := note.move (.refl g) (Nat.le_succ z)
          obtain ⟨⟨t',mt'⟩,run,ok⟩ := finishes (ih d {t with lifted := l} (z+1) mt1 next
            ⟨few,up.ordinary,up.arranged,up.calls,up.applications,up.issues,up.omissions⟩ (by omega))
          exact returns run (ok.move (.refl g) (by omega))
        · exact skip mt1
      · exact skip mt
    | _ => exact skip mt

theorem Reads.shift (q : Reads h g) (move : Shifts m g u k) : Reads h k :=
  ⟨q.lists,move.patterns.trans q.patterns,move.under.stable.names.trans q.names⟩

/-- The selected parameter list of one body. -/
theorem install_runs (lists : Reads h g) (choose : Elected h s) (p : State Q h x y m g i r c)
    (note : Noted g t z) (low : id.val < h.bodies.val.length) (room : z + 268435456 ≤ Usize.max)
    (mt : budget.Meter) :
    rewrite.Rewrites.install t g s id mt ⦃ t' g' _mt => Noted g' t' (z + 268435456) ∧
      State Q h x y m g' i r c ∧ Shifts m g m g' ⦄ := by
  have keep : (Result.ok (t,g,mt)) ⦃ t' g' _mt => Noted g' t' (z + 268435456) ∧
      State Q h x y m g' i r c ∧ Shifts m g m g' ⦄ :=
    returns rfl ⟨note.move (.refl g) (by omega),p,.refl m g⟩
  unfold rewrite.Rewrites.install
  obtain ⟨o,run,_⟩ := finishes (key_runs choose low)
  rw [run,bind_ok]
  cases o with
  | none => exact keep
  | some k =>
    simp only [fetch,deref_val,bind_ok]
    cases plan : s.plans.val[k.val]? with
    | none => exact keep
    | some plan' =>
      obtain ⟨own,new⟩ := choose.plans plan' (List.mem_of_getElem? plan)
      have low' : id.val < g.bodies.val.length := by rw [p.under.count]; exact low
      have read := List.getElem?_eq_getElem low'
      generalize g.bodies.val[id.val] = a at read
      have ok := p.inside.bodies a (List.mem_of_getElem? read)
      dsimp only
      rw [Lowering.edit read,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨state,under⟩ := p.edit (z := {a with parameters := plan'.parameters}) read rfl
        ⟨ok.1,ok.2.1,by rw [lists.patterns]; exact new,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2⟩
      have move : Shifts m g m (Lowering.put g id {a with parameters := plan'.parameters}) :=
        ⟨under,rfl,rfl,.refl m⟩
      split
      · obtain ⟨ys,w,few,run,ready,_⟩ := (lists.shift move).walk new
        rw [run,bind_ok]
        obtain ⟨⟨t',mt'⟩,run,ok'⟩ := finishes (install_loop (id := id) ys w t z mt
          ready (note.move under le_rfl) (by omega))
        rw [run,bind_ok]
        exact returns rfl ⟨ok'.move (.refl _) (by omega),state,move⟩
      · exact returns rfl ⟨note.move under (by omega),state,move⟩

/-! ## Occurrences -/

/-- What one occurrence may store in a table. -/
def entriesEach : Nat := 536870928

theorem rows_loop (loose : Loose Q) (q : Reaches h sc used) (lists : Readable h)
    (choose : Elected h s) (base : Inside h) (mine : used id) (low : id.val < h.bodies.val.length)
    (fit : 72057594306363392 ≤ Usize.max) (order : alloc.vec.Vec graph.Node)
    (all : ∀ n ∈ order.val, n.val < h.nodes.val.length) : ∀ (d : Nat) (j : Usize)
      (t : rewrite.Rewrites) (g : graph.Graph) (m : overlay.Map) (mt : budget.Meter) (z : Nat),
      j.val = d → d ≤ order.val.length → g.patterns = h.patterns →
      State Q h x y m g (i + d * nodesEach) (r + d * rowsEach) (c + d) → Noted g t z →
      Titled m g → z + d * entriesEach ≤ Usize.max →
      rewrite.Rewrites.body_loop1 t g m sc s.finished s.system.units s.system.equations
        s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
        s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
        s.rounds s.classifications s.interrupted id mt.work mt.reads mt.entries mt.storage
        mt.max_work mt.max_reads mt.max_entries mt.max_storage mt.failure mt.cancel_at order j
        ⦃ t' g' m' _mt => Noted g' t' (z + d * entriesEach) ∧ State Q h x y m' g' i r c ∧
          Shifts m g m' g' ⦄ := by
  intro d
  induction d with
  | zero =>
    intro j t g m mt z zero _ _ p note _ _
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_right (by scalar_tac)]
    exact returns rfl ⟨note.move (.refl g) (by omega),p.weaken (by omega) (by omega) (by omega),.refl m g⟩
  | succ d ih =>
    intro j t g m mt z size few same p note titled room
    have each : entriesEach = 536870928 := rfl
    simp only [Nat.succ_mul] at p room ⊢
    rw [rewrite.Rewrites.body_loop1.eq_def,ite_eq_left (by scalar_tac)]
    dsimp only
    split
    · have less : (core.num.Usize.saturating_sub j 1#usize).val = d := by
        rw [RustM3.sub_val]
        simp [size]
      simp only [lift,bind_ok,fetch,deref_val]
      have at_ : (core.num.Usize.saturating_sub j 1#usize).val < order.val.length := by omega
      have read := List.getElem?_eq_getElem at_
      rw [read]
      generalize order.val[(core.num.Usize.saturating_sub j 1#usize).val] = n at read
      have here := all n (List.mem_of_getElem? read)
      dsimp only
      refine via (P := fun f : rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter =>
        Noted f.2.1 f.1 (z + 536870928) ∧ State Q h x y f.2.2.1 f.2.1 (i + d * nodesEach)
          (r + d * rowsEach) (c + d) ∧ Moves m g f.2.2.1 f.2.1)
        (occurrence_runs loose q lists choose base same (p.weaken (by omega) (by omega) (by omega))
          note titled mine low here (by omega) fit mt) ?_
      rintro ⟨t1,g1,m1,mt1⟩ ⟨note1,p1,move1⟩
      simp only [uncurry_apply_pair]
      dsimp only at note1 p1 move1
      have next : ∀ t1, Noted g1 t1 (z + 536870928) →
          rewrite.Rewrites.body_loop1 t1 g1 m1 sc s.finished s.system.units s.system.equations
            s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
            s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
            s.rounds s.classifications s.interrupted id mt1.work mt1.reads mt1.entries mt1.storage
            mt1.max_work mt1.max_reads mt1.max_entries mt1.max_storage mt1.failure mt1.cancel_at order
              (core.num.Usize.saturating_sub j 1#usize)
            ⦃ t' g' m' _mt => Noted g' t' (z + (d * entriesEach + entriesEach)) ∧
              State Q h x y m' g' i r c ∧ Shifts m g m' g' ⦄ := by
        intro t1 note1
        obtain ⟨⟨t2,g2,m2,mt2⟩,run,a1,a2,a3⟩ := finishes (ih (core.num.Usize.saturating_sub j 1#usize)
          t1 g1 m1 mt1 (z + 536870928) less (by omega) (move1.patterns.trans same) p1 note1
          (titled.move move1) (by omega))
        exact returns run ⟨a1.move (.refl _) (by omega),a2,move1.shift.trans a3⟩
      split
      · exact next _ ⟨note1.lifted,note1.ordinary,note1.arranged,note1.calls,note1.applications,
          note1.issues,note1.omissions⟩
      · exact next t1 note1
    · exact returns rfl ⟨note.move (.refl g) (by omega),p.weaken (by omega) (by omega) (by omega),.refl m g⟩

/-! ## Published rows -/

private theorem holders_runs (id : graph.Instance) : ∀ (zs : List scope.Row)
    (it : core.slice.iter.Iter scope.Row) (g : graph.Graph) (prev : graph.Instance), Rest it zs →
      (∀ z ∈ zs, z.container.val < h.bodies.val.length) →
      State Q h x y m g i (r + 2 * turns id prev zs) c →
      rewrite.Rewrites.body_loop2 it g m id prev ⦃ k => State Q h x y m k i r c ∧
        Shifts m g m k ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro it g prev pending _ p
    rw [rewrite.Rewrites.body_loop2.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨p,.refl m g⟩
  | cons z zs ih =>
    intro it g prev pending low p
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have rest : ∀ g, State Q h x y m g i (r + 2 * turns id z.container zs) c →
        rewrite.Rewrites.body_loop2 next g m id z.container ⦃ k => State Q h x y m k i r c ∧
          Shifts m g m k ⦄ :=
      fun g ok => ih next g z.container later (fun w hit => low w (List.mem_cons_of_mem _ hit)) ok
    rw [rewrite.Rewrites.body_loop2.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · rename_i other
      split
      · rename_i change
        have apart : z.container ≠ id ∧ prev ≠ z.container := by simpa using And.intro other change
        have cost : turns id prev (z :: zs) = 1 + turns id z.container zs := by
          simp only [turns,apart,ne_eq,not_false_eq_true,and_self,↓reduceIte]
        obtain ⟨k,run,one,two,three⟩ := finishes (State.publish (id := z.container)
          (r := r + 2 * turns id z.container zs) (p.weaken le_rfl (by omega) le_rfl)
          (by rw [p.under.count]; exact low z List.mem_cons_self))
        rw [run,bind_ok]
        obtain ⟨k',run,four,five⟩ := finishes (rest k one)
        exact returns run ⟨four,(Shifts.mk two three rfl (.refl m)).trans five⟩
      · exact rest g (p.weaken le_rfl (by simp only [turns]; omega) le_rfl)
    · exact rest g (p.weaken le_rfl (by simp only [turns]; omega) le_rfl)

/-- One selected body. -/
theorem selected_runs (loose : Loose Q) (q : Reaches h sc used) (lists : Readable h)
    (choose : Elected h s) (base : Inside h) (mine : used id) (low : id.val < h.bodies.val.length)
    (fit : 72057594306363392 ≤ Usize.max) {l : scope.Level}
    (read : sc.levels.val[id.val]? = some l)
    (holders : ∀ r ∈ l.written.val, r.container.val < h.bodies.val.length)
    {v : alloc.vec.Vec graph.Node} (row : s.system.rows.val[id.val]? = some v)
    (same : g.patterns = h.patterns)
    (p : State Q h x y m g (i + v.val.length * nodesEach)
      (r + v.val.length * rowsEach + 2 * (turns id id l.written.val + 1)) (c + v.val.length))
    (note : Noted g t z) (titled : Titled m g)
    (room : z + 268435456 + v.val.length * entriesEach ≤ Usize.max) (mt : budget.Meter) :
    rewrite.Rewrites.body t g m sc s id mt ⦃ t' g' m' _mt =>
      Noted g' t' (z + 268435456 + v.val.length * entriesEach) ∧ State Q h x y m' g' i r c ∧
        Shifts m g m' g' ⦄ := by
  unfold rewrite.Rewrites.body
  obtain ⟨⟨t1,g1,mt1⟩,run,note1,p1,move1⟩ := finishes (install_runs (id := id)
    ⟨lists,same,p.under.stable.names⟩ choose p note low (by omega) mt)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair,fetch,deref_val,bind_ok]
  rw [row]
  dsimp only
  have titled1 : Titled m g1 := ⟨titled.aligned,fun n hit => move1.under.written (titled.written n hit)⟩
  refine via (fun w => Noted g1 w (z + 268435456)) ?_ ?_
  · split
    · exact returns rfl ⟨note1.lifted,note1.ordinary,note1.arranged,note1.calls,note1.applications,
        note1.issues,note1.omissions⟩
    · exact returns rfl note1
  intro w known
  obtain ⟨⟨t2,g2,m2,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩,run,note2,p2,move2⟩ := finishes
    (rows_loop (i := i)
    (r := r + 2 * (turns id id l.written.val + 1)) (c := c) loose q lists choose base mine low fit v
    (choose.nodes v (List.mem_of_getElem? row)) v.val.length (alloc.vec.Vec.len v) w g1 m mt1
    (z + 268435456) (by simp) le_rfl (move1.patterns.trans same)
    (p1.weaken (by omega) (by omega) (by omega)) known titled1 room)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  refine via _ (iter_runs l.written) (fun it pending => ?_)
  obtain ⟨g3,run,p3,move3⟩ := finishes (holders_runs (r := r+2) id l.written.val it g2 id pending
    holders (p2.weaken le_rfl (by omega) le_rfl))
  rw [run,bind_ok]
  obtain ⟨g4,run,p4,under,same4⟩ := finishes (p3.publish (id := id)
    (by rw [p3.under.count]; exact low))
  rw [run,bind_ok]
  exact returns rfl ⟨note2.move (move3.under.trans under) le_rfl,p4,
    move1.trans (move2.trans (move3.trans ⟨under,same4,rfl,.refl m2⟩))⟩

end RustM4.Configured.SourceScheduledRewriting

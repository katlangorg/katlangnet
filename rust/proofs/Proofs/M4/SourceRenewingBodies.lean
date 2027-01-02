import Proofs.M4.SourceRenewingOccur
import Proofs.M4.SourceScheduledRewritingLevels

/-! One body of a metered rewrite: its new parameter list, its occurrences from the last to the first,
and the rows that it publishes. While the meter is clean, the charges bound the program. The first
charge that fails ends the loop, so at most one occurrence stays unpaid. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting
open SourceChoosing (Later)
open Patterns (Ready)

variable {K : graph.Node → Prop} {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map}
  {n o : graph.Node} {Q : Nat → overlay.Origin → Prop} {x y i r c j z e d P : Nat}
  {t : rewrite.Rewrites} {s : signature.Selection} {sc : scope.Scopes}
  {used : graph.Instance → Prop} {id : graph.Instance} {mt mt' : budget.Meter}

/-! ## Published rows -/

private theorem bundle_rows {q o : graph.Rows} (room : g.rows.val.length < Usize.max)
    (run : overlay.Map.bundle m g q = .ok (o,k)) : k.rows.val.length ≤ g.rows.val.length + 1 := by
  unfold overlay.Map.bundle at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · exact (bundle_count room run).le
  · cases Result.ok_injective run
    exact Nat.le_succ _

/-- A published body adds at most two rows. -/
private theorem publish_wide (p : State Q b x y m g i (r+2) c) (low : id.val < g.bodies.val.length) :
    overlay.Map.publish m g id ⦃ k => State Q b x y m k i r c ∧ Under g k ∧
      k.patterns = g.patterns ∧ extent k ≤ extent g + 2 ∧
      ∀ T, Broad g T → T + 2 ≤ 4294967295 → Broad k (T+2) ⦄ := by
  have read := List.getElem?_eq_getElem low
  generalize g.bodies.val[id.val] = a at read
  have ok := p.inside.bodies a (List.mem_of_getElem? read)
  have room := p.left.rows
  have small := p.left.small.2
  obtain ⟨k,run,state,under,same⟩ := finishes (p.publish low)
  refine returns run ⟨state,under,same,?_,fun T broad fit => ?_⟩
  · have run' := run
    unfold overlay.Map.publish at run'
    rw [(Admit.body_iff ..).mpr read,bind_ok] at run'
    obtain ⟨⟨o,g1⟩,one,_,state1,move1,nodes1⟩ := finishes (State.bundle (r := r+1) p ok.1)
    rw [one,bind_ok] at run'
    simp only [uncurry_apply_pair] at run'
    obtain ⟨⟨q,g2⟩,two,_,_,move2,nodes2⟩ := finishes (State.bundle (r := r) state1
      (ok.2.1.trans_le move1.under.rows.length_le))
    rw [two,bind_ok] at run'
    simp only [uncurry_apply_pair] at run'
    have again : g2.bodies.val[id.val]? = some a := by rw [move2.bodies,move1.bodies]; exact read
    rw [Lowering.edit again,bind_ok] at run'
    simp only [uncurry_apply_pair] at run'
    cases Result.ok_injective run'
    have c1 := bundle_rows (by omega) one
    have c2 := bundle_rows (by omega) two
    change g2.nodes.val.length + g2.rows.val.length ≤ _
    rw [nodes2,nodes1]
    unfold extent
    omega
  · obtain ⟨_,again,last,_⟩ := finishes ((squeeze p broad fit).publish low)
    cases Result.ok_injective (run.symm.trans again)
    exact broad_left last

/-! ## The state between two steps -/

/-- The state between two steps of the pass. At most `d` bodies are still to be published and at most
`c` occurrences are still to be visited. A clean meter bounds the program and its rows. -/
structure Steady (Q : Nat → overlay.Origin → Prop) (h : graph.Graph) (m : overlay.Map)
    (g : graph.Graph) (mt : budget.Meter) (d c : Nat) : Prop where
  state : State Q h 4294967295 4294967295 m g 0 (2*d) c
  size : mt.failure = none → extent g + left mt + 2*d ≤ extent h + 83886080
  rows : mt.failure = none → ∃ T, Broad g T ∧ T + 3*left mt + 2*d ≤ 457179136

theorem Steady.less {d' c' : Nat} (a : Steady Q h m g mt d c) (one : d' ≤ d) (two : c' ≤ c)
    (after : Later mt mt') : Steady Q h m g mt' d' c' := by
  have := left_later after
  refine ⟨a.state.weaken le_rfl (by omega) two,fun clean => ?_,fun clean => ?_⟩
  · have := a.size (after.clean clean)
    omega
  · obtain ⟨T,broad,fit⟩ := a.rows (after.clean clean)
    exact ⟨T,broad,by omega⟩

/-- An edit that keeps the expressions and the rows. -/
theorem Steady.edit (a : Steady Q h m g mt d c)
    (state : State Q h 4294967295 4294967295 m k 0 (2*d) c) (nodes : k.nodes = g.nodes)
    (rows : k.rows = g.rows) : Steady Q h m k mt d c := by
  have same : extent k = extent g := by
    unfold extent
    rw [nodes,rows]
  refine ⟨state,fun clean => ?_,fun clean => ?_⟩
  · rw [same]
    exact a.size clean
  · obtain ⟨T,broad,fit⟩ := a.rows clean
    exact ⟨T,by unfold Broad at broad ⊢; rw [rows]; exact broad,fit⟩

private theorem Steady.publish (a : Steady Q h m g mt (d+1) c) (low : id.val < g.bodies.val.length) :
    overlay.Map.publish m g id ⦃ k => Steady Q h m k mt d c ∧ Shifts m g m k ⦄ := by
  obtain ⟨k,run,state,under,same,few,wide⟩ := finishes (publish_wide (r := 2*d)
    (a.state.weaken le_rfl (by omega) le_rfl) low)
  refine returns run ⟨⟨state,fun clean => ?_,fun clean => ?_⟩,under,same,rfl,.refl m⟩
  · have := a.size clean
    omega
  · obtain ⟨T,broad,fit⟩ := a.rows clean
    exact ⟨_,wide T broad (by omega),by omega⟩

/-! ## New parameter lists -/

private theorem install_loop : ∀ (ys : List graph.Pattern) (w : walk.PatternWalk)
    (t : rewrite.Rewrites) (mt : budget.Meter), Ready g w ys → Booked K g t z → Paid t mt P →
      P ≤ 16777216 →
      katlang_kernel.rewrite.Rewrites.install_loop g t id mt w ⦃ t' mt' => Booked K g t' z ∧
        Later mt mt' ∧ Paid t' mt' P ⦄ := by
  have fit := RustM3.Driver.platform
  intro ys
  induction ys with
  | nil =>
    intro w t mt ready note paid _
    obtain ⟨d,get,_⟩ := Patterns.advance ready
    rw [katlang_kernel.rewrite.Rewrites.install_loop.eq_def,get,bind_ok]
    exact returns rfl ⟨note,.refl mt,paid⟩
  | cons a ys ih =>
    intro w t mt ready note paid most
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    rw [katlang_kernel.rewrite.Rewrites.install_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons,List.tail_cons] at next ⊢
    have skip := ih d t mt next note paid most
    cases kind : a.kind with
    | Bind b1 =>
      dsimp only
      have short := Short.mk note.lifted le_rfl
      obtain ⟨o,run,_⟩ := finishes (short.get id b1.name)
      rw [run,bind_ok]
      split
      · obtain ⟨⟨b2,mt1⟩,run,later,yes,_⟩ := finishes (charge mt 1#usize)
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        have on : ∀ t', Booked K g t' z → Paid t' mt1 P →
            katlang_kernel.rewrite.Rewrites.install_loop g t' id mt1 d ⦃ t' mt' => Booked K g t' z ∧
              Later mt mt' ∧ Paid t' mt' P ⦄ := by
          intro t' note' paid'
          obtain ⟨⟨t2,mt2⟩,run,one,two,three⟩ := finishes (ih d t' mt1 next note' paid' most)
          exact returns run ⟨one,later.trans two,three⟩
        split
        · rename_i good
          have cost := (yes good).2
          have : (1#usize : Usize).val = 1 := rfl
          unfold Paid spent at paid
          obtain ⟨⟨f,l⟩,run,few,_⟩ := finishes (short.insert id b1.name
            ({owner := id, mode := b1.mode} : rewrite.Source) (by omega))
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          have size := few.size
          exact on {t with lifted := l} ⟨few.aligned,note.ordinary,note.arranged,note.calls,
            note.applications,note.issues⟩ (by unfold Paid spent; dsimp only; omega)
        · exact on t note (paid.later later rfl)
      · exact skip
    | _ => exact skip

/-- The selected parameter list of one body. Each new name costs 1. -/
private theorem install_runs (lists : Views h g) (choose : Elected h s) (few : Compact h s)
    (a : Steady Q h m g mt d c) (note : Booked K g t z) (paid : Paid t mt P) (most : P ≤ 16777216)
    (low : id.val < h.bodies.val.length) :
    katlang_kernel.rewrite.Rewrites.install t g s id mt ⦃ t' g' mt' => Booked K g' t' z ∧ Later mt mt' ∧
      Paid t' mt' P ∧ Steady Q h m g' mt' d c ∧ Shifts m g m g' ⦄ := by
  have keep : (Result.ok (t,g,mt)) ⦃ t' g' mt' => Booked K g' t' z ∧ Later mt mt' ∧
      Paid t' mt' P ∧ Steady Q h m g' mt' d c ∧ Shifts m g m g' ⦄ :=
    returns rfl ⟨note,.refl mt,paid,a,.refl m g⟩
  unfold katlang_kernel.rewrite.Rewrites.install
  obtain ⟨o,run,_⟩ := finishes (key_runs choose low)
  rw [run,bind_ok]
  cases o with
  | none => exact keep
  | some k =>
    simp only [fetch,deref_val,bind_ok]
    cases plan : s.plans.val[k.val]? with
    | none => exact keep
    | some plan' =>
      have tight := few.plans plan' (List.mem_of_getElem? plan)
      have low' : id.val < g.bodies.val.length := by rw [a.state.under.count]; exact low
      have read := List.getElem?_eq_getElem low'
      generalize g.bodies.val[id.val] = body at read
      have ok := a.state.inside.bodies body (List.mem_of_getElem? read)
      dsimp only
      rw [Lowering.edit read,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨state,under⟩ := a.state.edit (z := {body with parameters := plan'.parameters}) read rfl
        ⟨ok.1,ok.2.1,by rw [lists.patterns]; exact tight.low,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2⟩
      have move : Shifts m g m (Lowering.put g id {body with parameters := plan'.parameters}) :=
        ⟨under,rfl,rfl,.refl m⟩
      have next : Steady Q h m (Lowering.put g id {body with parameters := plan'.parameters}) mt d c :=
        a.edit state rfl rfl
      split
      · obtain ⟨ys,w,_,run,ready,_⟩ := (lists.shift move).walk tight
        rw [run,bind_ok]
        obtain ⟨⟨t',mt1⟩,run,ok',later,paid'⟩ := finishes (install_loop (id := id) ys w t mt
          ready (note.move under le_rfl) paid most)
        rw [run,bind_ok]
        exact returns rfl ⟨ok',later,paid',next.less le_rfl le_rfl later,move⟩
      · exact returns rfl ⟨note.move under le_rfl,.refl mt,paid,next,move⟩

/-! ## Occurrences -/

/-- Two programs of the same size have the same rows. -/
private theorem rows_still (under : Under g k) (none : added g k = 0) : k.rows.val = g.rows.val := by
  have one := under.rows
  have two := one.length_le
  have three := under.nodes.length_le
  unfold added at none
  exact (one.eq_of_length (by omega)).symm

private theorem Steady.occurrence (loose : Loose Q) (q : Reached h sc used) (lists : Views h g)
    (choose : Elected h s) (few : Compact h s) (base : Inside h) (small : extent h ≤ 608174080)
    (a : Steady Q h m g mt d (c+1)) (clean : mt.failure = none) (note : Booked K g t z)
    (titled : Titled m g) (mine : used id) (low : id.val < h.bodies.val.length)
    (here : n.val < h.nodes.val.length) (kept : K n) (room : z + 5 ≤ Usize.max) (paid : Paid t mt P)
    (most : P ≤ 16777216) :
    katlang_kernel.rewrite.Rewrites.occurrence t g m sc s (id,n) mt ⦃ t' z' u m' =>
      Booked K z' t' (z + 5) ∧ Later mt m' ∧ Paid t' m' P ∧ Steady Q h u z' m' d c ∧
        Moves m g u z' ⦄ := by
  have fit := RustM3.Driver.platform
  have cost : nodesEach = 3 * 805306368 + 8 := rfl
  have cost' : rowsEach = 4 * 805306368 + 8 := rfl
  have bound := a.size clean
  obtain ⟨T,broad,sum⟩ := a.rows clean
  have one := broad.1
  have limit : left mt ≤ 16777216 := by unfold Paid at paid; omega
  have all : extent g = g.nodes.val.length + g.rows.val.length := rfl
  have start : State Q h 4294967295 4294967295 m g (0+nodesEach) (2*d+rowsEach) (c+1) :=
    refill a.state ⟨fit,fit⟩ (by omega) (by omega) fun v hit => by
      have := broad.2 v hit
      omega
  obtain ⟨⟨t',z',u,m'⟩,run,ok,later,paid',state,move,wide,covers⟩ := finishes (occurrence_runs loose q
    lists choose few base start note titled mine low here kept room paid most fun _ => by omega)
  have grown := extent_added move.under
  refine returns run ⟨ok,later,paid',⟨state,fun good => ?_,fun good => ?_⟩,move⟩
  · have := covers good
    omega
  · have := covers good
    by_cases none : added g z' = 0
    · refine ⟨T,?_,by omega⟩
      unfold Broad at broad ⊢
      rw [rows_still move.under none]
      exact broad
    · exact ⟨_,wide T broad (by omega),by omega⟩

private theorem rows_loop (loose : Loose Q) (q : Reached h sc used)
    (choose : Elected h s) (few : Compact h s) (base : Inside h) (small : extent h ≤ 608174080)
    (mine : used id) (low : id.val < h.bodies.val.length) (most : P ≤ 16777216)
    (order : alloc.vec.Vec graph.Node)
    (all : ∀ n ∈ order.val, n.val < h.nodes.val.length ∧ K n) : ∀ (o : Nat) (j : Usize)
      (t : rewrite.Rewrites) (g : graph.Graph) (m : overlay.Map) (mt : budget.Meter) (z : Nat),
      j.val = o → o ≤ order.val.length → Views h g → Steady Q h m g mt d (c+o) → Booked K g t z →
      Paid t mt P → Titled m g → z + 5*o ≤ Usize.max →
      WP.spec (katlang_kernel.rewrite.Rewrites.body_loop1 t g m sc s.finished s.system.units s.system.equations
        s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
        s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
        s.rounds s.classifications s.interrupted id mt.work mt.reads mt.entries mt.storage
        mt.max_work mt.max_reads mt.max_entries mt.max_storage mt.failure mt.cancel_at order j)
        fun (t',g',m',a1,a2,a3,a4,a5,a6,a7,a8,a9,a10) => Booked K g' t' (z + 5*o) ∧
          Later mt ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ ∧ Paid t' ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ P ∧
            Steady Q h m' g' ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ d c ∧ Shifts m g m' g' := by
  intro o
  induction o with
  | zero =>
    intro j t g m mt z zero _ _ a note paid _ _
    rw [katlang_kernel.rewrite.Rewrites.body_loop1.eq_def,ite_eq_right (by scalar_tac)]
    exact returns rfl ⟨note,.refl mt,paid,a,.refl m g⟩
  | succ o ih =>
    intro j t g m mt z count less lists a note paid titled room
    rw [katlang_kernel.rewrite.Rewrites.body_loop1.eq_def,ite_eq_left (by scalar_tac)]
    dsimp only
    split
    · rename_i clean
      have clean' : mt.failure = none := by
        cases fail : mt.failure with
        | none => rfl
        | some _ => rw [fail] at clean; cases clean
      have before : (core.num.Usize.saturating_sub j 1#usize).val = o := by
        rw [RustM3.sub_val]
        simp [count]
      simp only [lift,bind_ok,fetch,deref_val]
      have at_ : (core.num.Usize.saturating_sub j 1#usize).val < order.val.length := by omega
      have read := List.getElem?_eq_getElem at_
      rw [read]
      generalize order.val[(core.num.Usize.saturating_sub j 1#usize).val] = n at read
      obtain ⟨here,kept⟩ := all n (List.mem_of_getElem? read)
      dsimp only
      refine via (P := fun f : rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter =>
        Booked K f.2.1 f.1 (z + 5) ∧ Later mt f.2.2.2 ∧ Paid f.1 f.2.2.2 P ∧
          Steady Q h f.2.2.1 f.2.1 f.2.2.2 d (c+o) ∧ Moves m g f.2.2.1 f.2.1)
        (Steady.occurrence loose q lists choose few base small a clean' note titled mine low here kept
          (by omega) paid most) ?_
      rintro ⟨t1,g1,m1,mt1⟩ ⟨note1,later,paid1,a1,move1⟩
      simp only [uncurry_apply_pair]
      dsimp only at note1 later paid1 a1 move1
      have next : ∀ t1, Booked K g1 t1 (z + 5) → Paid t1 mt1 P →
          WP.spec (katlang_kernel.rewrite.Rewrites.body_loop1 t1 g1 m1 sc s.finished s.system.units
            s.system.equations s.system.earlier s.system.uses s.system.signatures s.system.conflicts
            s.system.order s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers
            s.refusals s.ranges s.rounds s.classifications s.interrupted id mt1.work mt1.reads
            mt1.entries mt1.storage mt1.max_work mt1.max_reads mt1.max_entries mt1.max_storage
            mt1.failure mt1.cancel_at order (core.num.Usize.saturating_sub j 1#usize))
            fun (t',g',m',a1,a2,a3,a4,a5,a6,a7,a8,a9,a10) => Booked K g' t' (z + 5*(o+1)) ∧
              Later mt ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ ∧
                Paid t' ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ P ∧
                  Steady Q h m' g' ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ d c ∧ Shifts m g m' g' := by
        intro t1 note1 paid1
        obtain ⟨⟨t2,g2,m2,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩,run,b1,b2,b3,b4,b5⟩ := finishes
          (ih (core.num.Usize.saturating_sub j 1#usize) t1 g1 m1 mt1 (z + 5) before (by omega)
            (lists.move move1) a1 note1 paid1 (titled.move move1) (by omega))
        exact returns run ⟨b1.move (.refl _) (by omega),later.trans b2,b3,b4,move1.shift.trans b5⟩
      split
      · exact next _ ⟨note1.lifted,note1.ordinary,note1.arranged,note1.calls,note1.applications,
          note1.issues⟩ paid1
      · exact next t1 note1 paid1
    · exact returns rfl ⟨note.move (.refl g) (by omega),.refl mt,paid,a.less le_rfl (by omega) (.refl mt),
        .refl m g⟩

private theorem holders_runs (id : graph.Instance) : ∀ (zs : List scope.Row)
    (it : core.slice.iter.Iter scope.Row) (g : graph.Graph) (prev : graph.Instance), Rest it zs →
      (∀ z ∈ zs, z.container.val < h.bodies.val.length) → Steady Q h m g mt (d + turns id prev zs) c →
      rewrite.Rewrites.body_loop2 it g m id prev ⦃ k => Steady Q h m k mt d c ∧ Shifts m g m k ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro it g prev pending _ a
    rw [rewrite.Rewrites.body_loop2.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨a,.refl m g⟩
  | cons z zs ih =>
    intro it g prev pending low a
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have rest : ∀ g, Steady Q h m g mt (d + turns id z.container zs) c →
        rewrite.Rewrites.body_loop2 next g m id z.container ⦃ k => Steady Q h m k mt d c ∧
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
        obtain ⟨k,run,one,two⟩ := finishes ((a.less (d' := d + turns id z.container zs + 1) (by omega)
          le_rfl (.refl mt)).publish (by rw [a.state.under.count]; exact low z List.mem_cons_self))
        rw [run,bind_ok]
        obtain ⟨k',run,three,four⟩ := finishes (rest k one)
        exact returns run ⟨three,two.trans four⟩
      · exact rest g (a.less (by simp only [turns]; omega) le_rfl (.refl mt))
    · exact rest g (a.less (by simp only [turns]; omega) le_rfl (.refl mt))

/-- One selected body. -/
theorem selected_runs (loose : Loose Q) (q : Reached h sc used) (lists : Views h g)
    (choose : Elected h s) (few : Compact h s) (base : Inside h) (small : extent h ≤ 608174080)
    (mine : used id) (low : id.val < h.bodies.val.length) (most : P ≤ 16777216) {l : scope.Level}
    (read : sc.levels.val[id.val]? = some l)
    (holders : ∀ r ∈ l.written.val, r.container.val < h.bodies.val.length)
    {v : alloc.vec.Vec graph.Node} (row : s.system.rows.val[id.val]? = some v)
    (kept : ∀ n ∈ v.val, K n)
    (a : Steady Q h m g mt (d + (turns id id l.written.val + 1)) (c + v.val.length))
    (note : Booked K g t z) (paid : Paid t mt P) (titled : Titled m g)
    (room : z + 5*v.val.length ≤ Usize.max) :
    katlang_kernel.rewrite.Rewrites.body t g m sc s id mt ⦃ t' g' m' mt' =>
      Booked K g' t' (z + 5*v.val.length) ∧ Later mt mt' ∧ Paid t' mt' P ∧
        Steady Q h m' g' mt' d c ∧ Shifts m g m' g' ⦄ := by
  unfold katlang_kernel.rewrite.Rewrites.body
  obtain ⟨⟨t1,g1,mt1⟩,run,note1,later1,paid1,a1,move1⟩ := finishes (install_runs (id := id) lists
    choose few a note paid most low)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair,fetch,deref_val,bind_ok]
  rw [row]
  dsimp only
  have titled1 : Titled m g1 := ⟨titled.aligned,fun n hit => move1.under.written (titled.written n hit)⟩
  refine via (fun t2 => Booked K g1 t2 z ∧ Paid t2 mt1 P) ?_ ?_
  · split
    · exact returns rfl ⟨⟨note1.lifted,note1.ordinary,note1.arranged,note1.calls,note1.applications,
        note1.issues⟩,paid1⟩
    · exact returns rfl ⟨note1,paid1⟩
  rintro t2 ⟨note2,paid2⟩
  obtain ⟨⟨t3,g3,m3,a1',a2,a3,a4,a5,a6,a7,a8,a9,a10⟩,run,note3,later3,paid3,a',move3⟩ := finishes
    (rows_loop (d := d + (turns id id l.written.val + 1)) (c := c) loose q choose few base small mine
      low most v (fun n hit => ⟨choose.nodes v (List.mem_of_getElem? row) n hit,kept n hit⟩)
      v.val.length (alloc.vec.Vec.len v) t2 g1 m mt1 z (by simp) le_rfl (lists.shift move1) a1 note2
      paid2 titled1 room)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  refine via _ (iter_runs l.written) (fun it pending => ?_)
  obtain ⟨g4,run,b4,move4⟩ := finishes (holders_runs (d := d+1) id l.written.val it g3 id pending
    holders (a'.less (by omega) le_rfl (.refl _)))
  rw [run,bind_ok]
  obtain ⟨g5,run,b5,move5⟩ := finishes (b4.publish (id := id)
    (by rw [b4.state.under.count]; exact low))
  rw [run,bind_ok]
  exact returns rfl ⟨note3.move (move4.under.trans move5.under) le_rfl,later1.trans later3,paid3,b5,
    move1.trans (move3.trans (move4.trans move5))⟩

end RustM4.Configured.SourceRenewing

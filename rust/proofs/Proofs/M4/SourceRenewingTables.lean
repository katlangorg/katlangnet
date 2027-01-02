import Proofs.M4.SourceRenewingBuild

/-! The tables of a metered rewrite. Some of them grow with the occurrences. The others get an entry
only after a charge, so the storage limit bounds them. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting

variable {K : graph.Node → Prop} {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map}
  {n : graph.Node} {Q : Nat → overlay.Origin → Prop} {x y i r c j d z e P L : Nat}
  {t t' : rewrite.Rewrites} {w : katlang_kernel.rewrite.Builder} {ps : graph.Patterns}
  {s : signature.Selection} {mt mt' : budget.Meter}

/-- The tables of a rewrite of `p`. The ones that grow with the occurrences have at most `z` entries.
Everything that an entry names is stored, and the expression of a problem satisfies `K`. -/
structure Booked (K : graph.Node → Prop) (p : graph.Graph) (r : rewrite.Rewrites) (z : Nat) :
    Prop where
  lifted : Aligned r.lifted
  ordinary : Aligned r.ordinary ∧ ∀ a ∈ r.ordinary.entries.val, Aligned a.names
  arranged : Few r.arranged.keys z ∧ r.arranged.values.val.length ≤ z ∧
    ∀ q ∈ r.arranged.values.val, q.val < p.rows.val.length
  calls : Few r.calls z ∧ r.bundles.val.length ≤ z ∧
    ∀ q ∈ r.bundles.val, q.val < p.rows.val.length
  applications : r.applications.val.length ≤ z ∧ ∀ x ∈ r.applications.val, Logged p x
  issues : ∀ x ∈ r.issues.val, Faulted p x ∧
    ∀ i, reports.formation.fault_node x.problem = .ok i → K i

/-- The entries that were charged. -/
def spent (r : rewrite.Rewrites) : Nat := r.lifted.entries.val.length +
  r.ordinary.entries.val.length + r.omissions.val.length + r.issues.val.length

/-- The charged entries and the storage that is left are at most `P`. -/
def Paid (r : rewrite.Rewrites) (m : budget.Meter) (P : Nat) : Prop := spent r + left m ≤ P

theorem Paid.later (a : Paid t mt P) (after : SourceChoosing.Later mt mt') (eq : spent t' = spent t) :
    Paid t' mt' P := by
  have := left_later after
  unfold Paid at *
  omega

theorem Booked.noted (a : Booked K p t z) (paid : spent t ≤ P) : Noted p t (z+P) := by
  unfold spent at paid
  exact ⟨⟨a.lifted,by omega⟩,⟨⟨a.ordinary.1,by omega⟩,a.ordinary.2⟩,
    ⟨a.arranged.1.more (by omega),by have := a.arranged.2.1; omega,a.arranged.2.2⟩,
    ⟨a.calls.1.more (by omega),by have := a.calls.2.1; omega,a.calls.2.2⟩,
    ⟨by have := a.applications.1; omega,a.applications.2⟩,
    ⟨by omega,fun x hit => (a.issues x hit).1⟩,by omega⟩

private theorem Booked.grow (a : Booked K p t z) (nodes : p.nodes.val.length ≤ g.nodes.val.length)
    (rows : p.rows.val.length ≤ g.rows.val.length)
    (patterns : p.patterns.val.length ≤ g.patterns.val.length)
    (bodies : g.bodies.val.length = p.bodies.val.length) (le : z ≤ e) : Booked K g t e := by
  have all := (a.noted le_rfl).grow nodes rows patterns bodies le_rfl
  exact ⟨a.lifted,a.ordinary,⟨a.arranged.1.more le,a.arranged.2.1.trans le,all.arranged.2.2⟩,
    ⟨a.calls.1.more le,a.calls.2.1.trans le,all.calls.2.2⟩,⟨a.applications.1.trans le,
      all.applications.2⟩,fun x hit => ⟨all.issues.2 x hit,(a.issues x hit).2⟩⟩

theorem Booked.move (a : Booked K p t z) (under : Under p g) (le : z ≤ e) : Booked K g t e :=
  a.grow under.nodes.length_le under.rows.length_le under.patterns.length_le under.count le

private theorem Booked.register (a : Booked K p t z) (room : z < Usize.max) (key : catalog.Key)
    {q : graph.Rows} (low : q.val < p.rows.val.length) :
    rewrite.Rewrites.register t key q ⦃ t' => Booked K p t' (z+1) ∧ spent t' = spent t ⦄ := by
  unfold rewrite.Rewrites.register
  obtain ⟨⟨_,c⟩,run,few⟩ := finishes (a.calls.1.intern key room)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have size := a.calls.2.1
  obtain ⟨v,push,eq⟩ := RustM2.push t.bundles q (by omega)
  rw [push,bind_ok]
  have up := a.move (.refl p) (Nat.le_succ z)
  refine returns rfl ⟨⟨up.lifted,up.ordinary,up.arranged,⟨few,by
    change v.val.length ≤ _
    simp [eq]; omega,?_⟩,up.applications,up.issues⟩,rfl⟩
  intro q' hit
  change q' ∈ v.val at hit
  rw [eq,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact a.calls.2.2 q' hit
  · exact low

/-! ## Shared arguments -/

/-- The rest of a list comes from a stored row or from a walk of its own. -/
private theorem suffix_runs (q : Views h g) (free : ∀ j l, Q j (.Forwarding l))
    (built : ∀ j, Q j .Rebuilt) (p : State Q b x y m g (i+pass) (r+pass+1) c) (s : Supplied w e) (note : Booked K g0 t z)
    (move : Moves m0 g0 m g) (room : z < Usize.max) (tight : Tight h ps)
    (f : signature.lists.Form) :
    katlang_kernel.rewrite.Rewrites.suffix t g m w ps f ⦃ o t' z' u w' => Booked K z' t' (z+1) ∧
      spent t' = spent t ∧ (o.val < g0.rows.val.length ∨ o.val = g.rows.val.length) ∧
      o.val < z'.rows.val.length ∧ Supplied w' e ∧ State Q b x y u z' i r c ∧ Moves m g u z' ∧
      Fresh g z' (added g z') ⦄ := by
  unfold katlang_kernel.rewrite.Rewrites.suffix
  obtain ⟨key,run,_⟩ := Ownership.pair 0#usize f.shared
  dsimp only
  rw [run,bind_ok]
  obtain ⟨o,run,known⟩ := finishes ((note.noted le_rfl).cached key)
  rw [run,bind_ok]
  cases o with
  | some o =>
    have here := known o rfl
    exact returns (x := (o,t,g,m,w)) rfl ⟨note.move move.under (Nat.le_succ z),rfl,.inl here,
      here.trans_le move.under.rows.length_le,s,
      p.weaken (by omega) (by omega) le_rfl,.refl m g,.same rfl⟩
  | none =>
    obtain ⟨v,_,_,run⟩ := q.items tight.low
    dsimp only
    rw [run,bind_ok]
    obtain ⟨⟨o,w',z',u⟩,run,at_,here,sound,state,step,_,wide⟩ := finishes
      (part_runs q free built p s tight f.head (Slice.len (alloc.vec.Vec.deref v)))
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨t',run,last,same⟩ := finishes ((note.move (move.trans step).under le_rfl).register room key
      here)
    rw [run,bind_ok]
    exact returns rfl ⟨last,same,.inr at_,here,sound,state,step,wide⟩

/-- The entries of one row go to the end of another new row. -/
private theorem merged {one two : graph.Rows} {list : alloc.vec.Vec graph.Node}
    (new : g0.rows.val.length ≤ one.val) (base : b.rows.val.length ≤ one.val)
    (apart : two.val ≠ one.val) : ∀ (k : Nat) (g : graph.Graph) (j : Usize)
      (v : alloc.vec.Vec graph.Node), j.val + k = list.val.length → State Q b x y m g i r c →
    Moves m0 g0 m g → g.rows.val[two.val]? = some list → g.rows.val[one.val]? = some v →
    v.val.length + k + r ≤ y →
    rewrite.Rewrites.composed_loop g one two j ⦃ z => State Q b x y m z i r c ∧ Moves m0 g0 m z ∧
      z.rows.val.length = g.rows.val.length ∧ z.nodes = g.nodes ∧
      (∀ (j : Nat) w, j ≠ one.val → z.rows.val[j]? = some w → g.rows.val[j]? = some w) ∧
      ∀ w, z.rows.val[one.val]? = some w → w.val.length = v.val.length + k ⦄ := by
  intro k
  induction k with
  | zero =>
    intro g j v last p move read at_ _
    rw [rewrite.Rewrites.composed_loop.eq_def]
    unfold graph.Graph.bundle_items
    simp only [fetch,deref_val,read,bind_ok]
    rw [List.getElem?_eq_none (by omega)]
    refine returns rfl ⟨p,move,rfl,rfl,fun _ _ _ hit => hit,fun w hit => ?_⟩
    cases Option.some.inj (at_.symm.trans hit)
    rfl
  | succ k ih =>
    intro g j v last p move read at_ room
    rw [rewrite.Rewrites.composed_loop.eq_def]
    unfold graph.Graph.bundle_items
    simp only [fetch,deref_val,read,bind_ok]
    have low : j.val < list.val.length := by omega
    rw [List.getElem?_eq_getElem low]
    have inside := p.inside.rows list (List.mem_of_getElem? read) _ (List.getElem_mem low)
    obtain ⟨z,run,state,step,longer⟩ := finishes (p.put move new base inside fun v' hit => by
      cases Option.some.inj (at_.symm.trans hit)
      omega)
    dsimp only
    rw [run,bind_ok]
    simp only [lift,bind_ok]
    obtain ⟨w,here,size⟩ := longer.same v at_
    have next : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
      have := list.property
      rw [Structural.saturated]
      simp only [Usize.max,Usize.numBits,UScalar.ofNatCore_val_eq] at *
      omega
    obtain ⟨z',run,a,b',count,same,others,last⟩ := finishes (ih z
      (core.num.Usize.saturating_add j 1#usize) w (by omega) state step
      (longer.other _ _ apart read) here (by omega))
    refine returns run ⟨a,b',count.trans longer.count,same.trans longer.nodes,
      fun j' w' ne hit => ?_,fun w' hit => by rw [last w' hit,size]; omega⟩
    have was := others j' w' ne hit
    have low' := (List.getElem?_eq_some_iff.mp was).choose
    rw [longer.count] at low'
    have old := List.getElem?_eq_getElem low'
    exact old.trans ((longer.other _ _ ne old).symm.trans was)

/-- A list that is split into its own part and a shared rest. -/
private theorem composed_runs (q : Views h g) (free : ∀ j l, Q j (.Forwarding l))
    (built : ∀ j, Q j .Rebuilt) (p : State Q b x y m g (i+pass+pass) (r+pass+pass+1+pass+1) c)
    (s : Supplied w e) (note : Booked K g t z) (room : z < Usize.max) (tight : Tight h ps)
    (f : signature.lists.Form) :
    katlang_kernel.rewrite.Rewrites.composed t g m w ps f ⦃ o t' z' u _w => Booked K z' t' (z+1) ∧
      spent t' = spent t ∧ o.val < z'.rows.val.length ∧ State Q b x y u z' i r c ∧
      Moves m g u z' ∧ Swells g z' 0 ⦄ := by
  have before := p.under.rows.length_le
  have long : pass = 805306368 := rfl
  unfold katlang_kernel.rewrite.Rewrites.composed
  obtain ⟨⟨one,w1,g1,m1⟩,run,at_,here,sound,state,step,few,wide1⟩ := finishes
    (part_runs q free built p s tight 0#usize f.head)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨two,t1,g2,m2,w2⟩,run,note1,same1,place,inside,_,state,next,wide2⟩ := finishes
    (suffix_runs (q.move step) free built state sound note step room tight f)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have read := List.getElem?_eq_getElem here
  generalize g1.rows.val[one.val] = v at read
  have short := few one.val v at_.ge read
  have short1 := wide1 one.val v at_.ge read
  have apart : two.val ≠ one.val := by omega
  have again := next.under.row read
  have list := List.getElem?_eq_getElem inside
  have wide := state.left.wide _ (List.getElem_mem inside)
  obtain ⟨g3,run,last,moves,count,same,others,joined⟩ := finishes (merged (m0 := m) (g0 := g)
    (r := r) (at_.symm.le) (by omega) apart _ g2 0#usize v (by simp; rfl)
      (state.weaken le_rfl (by omega) le_rfl) (step.trans next) list again (by omega))
  rw [run,bind_ok]
  have here' : one.val < g3.rows.val.length := by
    rw [count]
    exact (List.getElem?_eq_some_iff.mp again).choose
  have through := step.trans next
  refine returns rfl ⟨note1.grow (by rw [same]) count.ge (by rw [moves.patterns,through.patterns])
    (by rw [moves.bodies,through.bodies]) le_rfl,same1,here',last,moves,?_⟩
  rintro T ⟨rows,old⟩ fit
  have sum := added_trans step.under next.under
  have equal : added g g3 = added g g2 := by unfold added; rw [same,count]
  have grow1 := step.under.rows.length_le
  have grow2 := next.under.rows.length_le
  have tail : (g2.rows.val[two.val]).val.length ≤ T + added g1 g2 := by
    rcases place with low | eq
    · have was := List.getElem?_eq_getElem low
      have := old _ (List.getElem_mem low)
      rw [Option.some.inj (list.symm.trans (through.under.row was))]
      exact this.trans (by omega)
    · exact (wide2 _ _ eq.ge list).trans (by omega)
  have size : g3.rows.val.length ≤ T + added g g2 := by
    rw [count]
    unfold added
    omega
  refine ⟨by omega,fun w' hit => ?_⟩
  obtain ⟨j,low,rfl⟩ := List.mem_iff_getElem.mp hit
  have was := List.getElem?_eq_getElem low
  by_cases eq : j = one.val
  · subst eq
    have := joined _ was
    omega
  · have back := others j _ eq was
    by_cases low1 : j < g.rows.val.length
    · have first := List.getElem?_eq_getElem low1
      rw [← Option.some.inj ((through.under.row first).symm.trans back)]
      exact (old _ (List.getElem_mem low1)).trans (by omega)
    · by_cases low2 : j < g1.rows.val.length
      · have first := List.getElem?_eq_getElem low2
        rw [← Option.some.inj ((next.under.row first).symm.trans back)]
        exact (wide1 j _ (by omega) first).trans (by omega)
      · exact (wide2 j _ (by omega) back).trans (by omega)

private theorem share_loop : ∀ (xs : List Usize) (it : core.slice.iter.Iter Usize) (key : catalog.Key),
    Rest it xs → key.symbols.val.length + xs.length ≤ Usize.max →
    rewrite.Rewrites.share_loop it key ⦃ k => k.symbols.val.length =
      key.symbols.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it key pending _
    have get := exhausted pending
    rw [rewrite.Rewrites.share_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl (by simp)
  | cons a xs ih =>
    intro it key pending room
    obtain ⟨j,get,rest⟩ := RustM2.more pending
    rw [rewrite.Rewrites.share_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.length_cons] at room ⊢
    obtain ⟨v,push,one⟩ := RustM2.push key.symbols a (by omega)
    rw [push,bind_ok]
    obtain ⟨k,run,eq⟩ := finishes (ih j {key with symbols := v} rest (by
      change v.val.length + _ ≤ _
      simp [one]; omega))
    refine returns run ?_
    change _ = v.val.length + _ at eq
    rw [eq]
    simp [one]
    omega

/-- The arguments of one demand, shared with equal ones. -/
theorem share_runs (q : Views h g) (choose : Elected h s) (free : ∀ j l, Q j (.Forwarding l))
    (built : ∀ j, Q j .Rebuilt) (p : State Q b x y m g (i+pass+pass) (r+pass+pass+1+pass+1) c)
    (sound : Supplied w e) (few : e + 4096 ≤ Usize.max) (note : Booked K g t z)
    (room : z + 1 < Usize.max) (titled : Titled m g) {owner : graph.Instance}
    (own : owner.val < h.bodies.val.length) {d : signature.seal.Demand}
    (callee : d.callee.val < h.bodies.val.length) (tight : Tight h d.patterns) :
    katlang_kernel.rewrite.Rewrites.share t g m w s owner d ⦃ o t' z' u => Booked K z' t' (z+2) ∧
      spent t' = spent t ∧ o.val < z'.rows.val.length ∧ State Q b x y u z' i r c ∧
      Moves m g u z' ∧ Swells g z' 0 ⦄ := by
  unfold katlang_kernel.rewrite.Rewrites.share
  obtain ⟨key,run,one,_⟩ := Ownership.pair 0#usize d.patterns
  dsimp only
  rw [run,bind_ok]
  obtain ⟨o,run,_⟩ := finishes (key_runs choose own)
  rw [run,bind_ok]
  refine via (fun k : catalog.Key => k.symbols.val.length ≤ 3) ?_ fun key1 size => ?_
  · split
    · obtain ⟨key2,run,two,_⟩ := Ownership.pair 1#usize owner
      rw [run,bind_ok]
      obtain ⟨v,push,eq⟩ := RustM2.push key2.symbols d.patterns (by
        simp [two]; have := RustM2.room; omega)
      rw [push,bind_ok]
      refine returns rfl ?_
      change v.val.length ≤ 3
      simp [eq,two]
    · exact returns rfl (by simp [one])
  obtain ⟨o1,run,_⟩ := finishes (uniform_runs choose callee)
  rw [run,bind_ok]
  refine via (fun k : catalog.Key => k.symbols.val.length ≤ 2063) ?_ fun key2 size => ?_
  · split
    · exact returns rfl (by omega)
    · obtain ⟨k,run,le⟩ := finishes (titled.view_key d.reference key1 (by omega))
      exact returns run (by omega)
  obtain ⟨it,run,rest⟩ := finishes (iter_runs w.key.symbols)
  rw [run,bind_ok]
  obtain ⟨key3,run,_⟩ := finishes (share_loop _ it key2 rest (by
    have := sound.symbols
    omega))
  rw [run,bind_ok]
  obtain ⟨o,run,known⟩ := finishes ((note.noted le_rfl).cached key3)
  rw [run,bind_ok]
  cases o with
  | some o => exact returns rfl ⟨note.move (.refl g) (by omega),rfl,known o rfl,
      p.weaken (by omega) (by omega) le_rfl,.refl m g,.same rfl⟩
  | none =>
    dsimp only
    obtain ⟨split,run,_⟩ := finishes (divided_runs choose key3)
    rw [run,bind_ok]
    have plain : (do
        let (args1,_,arena2,map2) ← katlang_kernel.rewrite.Builder.build w g m d.patterns
        Result.ok (t,arena2,map2,args1)) ⦃ t' z' u o => Booked K z' t' (z+1) ∧ spent t' = spent t ∧
          o.val < z'.rows.val.length ∧ State Q b x y u z' i r c ∧ Moves m g u z' ∧
            Swells g z' 0 ⦄ := by
      obtain ⟨⟨o,w',z',u⟩,run,low,state,move,_,wide⟩ := finishes (build_runs (i := i) (r := r) q free
        built (p.weaken (by omega) (by omega) le_rfl) sound tight)
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact returns rfl ⟨note.move move.under (Nat.le_succ z),rfl,low,state,move,
        .fresh wide move.under⟩
    refine via (fun a : rewrite.Rewrites × graph.Graph × overlay.Map × graph.Rows =>
      Booked K a.2.1 a.1 (z+1) ∧ spent a.1 = spent t ∧ a.2.2.2.val < a.2.1.rows.val.length ∧
        State Q b x y a.2.2.1 a.2.1 i r c ∧ Moves m g a.2.2.1 a.2.1 ∧ Swells g a.2.1 0) ?_ ?_
    · cases split
      · simp only [Bool.false_eq_true,↓reduceIte]
        exact plain
      · simp only [↓reduceIte]
        obtain ⟨form,run,_⟩ := finishes (composed_form choose d.patterns)
        rw [run,bind_ok]
        cases form with
        | none => exact plain
        | some f =>
          obtain ⟨⟨o,t',z',u,w'⟩,run,note',same,here,state,move,wide⟩ := finishes
            (composed_runs q free built p sound note (by omega) tight f)
          dsimp only
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          exact returns rfl ⟨note',same,here,state,move,wide⟩
    rintro ⟨t',z',u,o⟩ ⟨note',same,here,state,move,wide⟩
    simp only [uncurry_apply_pair] at *
    obtain ⟨t2,run,last,eq⟩ := finishes (note'.register room key3 here)
    rw [run,bind_ok]
    exact returns rfl ⟨last,eq.trans same,here,state,move,wide⟩

end RustM4.Configured.SourceRenewing

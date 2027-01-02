import Proofs.M4.SourceScheduledRewritingCalls

/-! One occurrence of a rewrite: the forwarded call, its new parts, the
inserted call, the lifted receiver and the marked spread. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly)
open Host.Storage (TermAddress)

variable {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map} {n o : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j z e : Nat} {t : rewrite.Rewrites}
  {s : signature.Selection} {sc : scope.Scopes} {used : graph.Instance → Prop}
  {id : graph.Instance}

theorem State.confirm (h : State Q b x y m g i r c) :
    overlay.Map.confirm m n ⦃ u => State Q b x y u g i r c ∧ Moves m g u g ⦄ := by
  unfold overlay.Map.confirm
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit]
  cases read : m.places.val[n.val]? with
  | none =>
    dsimp only
    refine returns rfl ?_
    simp only [RustM3.Slots.untouched]
    exact ⟨h,.refl m g⟩
  | some p =>
    let q : overlay.Place := {p with confirmed := true}
    have write := RustM3.write_val m.places n q
    refine returns (x := {m with places := RustM3.write m.places n q})
      rfl ⟨⟨h.under,h.inside,h.placed.set write ?_ ?_ ?_,h.left,h.sinks⟩,.refl g,rfl,rfl,rfl,
        Holds.set (p := q) (q := p) write read rfl rfl⟩
    · intro q same old
      cases Option.some.inj (read.symm.trans same)
      exact old
    · exact h.placed.targets p (List.mem_of_getElem? read)
    · exact h.placed.routes p (List.mem_of_getElem? read)

private theorem slots_zero : ∀ (xs : List graph.Node) (it : core.slice.iter.Iter graph.Node)
    (v : alloc.vec.Vec graph.Node), Rest it xs → v.val.length + xs.length ≤ Usize.max →
    rewrite.Rewrites.lifted_receiver_loop0 it v ⦃ w => w.val = v.val ++ xs ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v pending _
    rw [rewrite.Rewrites.lifted_receiver_loop0.eq_def,exhausted pending,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl (by simp)
  | cons a xs ih =>
    intro it v pending room
    obtain ⟨j,get,rest⟩ := RustM2.more pending
    simp only [List.length_cons] at room
    rw [rewrite.Rewrites.lifted_receiver_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨w,push,eq⟩ := RustM2.push v a (by omega)
    rw [push,bind_ok]
    obtain ⟨w',run,eq'⟩ := finishes (ih j w rest (by simp [eq]; omega))
    exact returns run (by rw [eq',eq]; simp)

private theorem slots_one : ∀ (xs : List graph.Node) (it : core.slice.iter.Iter graph.Node)
    (v : alloc.vec.Vec graph.Node), Rest it xs → v.val.length + xs.length ≤ Usize.max →
    rewrite.Rewrites.lifted_receiver_loop1 it v ⦃ w => w.val = v.val ++ xs ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v pending _
    rw [rewrite.Rewrites.lifted_receiver_loop1.eq_def,exhausted pending,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl (by simp)
  | cons a xs ih =>
    intro it v pending room
    obtain ⟨j,get,rest⟩ := RustM2.more pending
    simp only [List.length_cons] at room
    rw [rewrite.Rewrites.lifted_receiver_loop1.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨w,push,eq⟩ := RustM2.push v a (by omega)
    rw [push,bind_ok]
    obtain ⟨w',run,eq'⟩ := finishes (ih j w rest (by simp [eq]; omega))
    exact returns run (by rw [eq',eq]; simp)

/-- The marked receiver becomes the first argument of an extension call. -/
private theorem made (loose : Loose Q) (p : State Q h x y m g (i+2) (r+1) c)
    (low : o.val < g.nodes.val.length) {e : graph.Node} (from_ : e.val < g.nodes.val.length)
    {f : graph.Node} (last : f.val < g.nodes.val.length) (marker : graph.Member)
    {arguments : Option graph.Rows} (args : ∀ q, arguments = some q → q.val < g.rows.val.length)
    (loop : core.slice.iter.Iter graph.Node → alloc.vec.Vec graph.Node →
      Result (alloc.vec.Vec graph.Node))
    (spec : ∀ (xs : List graph.Node) (it : core.slice.iter.Iter graph.Node)
      (v : alloc.vec.Vec graph.Node), Rest it xs → v.val.length + xs.length ≤ Usize.max →
      loop it v ⦃ w => w.val = v.val ++ xs ⦄) :
    (do
      let (n1,map1,arena1) ← overlay.Map.spread m g e marker
      let slots ← alloc.vec.Vec.push (alloc.vec.Vec.new graph.Node) n1
      match arguments with
      | none =>
        let (bundle,arena2) ← graph.Graph.bundle arena1 slots
        let (out1,map2,arena3) ← overlay.Map.from map1 arena2 o (graph.Term.Call f bundle)
        Result.ok (out1,arena3,map2)
      | some rows =>
        let s ← graph.Graph.bundle_items arena1 rows
        let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s
        let slots1 ← loop iter slots
        let (bundle,arena2) ← graph.Graph.bundle arena1 slots1
        let (out1,map2,arena3) ← overlay.Map.from map1 arena2 o (graph.Term.Call f bundle)
        Result.ok (out1,arena3,map2)) ⦃ o' z u => o'.val < z.nodes.val.length ∧
          State Q h x y u z i r c ∧ Moves m g u z ⦄ := by
  obtain ⟨⟨n1,m1,g1⟩,run,here,state,move⟩ := finishes (State.spread (i := i+1) p from_
    (loose.spread _ marker))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨v,push,one⟩ := RustM2.push (alloc.vec.Vec.new graph.Node) n1 (by
    simp; have := RustM2.room; omega)
  rw [push,bind_ok]
  have one' : v.val = [n1] := by simpa using one
  -- a row with known entries, then the copy
  have finish : ∀ (w : alloc.vec.Vec graph.Node), (∀ j ∈ w.val, j.val < g1.nodes.val.length) →
      w.val.length + r ≤ y → (do
        let (bundle,arena2) ← graph.Graph.bundle g1 w
        let (out1,map2,arena3) ← overlay.Map.from m1 arena2 o (graph.Term.Call f bundle)
        Result.ok (out1,arena3,map2)) ⦃ o' z u => o'.val < z.nodes.val.length ∧
          State Q h x y u z i r c ∧ Moves m g u z ⦄ := by
    intro w inside short
    obtain ⟨⟨q,g2⟩,run,at_,state2,move2,_⟩ := finishes (state.row inside short)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    have both := move.trans move2
    obtain ⟨⟨o1,m2,g3⟩,run,a1,a2,a3⟩ := finishes (state2.from (t := .Call f q) (both.low low)
      (fun q hit => loose.still _ _ _ (state2.placed.origins _ q hit))
      (.ordinary ⟨both.low last,at_⟩))
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨a1,a2,both.trans a3⟩
  have room := state.left.rows
  cases arguments with
  | none =>
    refine finish v ?_ ?_
    · rw [one']
      intro j hit
      cases List.mem_singleton.mp hit
      exact here
    · have := p.inside
      by_contra bad
      rw [one'] at bad
      simp only [List.length_singleton] at bad
      omega
  | some q =>
    have low' : q.val < g1.rows.val.length := (args q rfl).trans_le move.under.rows.length_le
    have read := List.getElem?_eq_getElem low'
    generalize g1.rows.val[q.val] = list at read
    have wide := state.left.wide list (List.mem_of_getElem? read)
    have small := state.left.small.2
    dsimp only
    unfold graph.Graph.bundle_items
    simp only [fetch,deref_val,read,bind_ok]
    obtain ⟨it,run,rest⟩ := finishes (into_runs list)
    rw [run,bind_ok]
    obtain ⟨w,run,eq⟩ := finishes (spec list.val it v rest (by rw [one']; simp; omega))
    rw [run,bind_ok]
    refine finish w ?_ ?_
    · rw [eq,one']
      intro j hit
      rcases List.mem_append.mp hit with hit | hit
      · cases List.mem_singleton.mp hit
        exact here
      · exact state.inside.rows list (List.mem_of_getElem? read) j hit
    · rw [eq,one']
      simp
      omega

/-- The parts of a stored dot are stored. -/
theorem dot_parts (p : State Q h x y m g i r c) {e : graph.Expression}
    (read : g.nodes.val[n.val]? = some e) {a l k q f} (dot : e.term = .Dot a l k q f) :
    a.val < g.nodes.val.length ∧ f.val < g.nodes.val.length ∧
      ∀ z, q = some z → z.val < g.rows.val.length := by
  have ok := p.inside.terms e (List.mem_of_getElem? read)
  rw [dot] at ok
  cases ok with
  | ordinary ok => exact ⟨ok.1,ok.2.2.1,ok.2.2.2⟩

theorem lifted_runs (loose : Loose Q) (choose : Elected h s) (base : Inside h)
    (p : State Q h x y m g (i+2) (r+1) c) (here : n.val < h.nodes.val.length)
    (low : o.val < g.nodes.val.length) :
    rewrite.Rewrites.lifted_receiver g m s n o ⦃ o' z u => o'.val < z.nodes.val.length ∧
      State Q h x y u z i r c ∧ Moves m g u z ⦄ := by
  have keep : (Result.ok (o,g,m)) ⦃ o' z u => o'.val < z.nodes.val.length ∧
      State Q h x y u z i r c ∧ Moves m g u z ⦄ :=
    returns rfl ⟨low,p.weaken (by omega) (by omega) le_rfl,.refl m g⟩
  have here' : n.val < g.nodes.val.length := here.trans_le p.under.nodes.length_le
  unfold rewrite.Rewrites.lifted_receiver
  obtain ⟨e,read,_⟩ := expr_known here
  rw [(Admit.expr_iff ..).mpr (p.under.read read),bind_ok]
  cases kind : e.term with
  | Dot before _ _ _ _ =>
    have before' : before.val < h.nodes.val.length := by
      have ok := base.terms e (List.mem_of_getElem? read)
      rw [kind] at ok
      cases ok with
      | ordinary ok => exact ok.1
    dsimp only
    obtain ⟨e1,read1,run⟩ := expr_known low
    rw [run,bind_ok]
    cases kind1 : e1.term with
    | Dot receiver _ _ arguments fallback =>
      obtain ⟨one,two,three⟩ := dot_parts p read1 kind1
      dsimp only
      obtain ⟨q,_,run⟩ := at_runs' (p.placed.length ▸ here' : n.val < m.places.val.length)
      rw [run,bind_ok]
      refine via (fun _ => True) (by
        split <;> first
          | exact returns rfl trivial
          | (split <;> exact returns rfl trivial)) fun c1 _ => ?_
      split
      · obtain ⟨usage,run,_⟩ := finishes (usage_runs choose before')
        rw [run,bind_ok]
        cases usage.marker with
        | none => exact keep
        | some marker =>
          have before'' := before'.trans_le p.under.nodes.length_le
          obtain ⟨e2,_,run⟩ := expr_known before''
          obtain ⟨e3,_,run3⟩ := expr_known one
          dsimp only
          rw [run,bind_ok]
          refine via (fun _ => True) (by
            split <;> first
              | exact returns rfl trivial
              | (split <;> exact returns rfl trivial)) fun c2 _ => ?_
          refine via (fun _ => True) ?_ fun c3 _ => ?_
          · split
            · obtain ⟨q,_,run⟩ := at_runs' (p.placed.length ▸ before'' :
                before.val < m.places.val.length)
              rw [run,bind_ok]
              split <;> exact returns rfl trivial
            · exact returns rfl trivial
          split
          · rw [run3,bind_ok]
            refine via (fun _ => True) (by
              split <;> first
                | exact returns rfl trivial
                | (split <;> exact returns rfl trivial)) fun c4 _ => ?_
            split
            · exact made loose p low one two marker three _ slots_zero
            · exact keep
          · refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c4 _ => ?_
            split
            · rw [run3,bind_ok]
              refine via (fun _ => True) (by
                split <;> first
                  | exact returns rfl trivial
                  | (split <;> exact returns rfl trivial)) fun c5 _ => ?_
              split
              · exact made loose p low one two marker three _ slots_one
              · exact keep
            · exact keep
      · exact keep
    | _ => exact keep
  | _ => exact keep

theorem marked_ends (p : State Q h x y m g i r c) (low : o.val < g.nodes.val.length) :
    rewrite.Rewrites.marked_call g m o ⦃ _o => True ⦄ := by
  unfold rewrite.Rewrites.marked_call
  obtain ⟨e,_,run⟩ := expr_known low
  obtain ⟨q,_,run'⟩ := at_runs' (p.placed.length ▸ low : o.val < m.places.val.length)
  rw [run,bind_ok]
  split <;> first
    | exact returns rfl trivial
    | (split
       · rw [run',bind_ok]
         split <;> first
           | exact returns rfl trivial
           | (split <;> exact returns rfl trivial)
       · exact returns rfl trivial)

/-- What one occurrence may add: expressions, and rows or entries. -/
def nodesEach : Nat := 3 * walk + 8

def rowsEach : Nat := 4 * walk + 8

theorem occurrence_runs (loose : Loose Q) (q : Reaches h sc used) (lists : Readable h)
    (choose : Elected h s) (base : Inside h) (same : g.patterns = h.patterns)
    (p : State Q h x y m g (i+nodesEach) (r+rowsEach) (c+1)) (note : Noted g t z)
    (titled : Titled m g) (mine : used id) (low : id.val < h.bodies.val.length)
    (here : n.val < h.nodes.val.length) (room : z + 536870928 ≤ Usize.max)
    (fit : 72057594306363392 ≤ Usize.max) (mt : budget.Meter) :
    rewrite.Rewrites.occurrence t g m sc s (id,n) mt ⦃ t' z' u _m =>
      Noted z' t' (z + 536870928) ∧ State Q h x y u z' i r c ∧ Moves m g u z' ⦄ := by
  have cost : nodesEach = 3 * walk + 8 := rfl
  have cost' : rowsEach = 4 * walk + 8 := rfl
  unfold rewrite.Rewrites.occurrence
  simp only [uncurry_apply_pair]
  obtain ⟨before,run⟩ : ∃ k, rewrite.records g = .ok k := ⟨_,rfl⟩
  rw [run,bind_ok]
  obtain ⟨usage,run,mem⟩ := finishes (usage_runs choose here)
  rw [run,bind_ok]
  -- a confirmed miss
  refine via (fun f : overlay.Map × Bool => State Q h x y f.1 g (i+nodesEach) (r+rowsEach) (c+1) ∧
    Moves m g f.1 g) ?_ ?_
  · split
    · exact returns rfl ⟨p,.refl m g⟩
    · obtain ⟨b1,run,_⟩ := finishes (value_runs (s := s) (.Guarded _))
      rw [run,bind_ok]
      split
      · obtain ⟨u,run,a1,a2⟩ := finishes (p.confirm (n := n))
        rw [run,bind_ok]
        exact returns rfl ⟨a1,a2⟩
      · exact returns rfl ⟨p,.refl m g⟩
  rintro ⟨m1,certain⟩ ⟨p1,move1⟩
  simp only [uncurry_apply_pair]
  dsimp only at p1 move1
  -- the forwarded call
  have reads : Reads h g := ⟨lists,same,p.under.stable.names⟩
  obtain ⟨⟨o1,t1,g1,m2,mt1⟩,run,low1,note1,p2,move2⟩ := finishes (forward_runs
    (i := i+2*walk+7) (r := r+3*walk+7) (c := c+1) loose q reads choose
    (p1.weaken (by omega) (by omega) le_rfl) note mine low here (by omega) fit mt)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have move2 := move1.trans move2
  -- its parts
  refine via (fun f : graph.Graph × overlay.Map × graph.Node => f.2.2.val < f.1.nodes.val.length ∧
    State Q h x y f.2.1 f.1 (i+2*walk+6) (r+3*walk+6) c ∧ Moves m g f.2.1 f.1 ∧
      Noted f.1 t1 (z+536870918)) ?_ ?_
  · split
    · have at_ : n.val < g1.nodes.val.length := here.trans_le p2.under.nodes.length_le
      obtain ⟨⟨o2,m3,g2⟩,run,a1,a2,a3⟩ := finishes (State.children (i := i+2*walk+6) (r := r+3*walk+6)
        p2 at_ (fun q hit => loose.still _ _ _ (p2.placed.origins _ q hit)))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact returns rfl ⟨a1,a2,move2.trans a3,note1.move a3.under le_rfl⟩
    · exact returns rfl ⟨low1,p2.weaken (by omega) (by omega) (by omega),move2,note1⟩
  rintro ⟨g2,m3,o2⟩ ⟨low2,p3,move3,note2⟩
  simp only [uncurry_apply_pair]
  dsimp only at low2 p3 move3 note2
  refine via (fun f : overlay.Map => State Q h x y f g2 (i+2*walk+6) (r+3*walk+6) c ∧
    Moves m g f g2) ?_ ?_
  · split
    · obtain ⟨q1,read,run⟩ := at_runs' (p3.placed.length ▸ low2 : o2.val < m3.places.val.length)
      rw [run,bind_ok]
      have routes := p3.placed.routes q1 (List.mem_of_getElem? read)
      refine via (fun f : «structure».Route => ∀ q, f = .Declared q → q.val < h.members.val.length)
        ?_ fun route ok => ?_
      · split
        · exact returns rfl (by simp)
        · exact returns rfl routes
        · exact returns rfl routes
        · exact returns rfl (by simp)
        · refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun c1 _ => ?_
          exact returns rfl (by simp)
        · exact returns rfl (by simp)
      obtain ⟨u,run,a1,a2⟩ := finishes (p3.stamp (n := o2) (o := q1.fallback) ok)
      exact returns run ⟨a1,move3.trans a2⟩
    · exact returns rfl ⟨p3,move3⟩
  rintro m4 ⟨p4,move4⟩
  -- the demanded call
  have reads2 : Reads h g2 := reads.move move4
  obtain ⟨⟨o3,t2,g3,m5,mt2⟩,run,note3,p5,move5,known⟩ := finishes (demanded_runs (n := n) (id := id)
    (i := i+4) (r := r+2) (c := c) loose q reads2 choose (p4.weaken (by omega) (by omega) le_rfl)
    note2 (titled.move move4) low here (by omega) fit mt1)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have low3 := move5.low low2
  have move5 := move4.trans move5
  refine via (fun f : rewrite.Rewrites × graph.Graph × overlay.Map × graph.Node =>
    f.2.2.2.val < f.2.1.nodes.val.length ∧ State Q h x y f.2.2.1 f.2.1 (i+3) (r+2) c ∧
      Moves m g f.2.2.1 f.2.1 ∧ Noted f.2.1 f.1 (z+536870923)) ?_ ?_
  · cases o3 with
    | none => exact returns rfl ⟨low3,p5.weaken (by omega) le_rfl le_rfl,move5,
        note3.move (.refl _) (by omega)⟩
    | some pair =>
      obtain ⟨d,args⟩ := pair
      obtain ⟨a1,a2,a3⟩ := known d args rfl
      simp only [uncurry_apply_pair]
      obtain ⟨⟨o4,t3,g4,m6⟩,run,b1,b2,b3,b4⟩ := finishes (insert_runs (i := i+3) (d := d) (id := id)
        loose p5 note3 (by omega) low3 a1 low a2 a3)
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact returns rfl ⟨b1,b3,move5.trans b4,b2⟩
  rintro ⟨t3,g4,m6,o4⟩ ⟨low4,p6,move6,note4⟩
  simp only [uncurry_apply_pair]
  dsimp only at low4 p6 move6 note4
  obtain ⟨⟨o5,g5,m7⟩,run,low5,p7,move7⟩ := finishes (lifted_runs (i := i+1) (r := r+1) (n := n)
    loose choose base p6 here low4)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have move8 := move6.trans move7
  have note5 := note4.move move7.under (le_refl _)
  refine via (fun f : graph.Graph × overlay.Map × graph.Node => f.2.2.val < f.1.nodes.val.length ∧
    State Q h x y f.2.1 f.1 i r c ∧ Moves m g f.2.1 f.1 ∧ Noted f.1 t3 (z+536870923)) ?_ ?_
  · have keep := returns (x := (g5,m7,o5)) rfl (P := fun f : graph.Graph × overlay.Map × graph.Node =>
      f.2.2.val < f.1.nodes.val.length ∧ State Q h x y f.2.1 f.1 i r c ∧ Moves m g f.2.1 f.1 ∧
        Noted f.1 t3 (z+536870923)) ⟨low5,p7.weaken (by omega) (by omega) le_rfl,move8,note5⟩
    split
    · exact keep
    · rename_i marker _
      obtain ⟨b1,run,_⟩ := finishes (marked_ends p7 low5)
      rw [run,bind_ok]
      split
      · have at_ : n.val < m7.places.val.length := by
          rw [p7.placed.length]
          exact here.trans_le p7.under.nodes.length_le
        obtain ⟨q1,_,run⟩ := at_runs' at_
        unfold overlay.Map.source
        rw [run,bind_ok]
        refine via (fun _ => True) (by split <;> exact returns rfl trivial) fun raw _ => ?_
        cases raw with
        | none => exact keep
        | some raw =>
          obtain ⟨o6,run,_⟩ := finishes (q.places raw)
          dsimp only
          rw [run,bind_ok]
          refine via (fun _ => True) (by
            split <;> first
              | exact returns rfl trivial
              | (split <;> exact returns rfl trivial)) fun c1 _ => ?_
          split
          · obtain ⟨⟨o7,m8,g6⟩,run,a1,a2,a3⟩ := finishes (State.spread (i := i)
              (p7.weaken le_rfl (Nat.le_succ r) le_rfl) low5 (loose.spread _ marker))
            rw [run,bind_ok]
            simp only [uncurry_apply_pair]
            exact returns rfl ⟨a1,a2,move8.trans a3,note5.move a3.under le_rfl⟩
          · exact keep
      · exact keep
  rintro ⟨g6,m8,o6⟩ ⟨low6,p8,move9,note6⟩
  simp only [uncurry_apply_pair]
  dsimp only at low6 p8 move9 note6
  obtain ⟨m9,run,a1,a2⟩ := finishes (p8.replace (n := n)
    (here.trans_le p8.under.nodes.length_le) low6)
  rw [run,bind_ok]
  obtain ⟨after,run⟩ : ∃ k, rewrite.records g6 = .ok k := ⟨_,rfl⟩
  rw [run,bind_ok]
  simp only [lift,bind_ok]
  obtain ⟨paid,mt3,run⟩ := allocate_ends mt2 (core.num.Usize.saturating_sub after before)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  exact returns rfl ⟨note6.move (.refl _) (by omega),a1,move9.trans a2⟩

end RustM4.Configured.SourceScheduledRewriting

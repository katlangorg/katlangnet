import Proofs.M4.SourceRenewingCalls

/-! One occurrence of a metered rewrite. At its end it pays for the expressions and the rows that it
added. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting
open SourceScheduledResolution (truly)
open SourceChoosing (Later)

variable {K : graph.Node → Prop} {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map}
  {n o : graph.Node} {Q : Nat → overlay.Origin → Prop} {x y i r c j z e P : Nat}
  {t : rewrite.Rewrites} {s : signature.Selection} {sc : scope.Scopes}
  {used : graph.Instance → Prop} {id : graph.Instance} {d : signature.seal.Demand}
  {mt mt' : budget.Meter}

/-! ## The demanded call -/

private theorem Booked.arrange (a : Booked K p t z) (room : z < Usize.max) (key : catalog.Key)
    {q : graph.Rows} (low : q.val < p.rows.val.length) :
    ∃ l, catalog.Table.insert t.arranged key q = .ok l ∧ Booked K p {t with arranged := l} (z+1) := by
  unfold catalog.Table.insert
  obtain ⟨⟨⟨_,new⟩,d⟩,run,few⟩ := finishes (a.arranged.1.intern key room)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have up := a.move (.refl p) (Nat.le_succ z)
  have size := a.arranged.2.1
  cases new
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨_,rfl,up.lifted,up.ordinary,⟨few,size.trans (Nat.le_succ z),a.arranged.2.2⟩,up.calls,
      up.applications,up.issues⟩
  · simp only [↓reduceIte]
    obtain ⟨v,push,eq⟩ := RustM2.push t.arranged.values q (by omega)
    rw [push,bind_ok]
    refine ⟨_,rfl,up.lifted,up.ordinary,⟨few,by
      change v.val.length ≤ _
      simp [eq]; omega,?_⟩,up.calls,up.applications,up.issues⟩
    intro q' hit
    rw [eq,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact a.arranged.2.2 q' hit
    · exact low

/-- The arguments of a demand come from the bindings around the owner. -/
private theorem demanded_runs (loose : Loose Q) (q : Reaches h sc used) (lists : Views h g)
    (choose : Elected h s) (few : Compact h s)
    (p : State Q h x y m g (i+pass+pass) (r+pass+pass+1+pass+1) c) (note : Booked K g t z)
    (titled : Titled m g) (low : id.val < h.bodies.val.length) (here : n.val < h.nodes.val.length)
    (room : z + 3 ≤ Usize.max) (paid : Paid t mt P) :
    katlang_kernel.rewrite.Rewrites.demanded t g m sc s (id,n) mt ⦃ o t' z' u m' => Booked K z' t' (z + 3) ∧
      Later mt m' ∧ Paid t' m' P ∧ State Q h x y u z' i r c ∧ Moves m g u z' ∧ Swells g z' 0 ∧
      ∀ d a, o = some (d,a) → a.val < z'.rows.val.length ∧ d.reference.val < z'.nodes.val.length ∧
        d.patterns.val < z'.patterns.val.length ⦄ := by
  have fit := RustM3.Driver.platform
  have less : State Q h x y m g i r c := p.weaken (by omega) (by omega) le_rfl
  have keep : ∀ (m' : budget.Meter), Later mt m' →
      (Result.ok ((none : Option (signature.seal.Demand × graph.Rows)),t,g,m,m')) ⦃ o t' z' u m' =>
        Booked K z' t' (z + 3) ∧ Later mt m' ∧ Paid t' m' P ∧ State Q h x y u z' i r c ∧
          Moves m g u z' ∧ Swells g z' 0 ∧ ∀ d a, o = some (d,a) →
            a.val < z'.rows.val.length ∧ d.reference.val < z'.nodes.val.length ∧
              d.patterns.val < z'.patterns.val.length ⦄ :=
    fun m' after => returns rfl ⟨note.move (.refl g) (by omega),after,paid.later after rfl,less,
      .refl m g,.same rfl,by simp⟩
  unfold katlang_kernel.rewrite.Rewrites.demanded
  simp only [uncurry_apply_pair]
  obtain ⟨usage,run,mem⟩ := finishes (usage_runs choose here)
  rw [run,bind_ok]
  cases want : usage.demand with
  | none => exact keep mt (.refl mt)
  | some d =>
    obtain ⟨one,two,three⟩ := choose.demands usage mem d want
    have tight := few.demands usage mem d want
    have one' : d.reference.val < g.nodes.val.length := one.trans_le p.under.nodes.length_le
    have three' : d.patterns.val < g.patterns.val.length := by rw [lists.patterns]; exact three
    dsimp only
    split
    · exact keep mt (.refl mt)
    · obtain ⟨key,run,size,_⟩ := Ownership.pair id d.patterns
      rw [run,bind_ok]
      obtain ⟨b,run,_⟩ := finishes (uniform_runs choose two)
      rw [run,bind_ok]
      refine via (fun _ => True) ?_ fun key1 _ => ?_
      · split
        · exact returns rfl trivial
        · exact truly (titled.view_key d.reference key (by simp [size]; omega))
      obtain ⟨⟨b1,m1⟩,run,after⟩ := finishes (spends mt (alloc.vec.Vec.len key1.symbols))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      split
      · obtain ⟨o,run,known⟩ := finishes ((note.noted le_rfl).table key1)
        rw [run,bind_ok]
        cases o with
        | some rows =>
          refine returns rfl ⟨note.move (.refl g) (by omega),after,paid.later after rfl,less,
            .refl m g,.same rfl,?_⟩
          rintro _ _ ⟨⟩
          exact ⟨known rows rfl,one',three'⟩
        | none =>
          dsimp only
          obtain ⟨⟨o,m2⟩,run,later,good⟩ := finishes (sources_runs (note.noted le_rfl) q lists low
            tight m1)
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          cases o with
          | none => exact keep m2 (after.trans later)
          | some w =>
            obtain ⟨⟨rows,t1,z1,u1⟩,run,next,eq,row,state,move,wide⟩ := finishes (share_runs lists
              choose loose.forwarding loose.rebuilt p (good w rfl) (by omega) note (by omega) titled
                low two tight)
            dsimp only
            rw [run,bind_ok]
            simp only [uncurry_apply_pair]
            obtain ⟨l,run,last⟩ := next.arrange (by omega) key1 row
            rw [run,bind_ok]
            refine returns rfl ⟨last,after.trans later,paid.later (after.trans later) eq,state,move,
              wide,?_⟩
            rintro _ _ ⟨⟩
            exact ⟨row,move.low one',three'.trans_le move.under.patterns.length_le⟩
      · exact keep m1 after

private theorem insert_runs (loose : Loose Q) (p : State Q h x y m g (i+1) r c) (note : Booked K g t z)
    (room : z < Usize.max) (low : n.val < g.nodes.val.length) {q : graph.Rows}
    (args : q.val < g.rows.val.length) (own : id.val < h.bodies.val.length)
    (from_ : d.reference.val < g.nodes.val.length) (list : d.patterns.val < g.patterns.val.length) :
    rewrite.Rewrites.insert_call t g m id d n q ⦃ o t' z' u => o.val < z'.nodes.val.length ∧
      Booked K z' t' (z+1) ∧ spent t' = spent t ∧ State Q h x y u z' i r c ∧ Moves m g u z' ∧
        Swells g z' 0 ⦄ := by
  unfold rewrite.Rewrites.insert_call
  obtain ⟨⟨o,z',u⟩,run,here,state,move,wide⟩ := finishes (invoke_wide loose p low args)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨v,push,last,eq⟩ := (note.move move.under le_rfl).apply (f := ⟨id,d,o,q,false⟩) room
    ⟨by rw [state.under.count]; exact own,move.low from_,by
      dsimp only
      rw [move.patterns]
      exact list,here,args.trans_le move.under.rows.length_le⟩
  rw [push,bind_ok]
  exact returns rfl ⟨here,last,eq,state,move,wide⟩

/-! ## The growth of the other steps -/

private theorem children_wide (p : State Q b x y m g (i+1) (r+1) (c+1))
    (low : n.val < g.nodes.val.length)
    (origin : ∀ p, m.places.val[n.val]? = some p → Q g.nodes.val.length p.origin) :
    overlay.Map.children m g n ⦃ o u z => o.val < z.nodes.val.length ∧ State Q b x y u z i r c ∧
      Moves m g u z ∧ Swells g z 1 ⦄ := by
  obtain ⟨⟨o,u,z⟩,run,here,state,move⟩ := finishes (State.children p low origin)
  refine returns run ⟨here,state,move,.tight fun T broad fit => ?_⟩
  obtain ⟨_,again,_,last,_⟩ := finishes (State.children (r := 0) (squeeze p broad fit) low origin)
  cases Result.ok_injective (run.symm.trans again)
  exact broad_left last

private theorem lifted_wide (loose : Loose Q) (choose : Elected h s) (base : Inside h)
    (p : State Q h x y m g (i+2) (r+1) c) (here : n.val < h.nodes.val.length)
    (low : o.val < g.nodes.val.length) :
    rewrite.Rewrites.lifted_receiver g m s n o ⦃ o' z u => o'.val < z.nodes.val.length ∧
      State Q h x y u z i r c ∧ Moves m g u z ∧ Swells g z 1 ⦄ := by
  obtain ⟨⟨o',z,u⟩,run,high,state,move⟩ := finishes (lifted_runs loose choose base p here low)
  refine returns run ⟨high,state,move,.tight fun T broad fit => ?_⟩
  obtain ⟨_,again,_,last,_⟩ := finishes (lifted_runs (r := 0) loose choose base
    (squeeze p broad fit) here low)
  cases Result.ok_injective (run.symm.trans again)
  exact broad_left last

private theorem spread_wide (p : State Q b x y m g (i+1) r c) {z : graph.Node}
    (low : z.val < g.nodes.val.length) {l : graph.Member}
    (origin : Q g.nodes.val.length (.Spread l)) :
    overlay.Map.spread m g z l ⦃ o u w => o.val < w.nodes.val.length ∧ State Q b x y u w i r c ∧
      Moves m g u w ∧ Swells g w 0 ⦄ := by
  obtain ⟨⟨o,u,w⟩,run,here,state,move⟩ := finishes (State.spread p low origin)
  refine returns run ⟨here,state,move,.tight fun T broad fit => ?_⟩
  obtain ⟨_,again,_,last,_⟩ := finishes (State.spread (squeeze p broad fit) low origin)
  cases Result.ok_injective (run.symm.trans again)
  exact broad_left last

/-! ## The records -/

/-- The expressions and the rows of a program. -/
def extent (g : graph.Graph) : Nat := g.nodes.val.length + g.rows.val.length

theorem extent_added (under : Under g k) : extent k = extent g + added g k := by
  have := under.nodes.length_le
  have := under.rows.length_le
  unfold extent added
  omega

private theorem records_runs (g : graph.Graph) :
    katlang_kernel.rewrite.records g ⦃ i => i.val = min Usize.max (extent g) ⦄ := by
  unfold katlang_kernel.rewrite.records
  refine returns rfl ?_
  rw [Structural.saturated]
  rfl

/-- The charge at the end of an occurrence. If it succeeds, it covers all new expressions and rows. -/
private theorem settle (under : Under g k) (small : extent g ≤ 692060160) {before after : Usize}
    (one : before.val = min Usize.max (extent g)) (two : after.val = min Usize.max (extent k))
    (limit : left mt ≤ 16777216) :
    budget.Meter.allocate mt (core.num.Usize.saturating_sub after before) ⦃ _b m' => Later mt m' ∧
      (m'.failure = none → left m' + added g k ≤ left mt) ⦄ := by
  have fit := RustM3.Driver.platform
  obtain ⟨⟨b,m'⟩,run,later,yes,no⟩ := finishes (charge mt (core.num.Usize.saturating_sub after before))
  refine returns run ⟨later,fun clean => ?_⟩
  cases b with
  | false => exact absurd clean (no rfl)
  | true =>
    have cost := (yes rfl).2
    have sum := extent_added under
    rw [RustM3.sub_val,one,two] at cost
    omega

/-! ## The occurrence -/

/-- The room of one occurrence: expressions, and rows or entries. -/
def nodesEach : Nat := 3 * pass + 8

def rowsEach : Nat := 4 * pass + 8

theorem occurrence_runs (loose : Loose Q) (q : Reached h sc used) (lists : Views h g)
    (choose : Elected h s) (few : Compact h s) (base : Inside h)
    (p : State Q h x y m g (i+nodesEach) (r+rowsEach) (c+1)) (note : Booked K g t z)
    (titled : Titled m g) (mine : used id) (low : id.val < h.bodies.val.length)
    (here : n.val < h.nodes.val.length) (kept : K n) (room : z + 5 ≤ Usize.max) (paid : Paid t mt P)
    (most : P ≤ 16777216) (small : mt.failure = none → extent g ≤ 692060160) :
    katlang_kernel.rewrite.Rewrites.occurrence t g m sc s (id,n) mt ⦃ t' z' u m' =>
      Booked K z' t' (z + 5) ∧ Later mt m' ∧ Paid t' m' P ∧ State Q h x y u z' i r c ∧
        Moves m g u z' ∧ Swells g z' 2 ∧
        (m'.failure = none → left m' + added g z' ≤ left mt) ⦄ := by
  have cost : nodesEach = 3 * pass + 8 := rfl
  have cost' : rowsEach = 4 * pass + 8 := rfl
  unfold katlang_kernel.rewrite.Rewrites.occurrence
  simp only [uncurry_apply_pair]
  obtain ⟨before,run,first⟩ := finishes (records_runs g)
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
  obtain ⟨⟨o1,t1,g1,m2,mt1⟩,run,low1,note1,later1,paid1,p2,move2,wide1⟩ := finishes (forwards_runs
    (i := i+2*pass+7) (r := r+3*pass+7) (c := c+1) loose q lists choose few
    (p1.weaken (by omega) (by omega) le_rfl) note mine low here kept (by omega) paid most)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have under1 := move2.under
  have move2 := move1.trans move2
  -- its parts
  refine via (fun f : graph.Graph × overlay.Map × graph.Node => f.2.2.val < f.1.nodes.val.length ∧
    State Q h x y f.2.1 f.1 (i+2*pass+6) (r+3*pass+6) c ∧ Moves m g f.2.1 f.1 ∧
      Booked K f.1 t1 (z+1) ∧ Swells g f.1 1) ?_ ?_
  · split
    · have at_ : n.val < g1.nodes.val.length := here.trans_le p2.under.nodes.length_le
      obtain ⟨⟨o2,m3,g2⟩,run,a1,a2,a3,a4⟩ := finishes (children_wide (i := i+2*pass+6)
        (r := r+3*pass+6) p2 at_ (fun q hit => loose.still _ _ _ (p2.placed.origins _ q hit)))
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact returns rfl ⟨a1,a2,move2.trans a3,note1.move a3.under le_rfl,
        wide1.trans a4 under1 a3.under⟩
    · exact returns rfl ⟨low1,p2.weaken (by omega) (by omega) (by omega),move2,note1,
        wide1.more (by omega)⟩
  rintro ⟨g2,m3,o2⟩ ⟨low2,p3,move3,note2,wide2⟩
  simp only [uncurry_apply_pair]
  dsimp only at low2 p3 move3 note2 wide2
  refine via (fun f : overlay.Map => State Q h x y f g2 (i+2*pass+6) (r+3*pass+6) c ∧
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
  obtain ⟨⟨o3,t2,g3,m5,mt2⟩,run,note3,later2,paid2,p5,move5,wide3,known⟩ := finishes (demanded_runs
    (n := n) (id := id) (i := i+4) (r := r+2) (c := c) loose q.toReaches (lists.move move4) choose few
    (p4.weaken (by omega) (by omega) le_rfl) note2 (titled.move move4) low here (by omega) paid1)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have low3 := move5.low low2
  have wide3 := wide2.trans wide3 move4.under move5.under
  have move5 := move4.trans move5
  refine via (fun f : rewrite.Rewrites × graph.Graph × overlay.Map × graph.Node =>
    f.2.2.2.val < f.2.1.nodes.val.length ∧ State Q h x y f.2.2.1 f.2.1 (i+3) (r+2) c ∧
      Moves m g f.2.2.1 f.2.1 ∧ Booked K f.2.1 f.1 (z+5) ∧ Paid f.1 mt2 P ∧ Swells g f.2.1 1) ?_ ?_
  · cases o3 with
    | none => exact returns rfl ⟨low3,p5.weaken (by omega) le_rfl le_rfl,move5,
        note3.move (.refl _) (by omega),paid2,wide3⟩
    | some pair =>
      obtain ⟨d,args⟩ := pair
      obtain ⟨a1,a2,a3⟩ := known d args rfl
      simp only [uncurry_apply_pair]
      obtain ⟨⟨o4,t3,g4,m6⟩,run,b1,b2,eq,b3,b4,b5⟩ := finishes (insert_runs (i := i+3) (d := d)
        (id := id) loose p5 note3 (by omega) low3 a1 low a2 a3)
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact returns rfl ⟨b1,b3,move5.trans b4,b2,paid2.later (.refl mt2) eq,
        wide3.trans b5 move5.under b4.under⟩
  rintro ⟨t3,g4,m6,o4⟩ ⟨low4,p6,move6,note4,paid3,wide4⟩
  simp only [uncurry_apply_pair]
  dsimp only at low4 p6 move6 note4 paid3 wide4
  obtain ⟨⟨o5,g5,m7⟩,run,low5,p7,move7,wide5⟩ := finishes (lifted_wide (i := i+1) (r := r+1) (n := n)
    loose choose base p6 here low4)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have wide5 := wide4.trans wide5 move6.under move7.under
  have move8 := move6.trans move7
  have note5 := note4.move move7.under (le_refl _)
  refine via (fun f : graph.Graph × overlay.Map × graph.Node => f.2.2.val < f.1.nodes.val.length ∧
    State Q h x y f.2.1 f.1 i r c ∧ Moves m g f.2.1 f.1 ∧ Booked K f.1 t3 (z+5) ∧ Swells g f.1 2)
    ?_ ?_
  · have keep := returns (x := (g5,m7,o5)) rfl (P := fun f : graph.Graph × overlay.Map × graph.Node =>
      f.2.2.val < f.1.nodes.val.length ∧ State Q h x y f.2.1 f.1 i r c ∧ Moves m g f.2.1 f.1 ∧
        Booked K f.1 t3 (z+5) ∧ Swells g f.1 2) ⟨low5,p7.weaken (by omega) (by omega) le_rfl,move8,
          note5,wide5⟩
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
          · obtain ⟨⟨o7,m8,g6⟩,run,a1,a2,a3,a4⟩ := finishes (spread_wide (i := i)
              (p7.weaken le_rfl (Nat.le_succ r) le_rfl) low5 (loose.spread _ marker))
            rw [run,bind_ok]
            simp only [uncurry_apply_pair]
            exact returns rfl ⟨a1,a2,move8.trans a3,note5.move a3.under le_rfl,
              wide5.trans a4 move8.under a3.under⟩
          · exact keep
      · exact keep
  rintro ⟨g6,m8,o6⟩ ⟨low6,p8,move9,note6,wide6⟩
  simp only [uncurry_apply_pair]
  dsimp only at low6 p8 move9 note6 wide6
  obtain ⟨m9,run,a1,a2⟩ := finishes (p8.replace (n := n)
    (here.trans_le p8.under.nodes.length_le) low6)
  rw [run,bind_ok]
  obtain ⟨after,run,last⟩ := finishes (records_runs g6)
  rw [run,bind_ok]
  simp only [lift,bind_ok]
  -- the charge
  have all := later1.trans later2
  have limit : left mt2 ≤ 16777216 := by unfold Paid at paid3; omega
  by_cases clean : mt.failure = none
  · obtain ⟨⟨b1,mt3⟩,run,later3,covers⟩ := finishes (settle move9.under (small clean) first last limit)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨note6,all.trans later3,paid3.later later3 rfl,a1,move9.trans a2,wide6,
      fun good => (covers good).trans (left_later all)⟩
  · obtain ⟨⟨b1,mt3⟩,run,later3,_⟩ := finishes (charge mt2 (core.num.Usize.saturating_sub after before))
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨note6,all.trans later3,paid3.later later3 rfl,a1,move9.trans a2,wide6,
      fun good => absurd ((all.trans later3).clean good) clean⟩

end RustM4.Configured.SourceRenewing

import Proofs.M4.SourceScheduledRewritingState
import Proofs.M4.DetectionPlacement

/-! The common part of detection and rewriting. Both passes append
expressions, rows and chains to a program and keep one place for every
expression. Each step uses a counted share of the remaining room. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open Host.Storage (TermAddress)
open Access.Placement (Stable)

/-- Everything stored in the tables names something stored in the tables. -/
structure Inside (g : graph.Graph) : Prop where
  bodies : ∀ a ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length a
  terms : ∀ e ∈ g.nodes.val, TermAddress g g.bodies.val.length e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  operands : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  chains : ∀ v ∈ g.links.val, 2 + 2 * v.val.length ≤ Usize.max

/-- The tables grow at their end only. -/
structure Under (g h : graph.Graph) : Prop where
  stable : Stable g h
  nodes : g.nodes.val <+: h.nodes.val
  rows : g.rows.val <+: h.rows.val
  links : g.links.val <+: h.links.val
  patterns : g.patterns.val <+: h.patterns.val

variable {b g h k : graph.Graph} {m u v : overlay.Map} {n : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j : Nat}

theorem Under.refl (g : graph.Graph) : Under g g :=
  ⟨.refl g,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩

theorem Under.trans (a : Under g h) (b : Under h k) : Under g k :=
  ⟨a.stable.trans b.stable,a.nodes.trans b.nodes,a.rows.trans b.rows,a.links.trans b.links,
    a.patterns.trans b.patterns⟩

theorem Under.read (a : Under g h) {i : Nat} {e : graph.Expression}
    (read : g.nodes.val[i]? = some e) : h.nodes.val[i]? = some e := by
  obtain ⟨xs,eq⟩ := a.nodes
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem Under.row (a : Under g h) {i : Nat} {e : alloc.vec.Vec graph.Node}
    (read : g.rows.val[i]? = some e) : h.rows.val[i]? = some e := by
  obtain ⟨xs,eq⟩ := a.rows
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem Under.link (a : Under g h) {i : Nat} {e : alloc.vec.Vec graph.Link}
    (read : g.links.val[i]? = some e) : h.links.val[i]? = some e := by
  obtain ⟨xs,eq⟩ := a.links
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem Under.pattern (a : Under g h) {i : Nat} {e : alloc.vec.Vec graph.Pattern}
    (read : g.patterns.val[i]? = some e) : h.patterns.val[i]? = some e := by
  obtain ⟨xs,eq⟩ := a.patterns
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem Under.count (a : Under g h) : h.bodies.val.length = g.bodies.val.length :=
  a.stable.fixed.length

/-- An address stays valid in a longer program. -/
theorem Under.term (a : Under g h) {t : graph.Term} (ok : TermAddress g g.bodies.val.length t) :
    TermAddress h h.bodies.val.length t := by
  have nodes := a.nodes.length_le
  have rows := a.rows.length_le
  have links := a.links.length_le
  have names : h.names.words.val.length = g.names.words.val.length := by rw [a.stable.names]
  have bodies := a.count
  cases ok with
  | hole => exact .hole
  | grace ok => exact .grace (ok.trans_le nodes)
  | ordinary ok =>
    apply TermAddress.ordinary
    cases t <;> simp only [Host.Bounds.Term] at ok ⊢ <;>
      first
      | omega
      | exact ⟨by omega,by omega,by omega,fun r hit => (ok.2.2.2 r hit).trans_le rows⟩

theorem Under.body (a : Under g h) {x : graph.Algorithm}
    (ok : Host.Bounds.Body g g.bodies.val.length x) : Host.Bounds.Body h h.bodies.val.length x := by
  have nodes := a.nodes.length_le
  have rows := a.rows.length_le
  have patterns := a.patterns.length_le
  have bodies := a.count
  have levels : h.levels.val.length = g.levels.val.length := by rw [a.stable.levels]
  obtain ⟨one,two,three,four,five,six⟩ := ok
  refine ⟨by omega,by omega,by omega,fun p hit => (four p hit).trans_le levels.ge,?_,fun q hit => ?_⟩
  · cases kind : x.kind <;> rw [kind] at five <;> first | trivial | exact five.trans_le nodes
  · have := six q hit
    omega

/-- What the map keeps for the first `n` expressions. `Q` judges the origin of
a place by its position. -/
structure Placed (Q : Nat → overlay.Origin → Prop) (members n : Nat) (m : overlay.Map) : Prop where
  length : m.places.val.length = n
  origins : ∀ (i : Nat) p, m.places.val[i]? = some p → Q i p.origin
  targets : ∀ p ∈ m.places.val, p.detected.val < n ∧ p.rewritten.val < n
  routes : ∀ p ∈ m.places.val, ∀ q, p.route = .Declared q → q.val < members

/-- Old places keep their origin and their detected form. -/
def Holds (m u : overlay.Map) : Prop := ∀ (i : Nat) x, m.places.val[i]? = some x →
  ∃ y : overlay.Place, u.places.val[i]? = some y ∧ y.origin = x.origin ∧ y.detected = x.detected

theorem Holds.refl (m : overlay.Map) : Holds m m := fun _ x read => ⟨x,read,rfl,rfl⟩

theorem Holds.trans (one : Holds m u) (two : Holds u v) : Holds m v := by
  intro i x read
  obtain ⟨y,at_,a,b⟩ := one i x read
  obtain ⟨z,at',c,d⟩ := two i y at_
  exact ⟨z,at',c.trans a,d.trans b⟩

/-- At most `i` more expressions, `r` more rows and `c` more chains are added.
There are `x` expressions and `y` rows at the end, and no row is longer than `y`. -/
structure Left (x y : Nat) (g : graph.Graph) (i r c : Nat) : Prop where
  nodes : g.nodes.val.length + i ≤ x
  rows : g.rows.val.length + r ≤ y
  links : g.links.val.length + c ≤ Usize.max
  small : x ≤ Usize.max ∧ y ≤ Usize.max
  wide : ∀ v ∈ g.rows.val, v.val.length + r ≤ y

/-- One state of a pass that started from the program `b`. -/
structure State (Q : Nat → overlay.Origin → Prop) (b : graph.Graph) (x y : Nat) (m : overlay.Map)
    (g : graph.Graph) (i r c : Nat) : Prop where
  under : Under b g
  inside : Inside g
  placed : Placed Q b.members.val.length g.nodes.val.length m
  left : Left x y g i r c
  /-- The receiver of a new dot is older than the dot. -/
  sinks : ∀ (j : Nat) e, b.nodes.val.length ≤ j → g.nodes.val[j]? = some e →
    ∀ q l o k, e.term = .Dot q l o none k → q.val < j

theorem State.weaken (h : State Q b x y m g i r c) {i' r' c'} (one : i' ≤ i) (two : r' ≤ r)
    (three : c' ≤ c) : State Q b x y m g i' r' c' := by
  obtain ⟨a,d,e,⟨p,q,s,t,w⟩,k⟩ := h
  exact ⟨a,d,e,⟨by omega,by omega,by omega,t,fun v hit => by have := w v hit; omega⟩,k⟩

/-- How one step of a pass changes its state. -/
structure Moves (m : overlay.Map) (g : graph.Graph) (u : overlay.Map) (h : graph.Graph) : Prop where
  under : Under g h
  patterns : h.patterns = g.patterns
  bodies : h.bodies = g.bodies
  named : u.named = m.named
  holds : Holds m u

theorem Moves.refl (m : overlay.Map) (g : graph.Graph) : Moves m g m g :=
  ⟨.refl g,rfl,rfl,rfl,.refl m⟩

theorem Moves.trans (one : Moves m g u h) (two : Moves u h v k) : Moves m g v k :=
  ⟨one.under.trans two.under,two.patterns.trans one.patterns,two.bodies.trans one.bodies,
    two.named.trans one.named,one.holds.trans two.holds⟩

theorem Moves.low (move : Moves m g u h) {n : graph.Node} (low : n.val < g.nodes.val.length) :
    n.val < h.nodes.val.length := low.trans_le move.under.nodes.length_le

theorem at_runs' (low : n.val < m.places.val.length) :
    ∃ p, m.places.val[n.val]? = some p ∧ overlay.Map.at m n = .ok p := by
  refine ⟨_,List.getElem?_eq_getElem low,?_⟩
  unfold overlay.Map.at
  simp only [fetch,deref_val,List.getElem?_eq_getElem low,bind_ok]

theorem expr_known (low : n.val < g.nodes.val.length) :
    ∃ e, g.nodes.val[n.val]? = some e ∧ graph.Graph.expr g n = .ok e :=
  ⟨_,List.getElem?_eq_getElem low,(Admit.expr_iff ..).mpr (List.getElem?_eq_getElem low)⟩

theorem State.output (h : State Q b x y m g i r c) (low : n.val < g.nodes.val.length) :
    overlay.Map.output m n ⦃ o => o.val < g.nodes.val.length ⦄ := by
  obtain ⟨p,read,run⟩ := at_runs' (h.placed.length ▸ low)
  unfold overlay.Map.output
  rw [run,bind_ok]
  exact returns rfl (h.placed.targets p (List.mem_of_getElem? read)).2

/-- One appended expression and its place. -/
theorem State.push (h : State Q b x y m g (i+1) r c) {e : graph.Expression}
    {ns : alloc.vec.Vec graph.Expression} {ps : alloc.vec.Vec overlay.Place} {p : overlay.Place}
    (nodes : ns.val = g.nodes.val ++ [e]) (places : ps.val = m.places.val ++ [p])
    (term : TermAddress g g.bodies.val.length e.term) (origin : Q g.nodes.val.length p.origin)
    (one : p.detected.val < ns.val.length ∧ p.rewritten.val < ns.val.length)
    (route : ∀ q, p.route = .Declared q → q.val < b.members.val.length) :
    State Q b x y {m with places := ps} {g with nodes := ns} i r c ∧
      Moves m g {m with places := ps} {g with nodes := ns} := by
  have under : Under g {g with nodes := ns} :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,⟨[e],nodes.symm⟩,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩
  have size : ns.val.length = g.nodes.val.length + 1 := by simp [nodes]
  obtain ⟨a,d,z,⟨p1,p2,p3,p4,p5⟩,k⟩ := h
  refine ⟨⟨a.trans under,⟨fun q hit => under.body (d.bodies q hit),?_,fun q hit j here => ?_,
    fun q hit j here => ?_,d.chains⟩,⟨?_,?_,?_,?_⟩,⟨?_,p2,p3,p4,p5⟩,?_⟩,under,rfl,rfl,rfl,?_⟩
  · intro q hit
    change q ∈ ns.val at hit
    rw [nodes,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact under.term (d.terms q hit)
    · exact under.term term
  · have := d.rows q hit j here
    change _ < ns.val.length
    omega
  · have := d.operands q hit j here
    change _ < ns.val.length
    omega
  · change ps.val.length = ns.val.length
    rw [places,size,List.length_append,z.length,List.length_singleton]
  · intro j q read
    change ps.val[j]? = some q at read
    rw [places,List.getElem?_append] at read
    split at read
    · exact z.origins j q read
    · rename_i high
      have at_ := List.getElem?_eq_some_iff.mp read
      obtain ⟨lt,eq⟩ := at_
      simp only [List.length_singleton] at lt
      have : j = m.places.val.length := by omega
      subst this
      simp only [Nat.sub_self,List.getElem_cons_zero] at eq
      rw [← eq,z.length]
      exact origin
  · intro q hit
    change q ∈ ps.val at hit
    change q.detected.val < ns.val.length ∧ q.rewritten.val < ns.val.length
    rw [places,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · have := z.targets q hit
      omega
    · exact one
  · intro q hit
    change q ∈ ps.val at hit
    rw [places,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact z.routes q hit
    · exact route
  · change ns.val.length + i ≤ x
    omega
  · intro j w old read q l o t dot
    change ns.val[j]? = some w at read
    rw [nodes,List.getElem?_append] at read
    split at read
    · exact k j w old read q l o t dot
    · obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp read
      simp only [List.length_singleton] at lt
      have : j = g.nodes.val.length := by omega
      subst this
      simp only [Nat.sub_self,List.getElem_cons_zero] at eq
      rw [eq,dot] at term
      cases term with
      | ordinary ok => exact ok.1
  · intro j q read
    refine ⟨q,?_,rfl,rfl⟩
    change ps.val[j]? = some q
    rw [places,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read

/-- One changed place. The origin and the detected form can stay. -/
theorem Placed.set {members : Nat} (z : Placed Q members j m) {ps : alloc.vec.Vec overlay.Place}
    {p : overlay.Place} (places : ps.val = m.places.val.set n.val p)
    (origin : ∀ q, m.places.val[n.val]? = some q → Q n.val q.origin → Q n.val p.origin)
    (one : p.detected.val < j ∧ p.rewritten.val < j)
    (route : ∀ q, p.route = .Declared q → q.val < members) :
    Placed Q members j {m with places := ps} := by
  refine ⟨?_,?_,?_,?_⟩
  · change ps.val.length = j
    rw [places,List.length_set,z.length]
  · intro i q read
    change ps.val[i]? = some q at read
    rw [places,List.getElem?_set] at read
    split at read
    · next same =>
      split at read
      · next low =>
        cases read
        subst same
        have old := List.getElem?_eq_getElem low
        exact origin _ old (z.origins _ _ old)
      · cases read
    · exact z.origins i q read
  · intro q hit
    change q ∈ ps.val at hit
    rw [places] at hit
    rcases List.mem_or_eq_of_mem_set hit with hit | rfl
    · exact z.targets q hit
    · exact one
  · intro q hit
    change q ∈ ps.val at hit
    rw [places] at hit
    rcases List.mem_or_eq_of_mem_set hit with hit | rfl
    · exact z.routes q hit
    · exact route

theorem place_edit (m : overlay.Map) (n : graph.Node) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice overlay.Place) m.places.slice n =
      .ok (m.places.val[n.val]?,m.places.slice.set_opt n) := RustM3.update _ _

theorem Holds.set {ps : alloc.vec.Vec overlay.Place} {p q : overlay.Place}
    (places : ps.val = m.places.val.set n.val p) (read : m.places.val[n.val]? = some q)
    (origin : p.origin = q.origin) (detected : p.detected = q.detected) :
    Holds m {m with places := ps} := by
  intro i z at_
  change ∃ y, ps.val[i]? = some y ∧ _
  rw [places,List.getElem?_set]
  split
  · next same =>
    subst same
    cases Option.some.inj (read.symm.trans at_)
    rw [ite_eq_left (List.getElem?_eq_some_iff.mp read).choose]
    exact ⟨p,rfl,origin,detected⟩
  · exact ⟨z,at_,rfl,rfl⟩

/-- A stamp changes the route and the fallback of one place. -/
theorem State.stamp (h : State Q b x y m g i r c) {route : «structure».Route} {o : Option graph.Site}
    (ok : ∀ q, route = .Declared q → q.val < b.members.val.length) :
    overlay.Map.stamp m n route o ⦃ u => State Q b x y u g i r c ∧ Moves m g u g ⦄ := by
  unfold overlay.Map.stamp
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit]
  cases read : m.places.val[n.val]? with
  | none =>
    dsimp only
    refine returns rfl ?_
    simp only [RustM3.Slots.untouched]
    exact ⟨h,.refl m g⟩
  | some p =>
    let q : overlay.Place := {p with route := route, fallback := o}
    have write := RustM3.write_val m.places n q
    refine returns (x := {m with places := RustM3.write m.places n q})
      rfl ⟨⟨h.under,h.inside,h.placed.set write ?_ ?_ ok,h.left,h.sinks⟩,.refl g,rfl,rfl,rfl,
        Holds.set (p := q) (q := p) write read rfl rfl⟩
    · intro q same old
      cases Option.some.inj (read.symm.trans same)
      exact old
    · exact h.placed.targets p (List.mem_of_getElem? read)

/-- The place of an expression points to its new form. -/
theorem State.replace (h : State Q b x y m g i r c) (low : n.val < g.nodes.val.length)
    {z : graph.Node} (inside : z.val < g.nodes.val.length) :
    overlay.Map.replace m n z ⦃ u => State Q b x y u g i r c ∧ Moves m g u g ⦄ := by
  unfold overlay.Map.replace
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit]
  obtain ⟨p,read,_⟩ := at_runs' (h.placed.length ▸ low : n.val < m.places.val.length)
  rw [read]
  let q : overlay.Place := {p with rewritten := z}
  have write := RustM3.write_val m.places n q
  refine returns (x := {m with places := RustM3.write m.places n q})
    rfl ⟨⟨h.under,h.inside,h.placed.set write ?_ ?_ ?_,h.left,h.sinks⟩,.refl g,rfl,rfl,rfl,
      Holds.set (p := q) (q := p) write read rfl rfl⟩
  · intro q same old
    cases Option.some.inj (read.symm.trans same)
    exact old
  · exact ⟨(h.placed.targets p (List.mem_of_getElem? read)).1,inside⟩
  · exact h.placed.routes p (List.mem_of_getElem? read)

/-- A copy of an expression gets a new term and the origin of the original. -/
theorem State.from (h : State Q b x y m g (i+1) r c) (low : n.val < g.nodes.val.length)
    (origin : ∀ p, m.places.val[n.val]? = some p → Q g.nodes.val.length p.origin)
    {t : graph.Term} (ok : TermAddress g g.bodies.val.length t) :
    overlay.Map.from m g n t ⦃ o u z => o.val < z.nodes.val.length ∧ State Q b x y u z i r c ∧
      Moves m g u z ⦄ := by
  obtain ⟨e,read,run⟩ := expr_known low
  obtain ⟨p,place,at_⟩ := at_runs' (h.placed.length ▸ low)
  have room := h.left.nodes
  have small := h.left.small.1
  obtain ⟨ns,push,nodes⟩ := RustM2.push g.nodes {e with term := t} (by omega)
  have size := h.placed.length
  obtain ⟨ps,put,places⟩ := RustM2.push m.places (⟨p.origin,alloc.vec.Vec.len g.nodes,
    alloc.vec.Vec.len g.nodes,.Pending,false,none⟩ : overlay.Place) (by omega)
  have count : ns.val.length = g.nodes.val.length + 1 := by simp [nodes]
  have last : (alloc.vec.Vec.len g.nodes).val < ns.val.length := by
    rw [count]
    simp
  obtain ⟨next,move⟩ := h.push nodes places ok (origin p place) ⟨last,last⟩ nofun
  have named : overlay.Map.associate m (alloc.vec.Vec.len g.nodes) p.origin =
      .ok {m with places := ps} := by
    unfold overlay.Map.associate
    have same : alloc.vec.Vec.len g.nodes = alloc.vec.Vec.len m.places := by
      apply UScalar.eq_of_val_eq
      simp [size]
    simp only [same,bne_self_eq_false,Bool.false_eq_true,not_false_eq_true,massert_True,bind_ok]
    rw [← same,put,bind_ok]
  unfold overlay.Map.from
  rw [run,bind_ok]
  dsimp only
  rw [push,bind_ok,at_,bind_ok,named,bind_ok]
  refine via _ (next.stamp (n := alloc.vec.Vec.len g.nodes) (o := p.fallback)
    (h.placed.routes p (List.mem_of_getElem? place))) (fun u ok => ?_)
  exact returns rfl ⟨last,ok.1,move.trans ok.2⟩

/-- One appended row. -/
theorem State.row (h : State Q b x y m g i (r+1) c) {v : alloc.vec.Vec graph.Node}
    (inside : ∀ j ∈ v.val, j.val < g.nodes.val.length) (short : v.val.length + r ≤ y) :
    graph.Graph.bundle g v ⦃ o z => o.val < z.rows.val.length ∧ State Q b x y m z i r c ∧
      Moves m g m z ∧ z.nodes = g.nodes ∧ z.rows.val[o.val]? = some v ∧
      o.val = g.rows.val.length ⦄ := by
  have room := h.left.rows
  have small := h.left.small.2
  obtain ⟨rs,push,rows⟩ := RustM2.push g.rows v (by omega)
  have under : Under g {g with rows := rs} :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_refl _,⟨[v],rows.symm⟩,List.prefix_refl _,List.prefix_refl _⟩
  have size : rs.val.length = g.rows.val.length + 1 := by simp [rows]
  unfold graph.Graph.bundle
  rw [push,bind_ok]
  obtain ⟨a,d,z,⟨p1,p2,p3,p4,p5⟩,k⟩ := h
  refine returns rfl ⟨?_,⟨a.trans under,⟨fun q hit => under.body (d.bodies q hit),
    fun q hit => under.term (d.terms q hit),?_,d.operands,d.chains⟩,z,⟨p1,?_,p3,p4,?_⟩,k⟩,
    ⟨under,rfl,rfl,rfl,.refl m⟩,rfl,?_,by simp⟩
  · change _ < rs.val.length
    rw [size]
    simp
  · intro q hit
    change q ∈ rs.val at hit
    rw [rows,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact d.rows q hit
    · exact inside
  · change rs.val.length + r ≤ y
    omega
  · intro q hit
    change q ∈ rs.val at hit
    rw [rows,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · have := p5 q hit
      omega
    · exact short
  · change rs.val[_]? = _
    rw [rows]
    simp

/-- One appended chain. -/
theorem State.chain (h : State Q b x y m g i r (c+1)) {v : alloc.vec.Vec graph.Link}
    (inside : ∀ j ∈ v.val, j.operand.val < g.nodes.val.length)
    (short : 2 + 2 * v.val.length ≤ Usize.max) :
    ∃ ls, alloc.vec.Vec.push g.links v = .ok ls ∧ ls.val = g.links.val ++ [v] ∧
      State Q b x y m {g with links := ls} i r c ∧ Moves m g m {g with links := ls} := by
  have room := h.left.links
  have small := h.left.small.2
  obtain ⟨ls,push,links⟩ := RustM2.push g.links v (by omega)
  have under : Under g {g with links := ls} :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_refl _,List.prefix_refl _,⟨[v],links.symm⟩,List.prefix_refl _⟩
  have size : ls.val.length = g.links.val.length + 1 := by simp [links]
  obtain ⟨a,d,z,⟨p1,p2,p3,p4,p5⟩,k⟩ := h
  refine ⟨ls,push,links,⟨a.trans under,⟨fun q hit => under.body (d.bodies q hit),
    fun q hit => under.term (d.terms q hit),d.rows,?_,?_⟩,z,⟨p1,p2,?_,p4,p5⟩,k⟩,
    ⟨under,rfl,rfl,rfl,.refl m⟩⟩
  · intro q hit
    change q ∈ ls.val at hit
    rw [links,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact d.operands q hit
    · exact inside
  · intro q hit
    change q ∈ ls.val at hit
    rw [links,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact d.chains q hit
    · exact short
  · change ls.val.length + c ≤ Usize.max
    omega

end RustM4.Configured.SourceScheduledRewriting

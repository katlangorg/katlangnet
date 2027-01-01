import Proofs.M4.SourceRecordingBase

/-! The expressions that detection and rewriting make. A new expression is
never a block. Its parts are older expressions of the same body or other new
expressions, and nobody fills its row lists after it was made. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2

variable {S : graph.Node → Prop} {N : Nat} {O O' : Nat → Prop} {g h k : graph.Graph}
  {m u v : overlay.Map} {n z : graph.Node} {r : graph.Rows} {t : graph.Term}

/-- The row list that belongs to an expression. -/
def lent : graph.Term → Option graph.Rows
  | .Capture r | .List r | .Call _ r | .Select _ r => some r
  | .Dot _ _ _ r _ => r
  | _ => none

/-- The tables after a step. The row lists in `O` are still open. -/
structure Widened (O : Nat → Prop) (g h : graph.Graph) : Prop where
  nodes : g.nodes.val <+: h.nodes.val
  links : g.links.val <+: h.links.val
  rows : ∀ (r : Nat) v, ¬O r → g.rows.val[r]? = some v → h.rows.val[r]? = some v
  many : g.rows.val.length ≤ h.rows.val.length

theorem Widened.refl (g : graph.Graph) : Widened O g g :=
  ⟨List.prefix_rfl,List.prefix_rfl,fun _ _ _ read => read,le_rfl⟩

theorem Widened.trans (one : Widened O g h) (two : Widened O h k) : Widened O g k :=
  ⟨one.nodes.trans two.nodes,one.links.trans two.links,
    fun r v shut read => two.rows r v shut (one.rows r v shut read),one.many.trans two.many⟩

private theorem Widened.weaken (G : Widened O g h) (more : ∀ r, O r → O' r) : Widened O' g h :=
  ⟨G.nodes,G.links,fun r v shut => G.rows r v fun o => shut (more r o),G.many⟩

/-- The tables after a step that only appends. -/
abbrev Longer (g h : graph.Graph) : Prop := Widened (fun _ => False) g h

theorem Widened.any (G : Longer g h) : Widened O g h := G.weaken nofun

theorem prefix_read {α : Type} {xs ys : List α} (h : xs <+: ys) {i : Nat} {e : α}
    (read : xs[i]? = some e) : ys[i]? = some e := by
  obtain ⟨zs,rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

/-- An expression that a pass can put into a body: an old one from `S`, or a
new one that leads to such expressions only. -/
inductive Good (S : graph.Node → Prop) (N : Nat) (O : Nat → Prop) (g : graph.Graph) :
    graph.Node → Prop
  | old {n : graph.Node} (mem : S n) : Good S N O g n
  | new {n : graph.Node} {e : graph.Expression} {es : List Ownership.Address} (late : N ≤ n.val)
      (read : g.nodes.val[n.val]? = some e) (plain : ∀ i, e.term ≠ .Block i)
      (shut : ∀ r, lent e.term = some r → ¬O r.val) (parts : Ownership.children g e.term = some es)
      (below : ∀ x ∈ es, Good S N O g x.1) : Good S N O g n

/-- The parts of a term are good and its row list is closed. -/
def Fine (S : graph.Node → Prop) (N : Nat) (O : Nat → Prop) (g : graph.Graph) (t : graph.Term) :
    Prop :=
  (∀ r, lent t = some r → ¬O r.val) ∧
    ∃ es, Ownership.children g t = some es ∧ ∀ x ∈ es, Good S N O g x.1

/-- A closed row list of good expressions. -/
def Row (S : graph.Node → Prop) (N : Nat) (O : Nat → Prop) (g : graph.Graph) (r : graph.Rows) :
    Prop :=
  ¬O r.val ∧ ∃ v, g.rows.val[r.val]? = some v ∧ ∀ x ∈ v.val, Good S N O g x

/-- The places of a pass. An old expression got a good one in its place. A new
one keeps its own place. -/
structure Sited (S : graph.Node → Prop) (N : Nat) (O : Nat → Prop) (g : graph.Graph)
    (m : overlay.Map) : Prop where
  size : N ≤ g.nodes.val.length
  opened : ∀ r, O r → r < g.rows.val.length
  shut : ∀ n, S n → n.val < N ∧ ∃ e, g.nodes.val[n.val]? = some e ∧ Fine S N O g e.term
  outs : ∀ (n : graph.Node) p, m.places.val[n.val]? = some p →
    (S n → Good S N O g p.rewritten) ∧ (N ≤ n.val → p.rewritten = n)

private theorem children_row {es} (parts : Ownership.children g t = some es) (own : lent t = some r) :
    r.val < g.rows.val.length := by
  cases t <;> simp only [lent] at own <;> cases own
  all_goals
    simp only [Ownership.children,Option.map_eq_some_iff] at parts
    obtain ⟨v,read,_⟩ := parts
    exact (List.getElem?_eq_some_iff.mp read).choose

theorem children_grow (G : Widened O g h) (shut : ∀ r, lent t = some r → ¬O r.val) {es}
    (parts : Ownership.children g t = some es) : Ownership.children h t = some es := by
  cases t
  case Dot a b c o d =>
    cases o with
    | none => exact parts
    | some r =>
      simp only [Ownership.children,Option.map_eq_some_iff] at parts ⊢
      obtain ⟨v,read,eq⟩ := parts
      exact ⟨v,G.rows _ v (shut r rfl) read,eq⟩
  case Comparison a k =>
    simp only [Ownership.children,Option.map_eq_some_iff] at parts ⊢
    obtain ⟨v,read,eq⟩ := parts
    exact ⟨v,prefix_read G.links read,eq⟩
  all_goals first
    | exact parts
    | simp only [Ownership.children,Option.map_eq_some_iff] at parts ⊢
      obtain ⟨v,read,eq⟩ := parts
      exact ⟨v,G.rows _ v (shut _ rfl) read,eq⟩

/-- A good expression stays good while the tables grow. Only new row lists
are opened meanwhile. -/
theorem Good.move (G : Widened O g h) (more : ∀ r, O' r → O r ∨ g.rows.val.length ≤ r)
    (good : Good S N O g n) : Good S N O' h n := by
  induction good with
  | old mem => exact .old mem
  | new late read plain shut parts _ ih =>
    exact .new late (prefix_read G.nodes read) plain
      (fun r own bad => (more r.val bad).elim (shut r own)
        fun high => absurd (children_row parts own) (by omega))
      (children_grow G shut parts) ih

theorem Good.grow (G : Widened O g h) (good : Good S N O g n) : Good S N O h n :=
  good.move G fun _ o => .inl o

theorem Fine.move (G : Widened O g h) (more : ∀ r, O' r → O r ∨ g.rows.val.length ≤ r)
    (fine : Fine S N O g t) : Fine S N O' h t := by
  obtain ⟨shut,es,parts,below⟩ := fine
  exact ⟨fun r own bad => (more r.val bad).elim (shut r own)
    fun high => absurd (children_row parts own) (by omega),es,children_grow G shut parts,
    fun x hit => (below x hit).move G more⟩

theorem Fine.grow (G : Widened O g h) (fine : Fine S N O g t) : Fine S N O h t :=
  fine.move G fun _ o => .inl o

theorem Row.move (G : Widened O g h) (more : ∀ r, O' r → O r ∨ g.rows.val.length ≤ r)
    (row : Row S N O g r) : Row S N O' h r := by
  obtain ⟨shut,v,read,good⟩ := row
  exact ⟨fun bad => (more r.val bad).elim shut fun high =>
    absurd (List.getElem?_eq_some_iff.mp read).choose (by omega),v,G.rows _ v shut read,
    fun x hit => (good x hit).move G more⟩

theorem Row.grow (G : Widened O g h) (row : Row S N O g r) : Row S N O h r :=
  row.move G fun _ o => .inl o

theorem Sited.move (P : Sited S N O g m) (G : Widened O g h)
    (more : ∀ r, O' r → O r ∨ g.rows.val.length ≤ r) (opened : ∀ r, O' r → r < h.rows.val.length) :
    Sited S N O' h m :=
  ⟨P.size.trans G.nodes.length_le,opened,fun n mem => by
    obtain ⟨low,e,read,fine⟩ := P.shut n mem
    exact ⟨low,e,prefix_read G.nodes read,fine.move G more⟩,
    fun n p read => ⟨fun mem => ((P.outs n p read).1 mem).move G more,(P.outs n p read).2⟩⟩

theorem Sited.grow (P : Sited S N O g m) (G : Widened O g h) : Sited S N O h m :=
  P.move G (fun _ o => .inl o) fun r o => (P.opened r o).trans_le G.many

/-- Fewer open row lists. -/
theorem Sited.close (P : Sited S N O g m) (less : ∀ r, O' r → O r) : Sited S N O' g m :=
  P.move (.refl g) (fun r o => .inl (less r o)) fun r o => P.opened r (less r o)

theorem Good.close (good : Good S N O g n) (less : ∀ r, O' r → O r) : Good S N O' g n :=
  good.move (.refl g) fun r o => .inl (less r o)

/-- The parts of a good expression are good. -/
theorem Sited.parts (P : Sited S N O g m) (good : Good S N O g n) :
    ∃ e, g.nodes.val[n.val]? = some e ∧ Fine S N O g e.term := by
  cases good with
  | old mem => exact (P.shut n mem).2
  | new late read plain shut parts below => exact ⟨_,read,shut,_,parts,below⟩

private theorem at_read {p : overlay.Place} (call : overlay.Map.at m n = .ok p) :
    m.places.val[n.val]? = some p := by
  unfold overlay.Map.at at call
  simp only [fetch,deref_val,bind_ok] at call
  split at call
  · simp at call
  · rename_i eq
    cases Result.ok_injective call
    exact eq

/-- The new form of a good expression is good. -/
theorem Sited.output (P : Sited S N O g m) (call : overlay.Map.output m n = .ok z)
    (good : Good S N O g n) : Good S N O g z := by
  unfold overlay.Map.output at call
  obtain ⟨p,read,call⟩ := returned call
  cases Result.ok_injective call
  have read := at_read read
  cases good with
  | old mem => exact (P.outs n p read).1 mem
  | new late at_ plain shut parts below =>
    rw [(P.outs n p read).2 late]
    exact .new late at_ plain shut parts below

/-- Changes of a place other than its new form do not matter. -/
theorem Sited.same (P : Sited S N O g m) (old : ∀ (i : Nat) p, u.places.val[i]? = some p →
    ∃ q, m.places.val[i]? = some q ∧ q.rewritten = p.rewritten) : Sited S N O g u :=
  ⟨P.size,P.opened,P.shut,fun n p read => by
    obtain ⟨q,at_,eq⟩ := old n.val p read
    exact eq ▸ P.outs n q at_⟩

/-- One step of a pass that changes no body. -/
structure Step (S : graph.Node → Prop) (N : Nat) (O : Nat → Prop) (g h : graph.Graph)
    (u : overlay.Map) : Prop where
  longer : Longer g h
  bodies : h.bodies = g.bodies
  placed : Sited S N O h u

theorem Step.grows (T : Step S N O g h u) : Widened O g h := T.longer.any

theorem Step.refl (P : Sited S N O g m) : Step S N O g g m := ⟨.refl g,rfl,P⟩

theorem Step.trans (one : Step S N O g h u) (two : Step S N O h k v) : Step S N O g k v :=
  ⟨one.longer.trans two.longer,two.bodies.trans one.bodies,two.placed⟩

/-- A step that makes one expression with the term `t`. -/
structure Made (S : graph.Node → Prop) (N : Nat) (O : Nat → Prop) (g : graph.Graph)
    (t : graph.Term) (n : graph.Node) (h : graph.Graph) (u : overlay.Map) : Prop
    extends Step S N O g h u where
  rows : h.rows = g.rows
  good : (∀ i, t ≠ .Block i) → Fine S N O g t → Good S N O h n

/-- One more expression. -/
private theorem made_node (P : Sited S N O g m) {ns : alloc.vec.Vec graph.Expression}
    {e : graph.Expression} (nodes : ns.val = g.nodes.val ++ [e]) :
    Longer g {g with nodes := ns} ∧ ((∀ i, e.term ≠ .Block i) → Fine S N O g e.term →
      Good S N O {g with nodes := ns} (alloc.vec.Vec.len g.nodes)) := by
  have G : Longer g {g with nodes := ns} :=
    ⟨⟨[e],nodes.symm⟩,List.prefix_rfl,fun _ _ _ read => read,le_rfl⟩
  refine ⟨G,fun plain fine => ?_⟩
  obtain ⟨shut,es,parts,below⟩ := fine.grow G.any
  refine .new (e := e) ?_ ?_ plain shut parts below
  · simpa using P.size
  · change ns.val[_]? = _
    rw [nodes]
    simp

/-- The place of a new expression. -/
theorem Sited.associate {o : overlay.Origin} (P : Sited S N O g m)
    (call : overlay.Map.associate m n o = .ok u) : Sited S N O g u := by
  unfold overlay.Map.associate at call
  obtain ⟨_,same,call⟩ := returned call
  obtain ⟨ps,push,call⟩ := returned call
  cases Result.ok_injective call
  have places := Host.pushedAny push
  have eq : n = alloc.vec.Vec.len m.places := by
    by_contra ne
    simp [massert,ne] at same
  refine ⟨P.size,P.opened,P.shut,fun i p read => ?_⟩
  change ps.val[i.val]? = some p at read
  rw [places,List.getElem?_append] at read
  split at read
  · exact P.outs i p read
  · rename_i high
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp read
    simp only [List.length_singleton] at lt
    have here : i = n := by
      rw [eq]
      apply UScalar.eq_of_val_eq
      simp
      omega
    have : p.rewritten = n := by
      rw [← at_]
      simp
    rw [this,here]
    exact ⟨.old,fun _ => rfl⟩

theorem Sited.stamp {a : «structure».Route} {o : Option graph.Site} (P : Sited S N O g m)
    (call : overlay.Map.stamp m n a o = .ok u) : Sited S N O g u := by
  unfold overlay.Map.stamp at call
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,
    SourceScheduledRewriting.place_edit] at call
  cases read : m.places.val[n.val]? with
  | none =>
    simp only [read] at call
    cases Result.ok_injective call
    simp only [RustM3.Slots.untouched]
    exact P
  | some p =>
    simp only [read] at call
    cases Result.ok_injective call
    refine P.same fun i q at_ => ?_
    change (RustM3.write m.places n _).val[i]? = some q at at_
    rw [RustM3.write_val,List.getElem?_set] at at_
    split at at_
    · next same =>
      subst same
      split at at_
      · cases at_
        exact ⟨p,read,rfl⟩
      · cases at_
    · exact ⟨q,at_,rfl⟩

theorem Sited.confirm (P : Sited S N O g m) (call : overlay.Map.confirm m n = .ok u) :
    Sited S N O g u := by
  unfold overlay.Map.confirm at call
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,
    SourceScheduledRewriting.place_edit] at call
  cases read : m.places.val[n.val]? with
  | none =>
    simp only [read] at call
    cases Result.ok_injective call
    simp only [RustM3.Slots.untouched]
    exact P
  | some p =>
    simp only [read] at call
    cases Result.ok_injective call
    refine P.same fun i q at_ => ?_
    change (RustM3.write m.places n _).val[i]? = some q at at_
    rw [RustM3.write_val,List.getElem?_set] at at_
    split at at_
    · next same =>
      subst same
      split at at_
      · cases at_
        exact ⟨p,read,rfl⟩
      · cases at_
    · exact ⟨q,at_,rfl⟩

/-- An old expression gets a new form. -/
theorem Sited.replace (P : Sited S N O g m) (low : n.val < N)
    (good : Good S N O g n → Good S N O g z) (call : overlay.Map.replace m n z = .ok u) :
    Sited S N O g u := by
  unfold overlay.Map.replace at call
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,
    SourceScheduledRewriting.place_edit] at call
  cases read : m.places.val[n.val]? with
  | none => simp [read] at call
  | some p =>
    simp only [read] at call
    cases Result.ok_injective call
    refine ⟨P.size,P.opened,P.shut,fun i q at_ => ?_⟩
    change (RustM3.write m.places n _).val[i.val]? = some q at at_
    rw [RustM3.write_val,List.getElem?_set] at at_
    split at at_
    · next same =>
      have same : n = i := UScalar.eq_of_val_eq same
      subst same
      split at at_
      · cases at_
        exact ⟨fun mem => good (.old mem),fun high => absurd low (by omega)⟩
      · cases at_
    · exact P.outs i q at_

/-- One more expression with its place. -/
private theorem made_expression {s : Option graph.Site} {o : overlay.Origin} (P : Sited S N O g m)
    (call : graph.Graph.expression g t s = .ok (n,h)) (place : overlay.Map.associate m n o = .ok u) :
    Made S N O g t n h u := by
  unfold graph.Graph.expression at call
  obtain ⟨ns,push,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨G,good⟩ := made_node P (Host.pushedAny push)
  exact ⟨⟨G,rfl,(P.grow G.any).associate place⟩,rfl,good⟩

/-- A copy of an expression with another term. -/
theorem made_from (P : Sited S N O g m) (call : overlay.Map.from m g z t = .ok (n,u,h)) :
    Made S N O g t n h u := by
  unfold overlay.Map.from at call
  obtain ⟨e,_,call⟩ := returned call
  dsimp only at call
  obtain ⟨ns,push,call⟩ := returned call
  obtain ⟨p,_,call⟩ := returned call
  obtain ⟨m1,place,call⟩ := returned call
  obtain ⟨m2,stamp,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨G,good⟩ := made_node P (Host.pushedAny push)
  exact ⟨⟨G,rfl,((P.grow G.any).associate place).stamp stamp⟩,rfl,good⟩

theorem made_generated {o : overlay.Origin} (P : Sited S N O g m)
    (call : rewrite.generated g m t o = .ok (n,h,u)) : Made S N O g t n h u := by
  unfold rewrite.generated at call
  obtain ⟨⟨i,g1⟩,make,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨m1,place,call⟩ := returned call
  cases Result.ok_injective call
  exact made_expression P make place

theorem made_spread {marker : graph.Member} (P : Sited S N O g m)
    (call : overlay.Map.spread m g z marker = .ok (n,u,h)) :
    Made S N O g (.Spread z none) n h u := by
  unfold overlay.Map.spread at call
  obtain ⟨e,_,call⟩ := returned call
  obtain ⟨⟨i,g1⟩,make,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨m1,place,call⟩ := returned call
  cases Result.ok_injective call
  exact made_expression P make place

/-- One more row list. -/
theorem made_row {v : alloc.vec.Vec graph.Node} (P : Sited S N O g m)
    (call : graph.Graph.bundle g v = .ok (r,h)) :
    Step S N O g h m ∧ r.val = g.rows.val.length ∧ h.rows.val = g.rows.val ++ [v] ∧
      ((∀ x ∈ v.val, Good S N O g x) → Row S N O h r) := by
  unfold graph.Graph.bundle at call
  obtain ⟨rs,push,call⟩ := returned call
  cases Result.ok_injective call
  have rows := Host.pushedAny push
  have G : Longer g {g with rows := rs} := by
    refine ⟨List.prefix_rfl,List.prefix_rfl,fun r w _ read => ?_,?_⟩
    · exact prefix_read ⟨[v],rows.symm⟩ read
    · change _ ≤ rs.val.length
      simp [rows]
  refine ⟨⟨G,rfl,P.grow G.any⟩,by simp,rows,fun good => ⟨fun o => ?_,v,?_,fun x hit =>
    (good x hit).grow G.any⟩⟩
  · have := P.opened _ o
    simp at this
  · change rs.val[_]? = _
    rw [rows]
    simp

end RustM4.Configured.SourceRecording

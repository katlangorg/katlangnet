import Proofs.M4.SourceScheduledRewritingDetect
import Proofs.M4.Patterns

/-! Build the arguments of a generated call. The builder walks one finite
list of patterns. Each pattern costs at most two expressions and one entry of
a row, and a group costs one new row. The number of steps therefore bounds
everything that `part_runs` adds. This is the only place where a rewrite
creates more than a fixed number of expressions. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly)
open Host.Storage (TermAddress)
open Patterns (Expansion Contents child)

variable {b g h k g0 : graph.Graph} {m u v m0 : overlay.Map} {n : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j d : Nat}

/-- One generated expression with a chosen origin. -/
theorem State.generated (p : State Q b x y m g (i+1) r c) {t : graph.Term}
    (ok : TermAddress g g.bodies.val.length t) {o : overlay.Origin} (origin : Q g.nodes.val.length o) :
    rewrite.generated g m t o ⦃ n w u => n.val < w.nodes.val.length ∧ State Q b x y u w i r c ∧
      Moves m g u w ∧ w.rows = g.rows ⦄ := by
  have room := p.left.nodes
  have small := p.left.small.1
  have size := p.placed.length
  obtain ⟨ns,push,nodes⟩ := RustM2.push g.nodes ⟨t,none,none⟩ (by omega)
  obtain ⟨ps,put,places⟩ := RustM2.push m.places (⟨o,alloc.vec.Vec.len g.nodes,
    alloc.vec.Vec.len g.nodes,.Pending,false,none⟩ : overlay.Place) (by omega)
  have last : (alloc.vec.Vec.len g.nodes).val < ns.val.length := by simp [nodes]
  obtain ⟨next,move⟩ := p.push nodes places ok origin ⟨last,last⟩ nofun
  have same : alloc.vec.Vec.len g.nodes = alloc.vec.Vec.len m.places := by
    apply UScalar.eq_of_val_eq
    simp [size]
  unfold rewrite.generated graph.Graph.expression overlay.Map.associate
  simp only [push,bind_ok,uncurry_apply_pair]
  simp only [same,bne_self_eq_false,Bool.false_eq_true,not_false_eq_true,massert_True,bind_ok]
  rw [← same,put]
  simp only [bind_ok]
  exact returns (x := (_,{g with nodes := ns},{m with places := ps})) rfl ⟨last,next,move,rfl⟩

private theorem prefix_set {α} {xs ys : List α} (p : xs <+: ys) {q : Nat} (high : xs.length ≤ q)
    (a : α) : xs <+: ys.set q a := by
  obtain ⟨t,rfl⟩ := p
  rw [List.set_append_right _ _ high]
  exact List.prefix_append ..

/-- What one entry at the end of the row `q` leaves of the rows. -/
structure Longer (g z : graph.Graph) (q : graph.Rows) : Prop where
  nodes : z.nodes = g.nodes
  count : z.rows.val.length = g.rows.val.length
  other : ∀ (o : Nat) v, o ≠ q.val → g.rows.val[o]? = some v → z.rows.val[o]? = some v
  same : ∀ v, g.rows.val[q.val]? = some v →
    ∃ w : alloc.vec.Vec graph.Node, z.rows.val[q.val]? = some w ∧ w.val.length = v.val.length + 1

/-- A new row gets one more entry. -/
theorem State.put (p : State Q b x y m g i r c) (move : Moves m0 g0 m g) {q : graph.Rows}
    (new : g0.rows.val.length ≤ q.val) (base : b.rows.val.length ≤ q.val)
    (low : n.val < g.nodes.val.length)
    (short : ∀ v, g.rows.val[q.val]? = some v → v.val.length + 1 + r ≤ y) :
    rewrite.put g q n ⦃ z => State Q b x y m z i r c ∧ Moves m0 g0 m z ∧ Longer g z q ⦄ := by
  have small := p.left.small.2
  unfold rewrite.put
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec graph.Node)) g.rows.slice q =
      .ok (g.rows.val[q.val]?,g.rows.slice.set_opt q) := RustM3.update _ _
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit]
  cases read : g.rows.val[q.val]? with
  | none =>
    dsimp only
    refine returns rfl ?_
    simp only [RustM3.Slots.untouched]
    exact ⟨p,move,rfl,rfl,fun _ _ _ hit => hit,fun v hit => by rw [read] at hit; cases hit⟩
  | some v =>
    have few := short v read
    obtain ⟨w,push,eq⟩ := RustM2.push v n (by omega)
    dsimp only
    rw [push,bind_ok]
    have write := RustM3.write_val g.rows q w
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    have size : w.val.length = v.val.length + 1 := by simp [eq]
    have count : (RustM3.write g.rows q w).val.length = g.rows.val.length := by
      rw [write,List.length_set]
    obtain ⟨a,d,z,⟨p1,p2,p3,p4,p5⟩,k⟩ := p
    have grown : Under g {g with rows := g.rows} := .refl g
    have entry : ∀ e ∈ (RustM3.write g.rows q w).val, e ∈ g.rows.val ∨ e = w := by
      intro e hit
      rw [write] at hit
      exact List.mem_or_eq_of_mem_set hit
    have term : ∀ t, TermAddress g g.bodies.val.length t →
        TermAddress {g with rows := RustM3.write g.rows q w} g.bodies.val.length t := by
      intro t ok
      cases ok with
      | hole => exact .hole
      | grace ok => exact .grace ok
      | ordinary ok =>
        apply TermAddress.ordinary
        cases t <;> simp only [Host.Bounds.Term,count] at ok ⊢ <;> exact ok
    refine returns (x := {g with rows := RustM3.write g.rows q w}) rfl
      ⟨⟨⟨a.stable.trans ⟨rfl,rfl,rfl,rfl⟩,a.nodes,?_,a.links,a.patterns⟩,
        ⟨fun e hit => ?_,fun e hit => term _ (d.terms e hit),fun e hit t mem => ?_,d.operands,
          d.chains⟩,z,⟨p1,?_,p3,p4,?_⟩,k⟩,
        ⟨⟨move.under.stable.trans ⟨rfl,rfl,rfl,rfl⟩,move.under.nodes,?_,move.under.links,
          move.under.patterns⟩,move.patterns,move.bodies,move.named,move.holds⟩,rfl,count,?_,?_⟩
    · change _ <+: (RustM3.write g.rows q w).val
      rw [write]
      exact prefix_set a.rows base w
    · have ok := d.bodies e hit
      exact ⟨ok.1.trans_eq count.symm,ok.2.1.trans_eq count.symm,ok.2.2⟩
    · rcases entry e hit with old | rfl
      · exact d.rows e old t mem
      · rw [eq,List.mem_append,List.mem_singleton] at mem
        rcases mem with mem | rfl
        · exact d.rows v (List.mem_of_getElem? read) t mem
        · exact low
    · change (RustM3.write g.rows q w).val.length + r ≤ y
      omega
    · intro e hit
      rcases entry e hit with old | rfl
      · exact p5 e old
      · omega
    · change _ <+: (RustM3.write g.rows q w).val
      rw [write]
      exact prefix_set move.under.rows new w
    · intro o e apart hit
      change (RustM3.write g.rows q w).val[o]? = _
      rw [write,List.getElem?_set_ne (Ne.symm apart)]
      exact hit
    · intro e hit
      cases Option.some.inj (read.symm.trans hit)
      refine ⟨w,?_,size⟩
      change (RustM3.write g.rows q w).val[q.val]? = _
      rw [write,List.getElem?_set_self inside]

theorem graph_rows {v : alloc.vec.Vec graph.Node} {q : graph.Rows}
    (run : graph.Graph.bundle g v = .ok (q,h)) : h = {g with rows := h.rows} := by
  unfold graph.Graph.bundle at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

theorem generated_shape {t : graph.Term} {q : overlay.Origin}
    (run : rewrite.generated g m t q = .ok (n,h,u)) :
    h.patterns = g.patterns ∧ h.names = g.names := by
  unfold rewrite.generated graph.Graph.expression at run
  obtain ⟨⟨_,_⟩,first,run⟩ := returned run
  obtain ⟨_,_,first⟩ := returned first
  cases Result.ok_injective first
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

theorem put_shape {q : graph.Rows} (run : rewrite.put g q n = .ok h) :
    h.patterns = g.patterns ∧ h.names = g.names := by
  unfold rewrite.put at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  | some v =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩

theorem group_shape {q : graph.Rows} {l : Bool} (run : rewrite.group g m q l = .ok (n,h,u)) :
    h.patterns = g.patterns ∧ h.names = g.names := by
  unfold rewrite.group at run
  cases l
  · simp only [Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact generated_shape run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact generated_shape run
    | some a =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact generated_shape run
      · cases Result.ok_injective run
        exact ⟨rfl,rfl⟩
  · simp only [↓reduceIte] at run
    exact generated_shape run

/-! ## The walk of a list -/

/-- The open steps of a builder and what they may still cost. The lists come
from `g` and have at most `W` patterns each, nested ones included. New rows
start at `lo`, and there are `hi` rows. -/
inductive Tasks (g : graph.Graph) (ps : graph.Patterns) (W til lo hi : Nat) :
    List rewrite.Step → Nat → Prop
  | nil : Tasks g ps W til lo hi [] 0
  | item {q : graph.Patterns} {i : Usize} {o : graph.Rows} {v : alloc.vec.Vec graph.Pattern}
      {seen ts n} (read : g.patterns.val[q.val]? = some v)
      (expand : Expansion g ((if q = ps then v.val.take til else v.val).drop i.val) seen)
      (few : seen.length ≤ W) (new : lo ≤ o.val) (rest : Tasks g ps W til lo hi ts n) :
      Tasks g ps W til lo hi (.Item q i o :: ts) (2 * seen.length + n)
  | close {q o : graph.Rows} {l ts n} (new : lo ≤ o.val) (low : q.val < hi)
      (rest : Tasks g ps W til lo hi ts n) : Tasks g ps W til lo hi (.Close q o l :: ts) (1 + n)

theorem Tasks.more {ps W til lo hi hi' ts n} (t : Tasks g ps W til lo hi ts n) (le : hi ≤ hi') :
    Tasks g ps W til lo hi' ts n := by
  induction t with
  | nil => exact .nil
  | item read expand few new _ ih => exact .item read expand few new ih
  | close new low _ ih => exact .close new (by omega) ih

/-- Expansions see the lists only. -/
theorem expansion_same (same : h.patterns = g.patterns) {xs ys} (e : Expansion g xs ys) :
    Expansion h xs ys := by
  induction e with
  | empty => exact .empty
  | @node p ps children below rest kid _ _ one two =>
    refine .node (children := children) ?_ one two
    unfold Contents at kid ⊢
    cases o : child p with
    | none => rw [o] at kid; exact kid
    | some id => rw [o] at kid; rw [same]; exact kid

theorem expansion_one {xs ys} (e : Expansion g xs ys) : ∀ zs, Expansion g xs zs → ys = zs := by
  induction e with
  | empty =>
    rintro zs ⟨⟩
    rfl
  | @node p ps children below rest kid _ _ one two =>
    intro zs other
    cases other with
    | @node _ _ children' below' rest' kid' tree' next' =>
      have same : children = children' := by
        unfold Contents at kid kid'
        cases o : child p with
        | none => rw [o] at kid kid'; rw [kid,kid']
        | some id =>
          rw [o] at kid kid'
          obtain ⟨v,read,rfl⟩ := kid
          obtain ⟨w,read',rfl⟩ := kid'
          rw [Option.some.inj (read.symm.trans read')]
      subst same
      rw [one _ tree',two _ next']

theorem expansion_part {xs ys} (e : Expansion g xs ys) : ∀ a b : Nat,
    ∃ zs, Expansion g ((xs.take b).drop a) zs ∧ zs.length ≤ ys.length := by
  induction e with
  | empty => exact fun a b => ⟨[],by simpa using .empty,le_rfl⟩
  | @node p ps children below rest kid tree _ _ ih =>
    intro a b
    cases b with
    | zero => exact ⟨[],by simpa using .empty,Nat.zero_le _⟩
    | succ b =>
      cases a with
      | zero =>
        obtain ⟨zs,ok,le⟩ := ih 0 b
        refine ⟨p :: (below ++ zs),?_,by simp only [List.length_cons,List.length_append]; omega⟩
        exact .node kid tree (by simpa using ok)
      | succ a =>
        obtain ⟨zs,ok,le⟩ := ih a b
        exact ⟨zs,by simpa using ok,by simp only [List.length_cons,List.length_append]; omega⟩

/-- A builder between walks. Both indexes start empty. A supply can add
at most one source and one previously unseen ordinary name. The walk
retains both indexes and the order of the key symbols. -/
structure Supplied (b : rewrite.Builder) (e : Nat) : Prop where
  source : Aligned b.source
  ordinary : Aligned b.ordinary
  work : Stack b.work []
  entries : b.source.entries.val.length ≤ e
  names : b.ordinary.entries.val.length ≤ e
  symbols : b.key.symbols.val.length ≤ e

/-- A walk that may still add `n` expressions and `d` rows or entries. The row
`o` gets at most `L` entries. -/
structure Busy (Q : Nat → overlay.Origin → Prop) (b : graph.Graph) (x y : Nat) (m0 : overlay.Map)
    (g0 : graph.Graph) (o : graph.Rows) (L : Nat) (m : overlay.Map) (g : graph.Graph)
    (i r c n d : Nat) : Prop where
  state : State Q b x y m g (i+n) (r+d) c
  move : Moves m0 g0 m g
  out : ∃ v, g.rows.val[o.val]? = some v ∧ v.val.length + d ≤ L

variable {o : graph.Rows} {L : Nat}

theorem Busy.less {n n' d d'} (s : Busy Q b x y m0 g0 o L m g i r c n d) (le : n' ≤ n)
    (fewer : d' ≤ d) : Busy Q b x y m0 g0 o L m g i r c n' d' := by
  obtain ⟨v,read,size⟩ := s.out
  exact ⟨s.state.weaken (by omega) (by omega) le_rfl,s.move,v,read,by omega⟩

theorem Busy.put {n' d} {q : graph.Rows} (s : Busy Q b x y m0 g0 o L m g i r c n' (d+1))
    (new : g0.rows.val.length ≤ q.val) (base : b.rows.val.length ≤ q.val)
    (low : n.val < g.nodes.val.length) :
    rewrite.put g q n ⦃ z => Busy Q b x y m0 g0 o L m z i r c n' d ∧ z.nodes = g.nodes ∧
      z.rows.val.length = g.rows.val.length ⦄ := by
  obtain ⟨z,run,state,move,longer⟩ := finishes ((s.state.weaken (i' := i+n') (r' := r+d)
    le_rfl (by omega) le_rfl).put s.move new base low fun v hit => by
      have := s.state.left.wide v (List.mem_of_getElem? hit)
      omega)
  obtain ⟨v,read,size⟩ := s.out
  refine returns run ⟨⟨state,move,?_⟩,longer.nodes,longer.count⟩
  by_cases same : o.val = q.val
  · rw [same] at read ⊢
    obtain ⟨w,at_,eq⟩ := longer.same v read
    exact ⟨w,at_,by omega⟩
  · exact ⟨v,longer.other _ v same read,by omega⟩

theorem Busy.generated {n' d} (s : Busy Q b x y m0 g0 o L m g i r c (n'+1) d) {t : graph.Term}
    (ok : TermAddress g g.bodies.val.length t) {q : overlay.Origin} (origin : Q g.nodes.val.length q) :
    rewrite.generated g m t q ⦃ n w u => n.val < w.nodes.val.length ∧
      Busy Q b x y m0 g0 o L u w i r c n' d ∧ w.rows = g.rows ⦄ := by
  obtain ⟨⟨a,w,u⟩,run,low,state,move,rows⟩ := finishes ((s.state.weaken (i' := i+n'+1)
    (r' := r+d) (by omega) le_rfl le_rfl).generated ok origin)
  obtain ⟨v,read,size⟩ := s.out
  exact returns run ⟨low,⟨state,s.move.trans move,v,by rw [rows]; exact read,size⟩,rows⟩

theorem Busy.fresh {n' d} (s : Busy Q b x y m0 g0 o L m g i r c n' (d+1)) :
    graph.Graph.bundle g (alloc.vec.Vec.new graph.Node) ⦃ q w => q.val < w.rows.val.length ∧
      Busy Q b x y m0 g0 o L m w i r c n' d ∧ q.val = g.rows.val.length ∧
        g.rows.val.length ≤ w.rows.val.length ⦄ := by
  have room := s.state.left.rows
  obtain ⟨⟨q,w⟩,run,low,state,move,nodes,_,eq⟩ := finishes ((s.state.weaken (i' := i+n')
    (r' := r+d+1) le_rfl (by omega) le_rfl).row (v := alloc.vec.Vec.new graph.Node)
      (by simp) (by simp; omega))
  obtain ⟨v,read,size⟩ := s.out
  exact returns run ⟨low,⟨state,s.move.trans move,v,move.under.row read,by omega⟩,eq,
    move.under.rows.length_le⟩

/-- The only entry of a row is one of its entries. -/
theorem only_known {q : graph.Rows} {row : alloc.vec.Vec graph.Node}
    (read : g.rows.val[q.val]? = some row) :
    graph.Graph.only g q ⦃ o => ∀ a, o = some a → a ∈ row.val ⦄ := by
  unfold graph.Graph.only graph.Graph.bundle_items
  simp only [fetch,deref_val,read,bind_ok]
  split
  · cases first : row.val[(0#usize : Usize).val]? with
    | none => exact returns rfl (by simp)
    | some a =>
      refine returns rfl ?_
      rintro _ ⟨⟩
      exact List.mem_of_getElem? first
  · exact returns rfl (by simp)

/-- A finished group becomes one expression, or its only entry. -/
theorem Busy.group {n' d} (s : Busy Q b x y m0 g0 o L m g i r c (n'+1) d) {q : graph.Rows}
    (low : q.val < g.rows.val.length) (built : ∀ j, Q j .Rebuilt) (l : Bool) :
    rewrite.group g m q l ⦃ n w u => n.val < w.nodes.val.length ∧
      Busy Q b x y m0 g0 o L u w i r c n' d ∧ w.rows = g.rows ⦄ := by
  have read := List.getElem?_eq_getElem low
  generalize g.rows.val[q.val] = row at read
  have inside := s.state.inside.rows row (List.mem_of_getElem? read)
  have make : ∀ t, TermAddress g g.bodies.val.length t →
      rewrite.generated g m t .Rebuilt ⦃ n w u => n.val < w.nodes.val.length ∧
        Busy Q b x y m0 g0 o L u w i r c n' d ∧ w.rows = g.rows ⦄ := fun t ok =>
    s.generated ok (built _)
  unfold rewrite.group
  cases l
  · simp only [Bool.false_eq_true,↓reduceIte]
    unfold graph.Graph.bundle_items
    simp only [fetch,deref_val,read,bind_ok]
    refine via (fun _ => True) (truly (P := fun _ => True) ?_) (fun e _ => ?_)
    · unfold core.slice.Slice.is_empty
      exact returns rfl trivial
    split
    · exact make _ (.ordinary trivial)
    obtain ⟨one,run,known⟩ := finishes (only_known read)
    rw [run,bind_ok]
    cases one with
    | none => exact make _ (.ordinary low)
    | some a =>
      have here := inside a (known a rfl)
      dsimp only
      obtain ⟨e,_,run⟩ := expr_known here
      rw [run,bind_ok]
      refine via (fun _ => True) (by cases e.term <;> exact returns rfl trivial) (fun t _ => ?_)
      split
      · exact make _ (.ordinary low)
      · exact returns (x := (a,g,m)) rfl ⟨here,s.less (Nat.le_succ n') le_rfl,rfl⟩
  · simp only [↓reduceIte]
    exact make _ (.ordinary low)

/-- What one pattern adds to the open steps. -/
private theorem emitted {n' W : Nat} {w : rewrite.Builder} {ts : List rewrite.Step} {ps til t}
    (s : Busy Q b x y m0 g0 o L m g i r c n' n') (source : Aligned w.source) (stack : Stack w.work ts)
    (tasks : Tasks h ps W til g0.rows.val.length g.rows.val.length ts t) {p : graph.Pattern}
    {children below} (same : g.patterns = h.patterns) (kid : Contents h (child p) children)
    (tree : Expansion h children below) (few : below.length ≤ W) (enough : t + 2 * below.length + 2 ≤ n')
    (short : 3 * n' + ts.length ≤ 1610612737)
    (base : b.rows.val.length ≤ g0.rows.val.length)
    (free : ∀ j l, Q j (.Forwarding l)) {q : graph.Rows} (new : g0.rows.val.length ≤ q.val)
    (named : ∀ a, p.kind = .Bind a → a.name.val < g.names.words.val.length)
    (apart : ∀ l, child p = some l → l ≠ ps) (flag : Bool) :
    rewrite.Builder.emit w g m p.kind flag q ⦃ e z u => ∃ us t', e.source = w.source ∧
      e.key = w.key ∧ e.ordinary = w.ordinary ∧ e.own = w.own ∧ Stack e.work us ∧
      3 * t' + us.length < 3 * n' + ts.length ∧
      Tasks h ps W til g0.rows.val.length z.rows.val.length us t' ∧
      Busy Q b x y m0 g0 o L u z i r c t' t' ∧ z.patterns = h.patterns ∧ z.names = g.names ⦄ := by
  have calm := returns (x := (w,g,m)) rfl (P := fun a => ∃ us t', a.1.source = w.source ∧
      a.1.key = w.key ∧ a.1.ordinary = w.ordinary ∧ a.1.own = w.own ∧ Stack a.1.work us ∧
      3 * t' + us.length < 3 * n' + ts.length ∧
      Tasks h ps W til g0.rows.val.length a.2.1.rows.val.length us t' ∧
      Busy Q b x y m0 g0 o L a.2.2 a.2.1 i r c t' t' ∧ a.2.1.patterns = h.patterns ∧
      a.2.1.names = g.names)
    ⟨ts,t,rfl,rfl,rfl,rfl,stack,by omega,tasks,s.less (by omega) (by omega),same,rfl⟩
  have large := RustM3.Driver.platform
  have open_ : ∀ (items : graph.Patterns) (l : Bool), child p = some items →
      (do
        let (children,arena1) ← graph.Graph.bundle g (alloc.vec.Vec.new graph.Node)
        let p1 ← walk.Pending.push w.work (rewrite.Step.Close children q l)
        let p2 ← walk.Pending.push p1 (rewrite.Step.Item items 0#usize children)
        .ok ({w with work := p2},arena1,m)) ⦃ e z u => ∃ us t', e.source = w.source ∧
          e.key = w.key ∧ e.ordinary = w.ordinary ∧ e.own = w.own ∧ Stack e.work us ∧
          3 * t' + us.length < 3 * n' + ts.length ∧
          Tasks h ps W til g0.rows.val.length z.rows.val.length us t' ∧
          Busy Q b x y m0 g0 o L u z i r c t' t' ∧ z.patterns = h.patterns ∧ z.names = g.names ⦄ := by
    intro items l eq
    obtain ⟨n1,rfl⟩ : ∃ n1, n' = n1 + 1 := ⟨n'-1,by omega⟩
    obtain ⟨⟨a,z⟩,made,low,next,at_,grow⟩ := finishes s.fresh
    have old := s.move.under.rows.length_le
    rw [made,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨p1,run,one⟩ := Stack.push stack (.Close a q l) (by omega)
    rw [run,bind_ok]
    obtain ⟨p2,run,two⟩ := Stack.push one (.Item items 0#usize a) (by
      simp only [List.length_cons]; omega)
    rw [run,bind_ok]
    unfold Contents at kid
    rw [eq] at kid
    obtain ⟨v,read,rfl⟩ := kid
    refine returns rfl ⟨_,_,rfl,rfl,rfl,rfl,two,?_,.item read (seen := below) ?_ few (by omega)
      (.close new low (tasks.more grow)),next.less ?_ ?_,?_,?_⟩
    · simp only [List.length_cons]; omega
    · rw [ite_eq_right (apart items eq)]
      simpa using tree
    · omega
    · omega
    · exact (congrArg graph.Graph.patterns (graph_rows made)).trans same
    · have eq := congrArg graph.Graph.names (graph_rows made)
      exact eq
  unfold rewrite.Builder.emit
  cases kind : p.kind with
  | Number _ | Text _ | Boolean _ => exact calm
  | Sequence items => exact open_ items _ (by simp [child,kind])
  | List items => exact open_ items _ (by simp [child,kind])
  | Unpack items => exact open_ items _ (by simp [child,kind])
  | Bind a =>
    dsimp only
    refine via (fun _ => True) (by cases flag <;> exact returns rfl trivial) (fun slot _ => ?_)
    obtain ⟨found,run,_⟩ := finishes (index_runs source a.name slot)
    rw [run,bind_ok]
    cases found with
    | none => exact calm
    | some src =>
      dsimp only
      obtain ⟨n1,rfl⟩ : ∃ n1, n' = n1 + 1 + 1 := ⟨n'-2,by omega⟩
      obtain ⟨⟨a1,z1,u1⟩,run,low,next,rows⟩ := finishes (s.generated (t := .Parameter a.name)
        (.ordinary (named a kind)) (free _ a.name))
      have shape := generated_shape run
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      have finish : ∀ (z2 : graph.Graph) (u2 : overlay.Map) (a2 : graph.Node),
          a2.val < z2.nodes.val.length → Busy Q b x y m0 g0 o L u2 z2 i r c n1 (n1+1+1) →
          z2.rows.val.length = g.rows.val.length → z2.patterns = g.patterns → z2.names = g.names →
          (do
            let arena3 ← rewrite.put z2 q a2
            Result.ok (w,arena3,u2)) ⦃ e z u => ∃ us t', e.source = w.source ∧
              e.key = w.key ∧ e.ordinary = w.ordinary ∧ e.own = w.own ∧ Stack e.work us ∧
              3 * t' + us.length < 3 * (n1+1+1) + ts.length ∧
              Tasks h ps W til g0.rows.val.length z.rows.val.length us t' ∧
              Busy Q b x y m0 g0 o L u z i r c t' t' ∧ z.patterns = h.patterns ∧
              z.names = g.names ⦄ := by
        intro z2 u2 a2 low state count lists words
        obtain ⟨z3,run,last,nodes,size⟩ := finishes (state.put new (by omega) low)
        have shape := put_shape run
        rw [run,bind_ok]
        refine returns rfl ⟨ts,t,rfl,rfl,rfl,rfl,stack,by omega,?_,last.less (by omega) (by omega),?_,?_⟩
        · rw [size,count]
          exact tasks
        · exact shape.1.trans (lists.trans same)
        · exact shape.2.trans words
      have plain := finish z1 u1 a1 low (next.less (by omega) le_rfl) (by rw [rows]) shape.1 shape.2
      obtain ⟨⟨a2,z2,u2⟩,again,low',state,rows'⟩ := finishes (next.generated (t := .Spread a1 none)
        (.ordinary low) (free _ a.name))
      have shape' := generated_shape again
      have marked := finish z2 u2 a2 low' state (by rw [rows',rows]) (shape'.1.trans shape.1)
        (shape'.2.trans shape.2)
      cases mode : a.mode <;> cases flag <;> cases other : src.mode <;>
        simp only [bind_ok,Bool.false_eq_true,↓reduceIte,uncurry_apply_pair] <;>
        first
        | exact plain
        | simpa only [again,uncurry_apply_pair,bind_ok] using marked

/-- The rest of one list from the position `i`. -/
private def tail (ps : graph.Patterns) (til : Nat) (q : graph.Patterns)
    (v : alloc.vec.Vec graph.Pattern) (i : Nat) : List graph.Pattern :=
  (if q = ps then v.val.take til else v.val).drop i

private theorem tail_step {ps q : graph.Patterns} {til i : Nat} {v : alloc.vec.Vec graph.Pattern}
    {p : graph.Pattern} (read : v.val[i]? = some p) (more : q = ps → i < til) :
    tail ps til q v i = p :: tail ps til q v (i+1) := by
  obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp read
  unfold tail
  split
  · next same =>
    have few := more same
    rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega),List.getElem_take,eq]
  · rw [List.drop_eq_getElem_cons low,eq]

/-- The walk of a builder ends, and every open step is done. -/
private theorem walked {ps : graph.Patterns} {til : Usize} {W : Nat}
    (base : b.rows.val.length ≤ g0.rows.val.length) (free : ∀ j l, Q j (.Forwarding l))
    (built : ∀ j, Q j .Rebuilt)
    (named : ∀ v ∈ h.patterns.val, ∀ p ∈ v.val, ∀ a, p.kind = .Bind a →
      a.name.val < h.names.words.val.length)
    (all : ∀ v, h.patterns.val[ps.val]? = some v → ∃ ys, Expansion h v.val ys ∧ ys.length = W) :
    ∀ d n' (w : rewrite.Builder) (m : overlay.Map) (g : graph.Graph) (ts : List rewrite.Step),
      3 * n' + ts.length = d → d ≤ 1610612737 → Aligned w.source → Stack w.work ts →
      Tasks h ps W til.val g0.rows.val.length g.rows.val.length ts n' →
      Busy Q b x y m0 g0 o L m g i r c n' n' → g.patterns = h.patterns → g.names = h.names →
      rewrite.Builder.part_loop w g m ps til ⦃ src key ord work _own z u => src = w.source ∧
        key = w.key ∧ ord = w.ordinary ∧ Stack work [] ∧ State Q b x y u z i r c ∧ Moves m0 g0 u z ∧
          ∃ v, z.rows.val[o.val]? = some v ∧ v.val.length ≤ L ⦄ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n' w m g ts size few source stack tasks s same words
    have large := RustM3.Driver.platform
    rw [rewrite.Builder.part_loop.eq_def]
    cases tasks with
    | nil =>
      rw [Stack.nil stack,bind_ok]
      obtain ⟨v,read,size⟩ := s.out
      exact returns rfl ⟨rfl,rfl,rfl,stack,s.state,s.move,v,read,size⟩
    | @close q p l ts n new low rest =>
      obtain ⟨work,pop,below⟩ := Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨⟨a,z,u⟩,run,here,next,rows⟩ := finishes
        (Busy.group (n' := n) (d := n+1) (s.less (by omega) (by omega)) low built l)
      have shape := group_shape run
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨z2,run,last,nodes,size'⟩ := finishes (next.put new (by omega) here)
      have shape' := put_shape run
      rw [run,bind_ok]
      simp only [List.length_cons] at size
      exact ih (3*n+ts.length) (by omega) n {w with work := work} u z2 ts rfl (by omega) source below
        (by rw [size',rows]; exact rest) last (shape'.1.trans (shape.1.trans same))
        (shape'.2.trans (shape.2.trans words))
    | @item q j p v seen ts n read expand few' new rest =>
      obtain ⟨work,pop,below⟩ := Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      simp only [List.length_cons] at size
      have at_ : g.patterns.val[q.val]? = some v := by rw [same]; exact read
      have mem := List.mem_of_getElem? read
      -- a list that is done
      have over : rewrite.Builder.part_loop {w with work := work} g m ps til
          ⦃ src key ord work _own z u => src = w.source ∧ key = w.key ∧ ord = w.ordinary ∧ Stack work [] ∧
            State Q b x y u z i r c ∧ Moves m0 g0 u z ∧
              ∃ v, z.rows.val[o.val]? = some v ∧ v.val.length ≤ L ⦄ :=
        ih (3*n+ts.length) (by omega) n {w with work := work} m g ts rfl (by omega) source below rest
          (s.less (by omega) (by omega)) same words
      -- one more pattern of the list
      have step : ∀ (a : graph.Pattern) (flag : Bool), v.val[j.val]? = some a →
          (q = ps → j.val < til.val) → ∀ w2, walk.Pending.push work
            (rewrite.Step.Item q (core.num.Usize.saturating_add j 1#usize) p) = .ok w2 →
          (do
            let (self1,arena1,map1) ←
              rewrite.Builder.emit {w with work := w2} g m a.kind flag p
            rewrite.Builder.part_loop self1 arena1 map1 ps til)
          ⦃ src key ord work _own z u => src = w.source ∧ key = w.key ∧ ord = w.ordinary ∧ Stack work [] ∧
            State Q b x y u z i r c ∧ Moves m0 g0 u z ∧
              ∃ v, z.rows.val[o.val]? = some v ∧ v.val.length ≤ L ⦄ := by
        intro a flag here inside w2 push
        obtain ⟨w3,put,more⟩ := Stack.push below
          (rewrite.Step.Item q (core.num.Usize.saturating_add j 1#usize) p) (by omega)
        cases Result.ok_injective (push.symm.trans put)
        have next : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
          have := (List.getElem?_eq_some_iff.mp here).choose
          have := v.property
          rw [Structural.saturated]
          simp only [Usize.max,Usize.numBits,UScalar.ofNatCore_val_eq] at *
          omega
        have whole := expand
        change Expansion h (tail ps til.val q v j.val) seen at whole
        rw [tail_step here inside] at whole
        cases whole with
        | @node _ _ children under later kid tree rest' =>
          simp only [List.length_cons,List.length_append] at s few' size
          have open_ : Tasks h ps W til.val g0.rows.val.length g.rows.val.length
              (.Item q (core.num.Usize.saturating_add j 1#usize) p :: ts)
              (2 * later.length + n) :=
            .item read (by rw [next]; exact rest') (by omega) new rest
          have apart : ∀ l, child a = some l → l ≠ ps := by
            rintro l eq rfl
            unfold Contents at kid
            rw [eq] at kid
            obtain ⟨v0,read0,rfl⟩ := kid
            obtain ⟨ys,full,size⟩ := all v0 read0
            have := congrArg List.length (expansion_one tree ys full)
            omega
          obtain ⟨⟨e,z,u⟩,run,us,t',one,two,orig,_,three,less,four,five,six,seven⟩ := finishes
            (emitted (w := {w with work := w2}) (p := a) s source more open_ same kid tree
              (by omega) (by omega) (by simp only [List.length_cons]; omega) base free new
              (fun b' eq => by rw [words]; exact named v mem a (List.mem_of_getElem? here) b' eq)
              apart flag)
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          simp only [List.length_cons] at less
          have := ih (3*t'+us.length) (by omega) t' e u z us rfl (by omega)
            (by rw [one]; exact source) three four five six
            (seven.trans words)
          rw [one,two,orig] at this
          exact this
      have took : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice graph.Pattern)
          (alloc.vec.Vec.deref v) j = .ok v.val[j.val]? := by simp [fetch]
      have items : graph.Graph.items g q = .ok (alloc.vec.Vec.deref v) := by
        unfold graph.Graph.items
        simp only [fetch,deref_val,at_,bind_ok]
      obtain ⟨w2,push,_⟩ := Stack.push below
        (rewrite.Step.Item q (core.num.Usize.saturating_add j 1#usize) p) (by omega)
      by_cases root : q = ps
      · subst root
        simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
        split
        · next inside =>
          rw [items,bind_ok,took,bind_ok]
          cases here : v.val[j.val]? with
          | none => exact over
          | some a =>
            simp only [lift,bind_ok,push]
            split <;> exact step a _ here (fun _ => by scalar_tac) w2 push
        · exact over
      · have ne : (q != ps) = true := by simp [root]
        simp only [ne,↓reduceIte]
        rw [items,bind_ok,took,bind_ok]
        cases here : v.val[j.val]? with
        | none => exact over
        | some a =>
          simp only [lift,bind_ok,push]
          split <;> exact step a _ here (fun eq => (root eq).elim) w2 push

/-- What one walk of a list may add. -/
def walk : Nat := 536870912

/-- The lists that a rewrite reads. -/
structure Readable (h : graph.Graph) : Prop where
  finite : ∀ v ∈ h.patterns.val, ∃ ys, Expansion h v.val ys ∧ ys.length ≤ 268435456
  named : ∀ v ∈ h.patterns.val, ∀ p ∈ v.val, ∀ a, p.kind = .Bind a →
    a.name.val < h.names.words.val.length

/-- The program of a rewrite, with the lists and the names of `h`. -/
structure Reads (h g : graph.Graph) : Prop where
  lists : Readable h
  patterns : g.patterns = h.patterns
  names : g.names = h.names

theorem Reads.move (q : Reads h g) (move : Moves m g u k) : Reads h k :=
  ⟨q.lists,move.patterns.trans q.patterns,move.under.stable.names.trans q.names⟩

theorem Reads.items (q : Reads h g) {ps : graph.Patterns} (low : ps.val < h.patterns.val.length) :
    ∃ v, h.patterns.val[ps.val]? = some v ∧ v ∈ h.patterns.val ∧
      graph.Graph.items g ps = .ok (alloc.vec.Vec.deref v) := by
  have read := List.getElem?_eq_getElem low
  refine ⟨_,read,List.getElem_mem low,?_⟩
  unfold graph.Graph.items
  simp only [fetch,deref_val,q.patterns,read,bind_ok]

/-- A part of one list becomes one new row. -/
theorem part_runs (q : Reads h g) (free : ∀ j l, Q j (.Forwarding l)) (built : ∀ j, Q j .Rebuilt)
    (p : State Q b x y m g (i+walk) (r+walk+1) c) {w : rewrite.Builder} {e : Nat}
    (s : Supplied w e) {ps : graph.Patterns} (low : ps.val < h.patterns.val.length)
    («from» til : Usize) :
    rewrite.Builder.part w g m ps «from» til ⦃ o w' z u => o.val = g.rows.val.length ∧
      Supplied w' e ∧ State Q b x y u z i r c ∧ Moves m g u z ∧
        ∃ v, z.rows.val[o.val]? = some v ∧ v.val.length ≤ walk ⦄ := by
  obtain ⟨v,read,mem,_⟩ := q.items low
  obtain ⟨ys,full,few⟩ := q.lists.finite v mem
  obtain ⟨seen,expand,less⟩ := expansion_part full «from».val til.val
  have room := p.left.rows
  have big := p.left.nodes
  have small := p.left.small
  have long : walk = 536870912 := rfl
  unfold rewrite.Builder.part
  obtain ⟨⟨o,z⟩,run,here,next,move,_,at_,eq⟩ := finishes
    (State.row (r := r+walk) p (v := alloc.vec.Vec.new graph.Node) (by simp) (by simp; omega))
  have names := congrArg graph.Graph.names (graph_rows run)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨p1,run,stack⟩ := Stack.push s.work (.Item ps «from» o) (by simp; omega)
  rw [run,bind_ok]
  have grow := move.under.rows.length_le
  have before := p.under.rows.length_le
  have tasks : Tasks h ps ys.length til.val g.rows.val.length z.rows.val.length
      [.Item ps «from» o] (2 * seen.length + 0) :=
    .item read (by rw [ite_eq_left rfl]; exact expand) less (by omega) .nil
  have busy : Busy Q b x y m g o walk m z i r c (2 * seen.length + 0) (2 * seen.length + 0) :=
    ⟨next.weaken (by omega) (by omega) le_rfl,move,_,at_,by simp; omega⟩
  obtain ⟨⟨a1,a2,_,a3,a4,a5,a6⟩,run,one,two,ord,three,four,five,six⟩ := finishes
    (walked before free built q.lists.named (W := ys.length) (fun v' read' => by
      cases Option.some.inj (read.symm.trans read')
      exact ⟨ys,full,rfl⟩) _ _ {w with work := p1} m z _ rfl (by simp only [List.length_singleton]; omega)
        s.source stack tasks busy
      (move.patterns.trans q.patterns) (names.trans q.names))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  refine returns rfl ⟨eq,⟨by rw [one]; exact s.source,by rw [ord]; exact s.ordinary,three,
    by rw [one]; exact s.entries,by rw [ord]; exact s.names,by rw [two]; exact s.symbols⟩,four,five,six⟩

theorem build_runs (q : Reads h g) (free : ∀ j l, Q j (.Forwarding l)) (built : ∀ j, Q j .Rebuilt)
    (p : State Q b x y m g (i+walk) (r+walk+1) c) {w : rewrite.Builder} {e : Nat}
    (s : Supplied w e) {ps : graph.Patterns} (low : ps.val < h.patterns.val.length) :
    rewrite.Builder.build w g m ps ⦃ o _w z u => o.val < z.rows.val.length ∧
      State Q b x y u z i r c ∧ Moves m g u z ⦄ := by
  obtain ⟨v,_,_,run⟩ := q.items low
  unfold rewrite.Builder.build
  rw [run,bind_ok]
  obtain ⟨⟨o,w',z,u⟩,run,_,_,three,four,v',read,_⟩ := finishes
    (part_runs q free built p s low 0#usize (Slice.len (alloc.vec.Vec.deref v)))
  exact returns run ⟨(List.getElem?_eq_some_iff.mp read).choose,three,four⟩

end RustM4.Configured.SourceScheduledRewriting

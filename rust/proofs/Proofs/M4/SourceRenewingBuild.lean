import Proofs.M4.SourceRenewingRoom

/-! Build the arguments of a generated call with the metered builder. The builder walks one short
list. Each pattern costs at most two expressions and one entry of a row, and a group costs one new
row. So no new row is longer than the walk. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting
open SourceScheduledResolution (truly)
open Host.Storage (TermAddress)
open Patterns (Expansion Contents child)

variable {b g h k g0 : graph.Graph} {m u v m0 : overlay.Map} {n : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j d e : Nat}

/-- The open steps of a builder. The numbers at the end bound the expressions and the entries that
they may still cost, and they count the open groups. The lists come from `g` and have at most `W`
patterns each, nested ones included. New rows start at `lo`, and there are `hi` rows. -/
private inductive Tasks (g : graph.Graph) (ps : graph.Patterns) (W til lo hi : Nat) :
    List rewrite.Step → Nat → Nat → Nat → Prop
  | nil : Tasks g ps W til lo hi [] 0 0 0
  | item {q : graph.Patterns} {i : Usize} {o : graph.Rows} {v : alloc.vec.Vec graph.Pattern}
      {seen ts n e f} (read : g.patterns.val[q.val]? = some v)
      (expand : Expansion g ((if q = ps then v.val.take til else v.val).drop i.val) seen)
      (few : seen.length ≤ W) (new : lo ≤ o.val) (rest : Tasks g ps W til lo hi ts n e f) :
      Tasks g ps W til lo hi (.Item q i o :: ts) (2 * seen.length + n) (seen.length + e) f
  | close {q o : graph.Rows} {l ts n e f} (new : lo ≤ o.val) (low : q.val < hi)
      (rest : Tasks g ps W til lo hi ts n e f) :
      Tasks g ps W til lo hi (.Close q o l :: ts) (1 + n) (1 + e) (1 + f)

private theorem Tasks.more {ps W til lo hi hi' ts n e f} (t : Tasks g ps W til lo hi ts n e f)
    (le : hi ≤ hi') : Tasks g ps W til lo hi' ts n e f := by
  induction t with
  | nil => exact .nil
  | item read expand few new _ ih => exact .item read expand few new ih
  | close new low _ ih => exact .close new (by omega) ih

/-- A builder between two walks. -/
structure Supplied (b : katlang_kernel.rewrite.Builder) (e : Nat) : Prop where
  source : Aligned b.source
  ordinary : Aligned b.ordinary
  work : Stack b.work []
  entries : b.source.entries.val.length ≤ e
  names : b.ordinary.entries.val.length ≤ e
  symbols : b.key.symbols.val.length ≤ e

theorem Supplied.more {w : katlang_kernel.rewrite.Builder} (a : Supplied w e) (le : e ≤ d) : Supplied w d :=
  ⟨a.source,a.ordinary,a.work,a.entries.trans le,a.names.trans le,a.symbols.trans le⟩

/-- A walk that may still add `n` expressions and `d` rows or entries. Every new row has room for
`e` more entries, up to `L`. Each of its entries has an expression or a row of its own among the new
ones, and `f` more such entries are already paid. -/
private structure Busy (Q : Nat → overlay.Origin → Prop) (b : graph.Graph) (x y : Nat)
    (m0 : overlay.Map) (g0 : graph.Graph) (o : graph.Rows) (L : Nat) (m : overlay.Map)
    (g : graph.Graph) (i r c n d e f : Nat) : Prop where
  state : State Q b x y m g (i+n) (r+d) c
  move : Moves m0 g0 m g
  here : o.val < g.rows.val.length
  room : e ≤ L
  tidy : ∀ (j : Nat) v, g0.rows.val.length ≤ j → g.rows.val[j]? = some v → v.val.length + e ≤ L
  spare : f ≤ added g0 g
  paid : ∀ (j : Nat) v, g0.rows.val.length ≤ j → g.rows.val[j]? = some v →
    v.val.length + f ≤ added g0 g

variable {o : graph.Rows} {L : Nat}

/-- One more row. -/
theorem bundle_count {v : alloc.vec.Vec graph.Node} {q : graph.Rows}
    (room : g.rows.val.length < Usize.max) (run : graph.Graph.bundle g v = .ok (q,h)) :
    h.rows.val.length = g.rows.val.length + 1 := by
  unfold graph.Graph.bundle at run
  obtain ⟨rs,push,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨rs',push',rows⟩ := RustM2.push g.rows v room
  cases Result.ok_injective (push.symm.trans push')
  simp [rows]

private theorem Busy.less {n n' d d' e e' f f'} (s : Busy Q b x y m0 g0 o L m g i r c n d e f)
    (le : n' ≤ n) (fewer : d' ≤ d) (under : e' ≤ e) (last : f' ≤ f) :
    Busy Q b x y m0 g0 o L m g i r c n' d' e' f' :=
  ⟨s.state.weaken (by omega) (by omega) le_rfl,s.move,s.here,under.trans s.room,fun j v high read => by
    have := s.tidy j v high read
    omega,last.trans s.spare,fun j v high read => by
    have := s.paid j v high read
    omega⟩

private theorem Busy.put {n' d e f} {q : graph.Rows}
    (s : Busy Q b x y m0 g0 o L m g i r c n' (d+1) (e+1) (f+1))
    (new : g0.rows.val.length ≤ q.val) (base : b.rows.val.length ≤ q.val)
    (low : n.val < g.nodes.val.length) :
    rewrite.put g q n ⦃ z => Busy Q b x y m0 g0 o L m z i r c n' d e f ∧ z.nodes = g.nodes ∧
      z.rows.val.length = g.rows.val.length ⦄ := by
  obtain ⟨z,run,state,move,longer⟩ := finishes ((s.state.weaken (i' := i+n') (r' := r+d)
    le_rfl (by omega) le_rfl).put s.move new base low fun v hit => by
      have := s.state.left.wide v (List.mem_of_getElem? hit)
      omega)
  have same : added g0 z = added g0 g := by unfold added; rw [longer.nodes,longer.count]
  have entry : ∀ (j : Nat) v, g0.rows.val.length ≤ j → z.rows.val[j]? = some v →
      v.val.length + e ≤ L ∧ v.val.length + f ≤ added g0 g := by
    intro j v high read
    have here := (List.getElem?_eq_some_iff.mp read).choose
    rw [longer.count] at here
    have old := List.getElem?_eq_getElem here
    have fit := s.tidy j _ high old
    have fit' := s.paid j _ high old
    by_cases same : j = q.val
    · subst same
      obtain ⟨w,at_,eq⟩ := longer.same _ old
      cases Option.some.inj (at_.symm.trans read)
      omega
    · cases Option.some.inj ((longer.other j _ same old).symm.trans read)
      omega
  exact returns run ⟨⟨state,move,by rw [longer.count]; exact s.here,by have := s.room; omega,
    fun j v high read => (entry j v high read).1,by have := s.spare; omega,
    fun j v high read => same ▸ (entry j v high read).2⟩,longer.nodes,longer.count⟩

private theorem Busy.generated {n' d e f} (s : Busy Q b x y m0 g0 o L m g i r c (n'+1) d e f)
    {t : graph.Term} (ok : TermAddress g g.bodies.val.length t) {q : overlay.Origin}
    (origin : Q g.nodes.val.length q) :
    rewrite.generated g m t q ⦃ n w u => n.val < w.nodes.val.length ∧
      Busy Q b x y m0 g0 o L u w i r c n' d e (f+1) ∧ w.rows = g.rows ⦄ := by
  have size := s.state.placed.length
  have small := s.state.left.small.1
  have room := s.state.left.nodes
  obtain ⟨⟨a,w,u⟩,run,low,state,move,rows⟩ := finishes ((s.state.weaken (i' := i+n'+1)
    (r' := r+d) (by omega) le_rfl le_rfl).generated ok origin)
  have more : w.nodes.val.length = g.nodes.val.length + 1 := by
    have run' := run
    unfold rewrite.generated graph.Graph.expression at run'
    obtain ⟨⟨_,g1⟩,first,run'⟩ := returned run'
    obtain ⟨ns,push,first⟩ := returned first
    cases Result.ok_injective first
    obtain ⟨_,_,run'⟩ := returned run'
    cases Result.ok_injective run'
    obtain ⟨ns',push',nodes⟩ := RustM2.push g.nodes (⟨t,none,none⟩ : graph.Expression) (by omega)
    cases Result.ok_injective (push.symm.trans push')
    simp [nodes]
  have grow : added g0 w = added g0 g + 1 := by
    have := s.move.under.nodes.length_le
    unfold added
    rw [rows]
    omega
  refine returns run ⟨low,⟨state,s.move.trans move,by rw [rows]; exact s.here,s.room,
    by rw [rows]; exact s.tidy,by have := s.spare; omega,fun j v high read => ?_⟩,rows⟩
  rw [rows] at read
  have := s.paid j v high read
  omega

private theorem Busy.fresh {n' d e f} (s : Busy Q b x y m0 g0 o L m g i r c n' (d+1) e f) :
    graph.Graph.bundle g (alloc.vec.Vec.new graph.Node) ⦃ q w => q.val < w.rows.val.length ∧
      Busy Q b x y m0 g0 o L m w i r c n' d e (f+1) ∧ q.val = g.rows.val.length ∧
        g.rows.val.length ≤ w.rows.val.length ⦄ := by
  have room := s.state.left.rows
  have small := s.state.left.small.2
  obtain ⟨⟨q,w⟩,run,low,state,move,nodes,at_,eq⟩ := finishes ((s.state.weaken (i' := i+n')
    (r' := r+d+1) le_rfl (by omega) le_rfl).row (v := alloc.vec.Vec.new graph.Node)
      (by simp) (by simp; omega))
  have last := bundle_count (by omega) run
  have grow : added g0 w = added g0 g + 1 := by
    have := s.move.under.rows.length_le
    unfold added
    rw [nodes]
    omega
  have entry : ∀ (j : Nat) v, g0.rows.val.length ≤ j → w.rows.val[j]? = some v →
      v.val.length + e ≤ L ∧ v.val.length + f ≤ added g0 g := by
    intro j v high read
    by_cases old : j < g.rows.val.length
    · have was := List.getElem?_eq_getElem old
      cases Option.some.inj ((move.under.row was).symm.trans read)
      exact ⟨s.tidy j _ high was,s.paid j _ high was⟩
    · have here := (List.getElem?_eq_some_iff.mp read).choose
      have : j = q.val := by omega
      subst this
      cases Option.some.inj (at_.symm.trans read)
      have := s.room
      have := s.spare
      simp
      omega
  exact returns run ⟨low,⟨state,s.move.trans move,s.here.trans_le move.under.rows.length_le,s.room,
    fun j v high read => (entry j v high read).1,by have := s.spare; omega,fun j v high read => by
      have := (entry j v high read).2
      omega⟩,eq,move.under.rows.length_le⟩

/-- A finished group becomes one expression, or its only entry. -/
private theorem Busy.group {n' d e f} (s : Busy Q b x y m0 g0 o L m g i r c (n'+1) d e f)
    {q : graph.Rows} (low : q.val < g.rows.val.length) (built : ∀ j, Q j .Rebuilt) (l : Bool) :
    rewrite.group g m q l ⦃ n w u => n.val < w.nodes.val.length ∧
      Busy Q b x y m0 g0 o L u w i r c n' d e f ∧ w.rows = g.rows ⦄ := by
  have read := List.getElem?_eq_getElem low
  generalize g.rows.val[q.val] = row at read
  have inside := s.state.inside.rows row (List.mem_of_getElem? read)
  have make : ∀ t, TermAddress g g.bodies.val.length t →
      rewrite.generated g m t .Rebuilt ⦃ n w u => n.val < w.nodes.val.length ∧
        Busy Q b x y m0 g0 o L u w i r c n' d e f ∧ w.rows = g.rows ⦄ := fun t ok => by
    obtain ⟨⟨a,w,u⟩,run,here,next,rows⟩ := finishes (s.generated ok (built _))
    exact returns run ⟨here,next.less le_rfl le_rfl le_rfl (Nat.le_succ f),rows⟩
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
      · exact returns (x := (a,g,m)) rfl ⟨here,s.less (Nat.le_succ n') le_rfl le_rfl le_rfl,rfl⟩
  · simp only [↓reduceIte]
    exact make _ (.ordinary low)

/-- What one pattern adds to the open steps. -/
private theorem emitted {n' e' W : Nat} {w : katlang_kernel.rewrite.Builder} {ts : List rewrite.Step}
    {ps til t q' f} (s : Busy Q b x y m0 g0 o L m g i r c n' n' e' f) (source : Aligned w.source)
    (stack : Stack w.work ts)
    (tasks : Tasks h ps W til g0.rows.val.length g.rows.val.length ts t q' f) {p : graph.Pattern}
    {children below} (same : g.patterns = h.patterns) (kid : Contents h (child p) children)
    (tree : Expansion h children below) (few : below.length ≤ W)
    (enough : t + 2 * below.length + 2 ≤ n') (wide : q' + below.length + 1 ≤ e')
    (short : 3 * n' + ts.length ≤ 2415919105)
    (base : b.rows.val.length ≤ g0.rows.val.length)
    (free : ∀ j l, Q j (.Forwarding l)) {q : graph.Rows} (new : g0.rows.val.length ≤ q.val)
    (named : ∀ a, p.kind = .Bind a → a.name.val < g.names.words.val.length)
    (apart : ∀ l, child p = some l → l ≠ ps) (flag : Bool) :
    katlang_kernel.rewrite.Builder.emit w g m p.kind flag q ⦃ e z u => ∃ us t' q'' f', e.source = w.source ∧
      e.key = w.key ∧ e.ordinary = w.ordinary ∧ e.own = w.own ∧ Stack e.work us ∧
      3 * t' + us.length < 3 * n' + ts.length ∧
      Tasks h ps W til g0.rows.val.length z.rows.val.length us t' q'' f' ∧
      Busy Q b x y m0 g0 o L u z i r c t' t' q'' f' ∧ z.patterns = h.patterns ∧
      z.names = g.names ⦄ := by
  have calm := returns (x := (w,g,m)) rfl (P := fun a => ∃ us t' q'' f', a.1.source = w.source ∧
      a.1.key = w.key ∧ a.1.ordinary = w.ordinary ∧ a.1.own = w.own ∧ Stack a.1.work us ∧
      3 * t' + us.length < 3 * n' + ts.length ∧
      Tasks h ps W til g0.rows.val.length a.2.1.rows.val.length us t' q'' f' ∧
      Busy Q b x y m0 g0 o L a.2.2 a.2.1 i r c t' t' q'' f' ∧ a.2.1.patterns = h.patterns ∧
      a.2.1.names = g.names)
    ⟨ts,t,q',f,rfl,rfl,rfl,rfl,stack,by omega,tasks,s.less (by omega) (by omega) (by omega) le_rfl,
      same,rfl⟩
  have large := RustM3.Driver.platform
  have open_ : ∀ (items : graph.Patterns) (l : Bool), child p = some items →
      (do
        let (children,arena1) ← graph.Graph.bundle g (alloc.vec.Vec.new graph.Node)
        let p1 ← walk.Pending.push w.work (rewrite.Step.Close children q l)
        let p2 ← walk.Pending.push p1 (rewrite.Step.Item items 0#usize children)
        .ok ({w with work := p2},arena1,m)) ⦃ e z u => ∃ us t' q'' f', e.source = w.source ∧
          e.key = w.key ∧ e.ordinary = w.ordinary ∧ e.own = w.own ∧ Stack e.work us ∧
          3 * t' + us.length < 3 * n' + ts.length ∧
          Tasks h ps W til g0.rows.val.length z.rows.val.length us t' q'' f' ∧
          Busy Q b x y m0 g0 o L u z i r c t' t' q'' f' ∧ z.patterns = h.patterns ∧
          z.names = g.names ⦄ := by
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
    refine returns rfl ⟨_,_,_,_,rfl,rfl,rfl,rfl,two,?_,.item read (seen := below) ?_ few (by omega)
      (.close new low (tasks.more grow)),next.less ?_ ?_ ?_ ?_,?_,?_⟩
    · simp only [List.length_cons]; omega
    · rw [ite_eq_right (apart items eq)]
      simpa using tree
    · omega
    · omega
    · omega
    · omega
    · exact (congrArg graph.Graph.patterns (graph_rows made)).trans same
    · have eq := congrArg graph.Graph.names (graph_rows made)
      exact eq
  unfold katlang_kernel.rewrite.Builder.emit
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
      obtain ⟨e1,rfl⟩ : ∃ e1, e' = e1 + 1 := ⟨e'-1,by omega⟩
      obtain ⟨⟨a1,z1,u1⟩,run,low,next,rows⟩ := finishes (s.generated (t := .Parameter a.name)
        (.ordinary (named a kind)) (free _ a.name))
      have shape := generated_shape run
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      have finish : ∀ (z2 : graph.Graph) (u2 : overlay.Map) (a2 : graph.Node),
          a2.val < z2.nodes.val.length → Busy Q b x y m0 g0 o L u2 z2 i r c n1 (n1+1+1) (e1+1) (f+1) →
          z2.rows.val.length = g.rows.val.length → z2.patterns = g.patterns → z2.names = g.names →
          (do
            let arena3 ← rewrite.put z2 q a2
            Result.ok (w,arena3,u2)) ⦃ e z u => ∃ us t' q'' f', e.source = w.source ∧
              e.key = w.key ∧ e.ordinary = w.ordinary ∧ e.own = w.own ∧ Stack e.work us ∧
              3 * t' + us.length < 3 * (n1+1+1) + ts.length ∧
              Tasks h ps W til g0.rows.val.length z.rows.val.length us t' q'' f' ∧
              Busy Q b x y m0 g0 o L u z i r c t' t' q'' f' ∧ z.patterns = h.patterns ∧
              z.names = g.names ⦄ := by
        intro z2 u2 a2 low state count lists words
        obtain ⟨z3,run,last,nodes,size⟩ := finishes (state.put new (by omega) low)
        have shape := put_shape run
        rw [run,bind_ok]
        refine returns rfl ⟨ts,t,q',f,rfl,rfl,rfl,rfl,stack,by omega,?_,
          last.less (by omega) (by omega) (by omega) le_rfl,?_,?_⟩
        · rw [size,count]
          exact tasks
        · exact shape.1.trans (lists.trans same)
        · exact shape.2.trans words
      have plain := finish z1 u1 a1 low (next.less (by omega) le_rfl le_rfl le_rfl) (by rw [rows])
        shape.1 shape.2
      obtain ⟨⟨a2,z2,u2⟩,again,low',state,rows'⟩ := finishes (next.generated (t := .Spread a1 none)
        (.ordinary low) (free _ a.name))
      have shape' := generated_shape again
      have marked := finish z2 u2 a2 low' (state.less le_rfl le_rfl le_rfl (Nat.le_succ _))
        (by rw [rows',rows]) (shape'.1.trans shape.1) (shape'.2.trans shape.2)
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
    ∀ d n' e' f (w : katlang_kernel.rewrite.Builder) (m : overlay.Map) (g : graph.Graph)
      (ts : List rewrite.Step), 3 * n' + ts.length = d → d ≤ 2415919105 → Aligned w.source → Stack w.work ts →
      Tasks h ps W til.val g0.rows.val.length g.rows.val.length ts n' e' f →
      Busy Q b x y m0 g0 o L m g i r c n' n' e' f → g.patterns = h.patterns → g.names = h.names →
      katlang_kernel.rewrite.Builder.part_loop w g m ps til ⦃ src key ord work _own z u => src = w.source ∧
        key = w.key ∧ ord = w.ordinary ∧ Stack work [] ∧ State Q b x y u z i r c ∧ Moves m0 g0 u z ∧
          o.val < z.rows.val.length ∧ Fresh g0 z L ∧ Fresh g0 z (added g0 z) ⦄ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n' e' f w m g ts size few source stack tasks s same words
    have large := RustM3.Driver.platform
    rw [katlang_kernel.rewrite.Builder.part_loop.eq_def]
    cases tasks with
    | nil =>
      rw [Stack.nil stack,bind_ok]
      exact returns rfl ⟨rfl,rfl,rfl,stack,s.state,s.move,s.here,s.tidy,s.paid⟩
    | @close q p l ts n e f new low rest =>
      obtain ⟨work,pop,below⟩ := Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨⟨a,z,u⟩,run,here,next,rows⟩ := finishes
        (Busy.group (n' := n) (d := n+1) (e := e+1) (f := f+1)
          (s.less (by omega) (by omega) (by omega) (by omega)) low built l)
      have shape := group_shape run
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨z2,run,last,nodes,size'⟩ := finishes (next.put new (by omega) here)
      have shape' := put_shape run
      rw [run,bind_ok]
      simp only [List.length_cons] at size
      exact ih (3*n+ts.length) (by omega) n e f {w with work := work} u z2 ts rfl (by omega) source below
        (by rw [size',rows]; exact rest) last (shape'.1.trans (shape.1.trans same))
        (shape'.2.trans (shape.2.trans words))
    | @item q j p v seen ts n e _ read expand few' new rest =>
      obtain ⟨work,pop,below⟩ := Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      simp only [List.length_cons] at size
      have at_ : g.patterns.val[q.val]? = some v := by rw [same]; exact read
      have mem := List.mem_of_getElem? read
      -- a list that is done
      have over : katlang_kernel.rewrite.Builder.part_loop {w with work := work} g m ps til
          ⦃ src key ord work _own z u => src = w.source ∧ key = w.key ∧ ord = w.ordinary ∧
            Stack work [] ∧ State Q b x y u z i r c ∧ Moves m0 g0 u z ∧
              o.val < z.rows.val.length ∧ Fresh g0 z L ∧ Fresh g0 z (added g0 z) ⦄ :=
        ih (3*n+ts.length) (by omega) n e f {w with work := work} m g ts rfl (by omega) source below rest
          (s.less (by omega) (by omega) (by omega) le_rfl) same words
      -- one more pattern of the list
      have step : ∀ (a : graph.Pattern) (flag : Bool), v.val[j.val]? = some a →
          (q = ps → j.val < til.val) → ∀ w2, walk.Pending.push work
            (rewrite.Step.Item q (core.num.Usize.saturating_add j 1#usize) p) = .ok w2 →
          (do
            let (self1,arena1,map1) ←
              katlang_kernel.rewrite.Builder.emit {w with work := w2} g m a.kind flag p
            katlang_kernel.rewrite.Builder.part_loop self1 arena1 map1 ps til)
          ⦃ src key ord work _own z u => src = w.source ∧ key = w.key ∧ ord = w.ordinary ∧
            Stack work [] ∧ State Q b x y u z i r c ∧ Moves m0 g0 u z ∧
              o.val < z.rows.val.length ∧ Fresh g0 z L ∧ Fresh g0 z (added g0 z) ⦄ := by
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
              (2 * later.length + n) (later.length + e) f :=
            .item read (by rw [next]; exact rest') (by omega) new rest
          have apart : ∀ l, child a = some l → l ≠ ps := by
            rintro l eq rfl
            unfold Contents at kid
            rw [eq] at kid
            obtain ⟨v0,read0,rfl⟩ := kid
            obtain ⟨ys,full,size⟩ := all v0 read0
            have := congrArg List.length (expansion_one tree ys full)
            omega
          obtain ⟨⟨e1,z,u⟩,run,us,t',q'',f',one,two,names,_,three,less,four,five,six,seven⟩ := finishes
            (emitted (w := {w with work := w2}) (p := a) s source more open_ same kid tree
              (by omega) (by omega) (by omega) (by simp only [List.length_cons]; omega) base free new
              (fun b' eq => by rw [words]; exact named v mem a (List.mem_of_getElem? here) b' eq)
              apart flag)
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          simp only [List.length_cons] at less
          have := ih (3*t'+us.length) (by omega) t' q'' f' e1 u z us rfl (by omega)
            (by rw [one]; exact source) three four five six
            (seven.trans words)
          rw [one,two,names] at this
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
def pass : Nat := 805306368

/-- A part of one list becomes one new row. -/
theorem part_runs (q : Views h g) (free : ∀ j l, Q j (.Forwarding l)) (built : ∀ j, Q j .Rebuilt)
    (p : State Q b x y m g (i+pass) (r+pass+1) c) {w : katlang_kernel.rewrite.Builder} {e : Nat}
    (s : Supplied w e) {ps : graph.Patterns} (tight : Tight h ps) («from» til : Usize) :
    katlang_kernel.rewrite.Builder.part w g m ps «from» til ⦃ o w' z u => o.val = g.rows.val.length ∧
      o.val < z.rows.val.length ∧ Supplied w' e ∧ State Q b x y u z i r c ∧ Moves m g u z ∧
        Fresh g z 402653184 ∧ Fresh g z (added g z) ⦄ := by
  obtain ⟨v,ys,read,full,few⟩ := tight
  obtain ⟨seen,expand,less⟩ := expansion_part full «from».val til.val
  have room := p.left.rows
  have big := p.left.nodes
  have small := p.left.small
  have long : pass = 805306368 := rfl
  unfold katlang_kernel.rewrite.Builder.part
  obtain ⟨⟨o,z⟩,run,here,next,move,nodes,at_,eq⟩ := finishes
    (State.row (r := r+pass) p (v := alloc.vec.Vec.new graph.Node) (by simp) (by simp; omega))
  have names := congrArg graph.Graph.names (graph_rows run)
  have count := bundle_count (by omega) run
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨p1,run,stack⟩ := Stack.push s.work (.Item ps «from» o) (by simp; omega)
  rw [run,bind_ok]
  have grow := move.under.rows.length_le
  have before := p.under.rows.length_le
  have tasks : Tasks h ps ys.length til.val g.rows.val.length z.rows.val.length
      [.Item ps «from» o] (2 * seen.length + 0) (seen.length + 0) 0 :=
    .item read (by rw [ite_eq_left rfl]; exact expand) less (by omega) .nil
  have busy : Busy Q b x y m g o 402653184 m z i r c (2 * seen.length + 0) (2 * seen.length + 0)
      (seen.length + 0) 0 := by
    have lone : ∀ (j : Nat) w, g.rows.val.length ≤ j → z.rows.val[j]? = some w → w.val.length = 0 := by
      intro j w high hit
      have low := (List.getElem?_eq_some_iff.mp hit).choose
      have : j = o.val := by omega
      subst this
      cases Option.some.inj (at_.symm.trans hit)
      simp
    refine ⟨next.weaken (by omega) (by omega) le_rfl,move,here,by omega,fun j w high hit => ?_,
      Nat.zero_le _,fun j w high hit => ?_⟩
    · have := lone j w high hit
      omega
    · have := lone j w high hit
      omega
  obtain ⟨⟨a1,a2,a3,a4,a5,a6,a7⟩,run,one,two,ord,three,four,five,six,seven,eight⟩ := finishes
    (walked before free built q.named (W := ys.length) (fun v' read' => by
      cases Option.some.inj (read.symm.trans read')
      exact ⟨ys,full,rfl⟩) _ _ _ _ {w with work := p1} m z _ rfl
      (by simp only [List.length_singleton]; omega) s.source stack tasks busy
      (move.patterns.trans q.patterns) (names.trans q.names))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  refine returns rfl ⟨eq,six,⟨by rw [one]; exact s.source,by rw [ord]; exact s.ordinary,three,
    by rw [one]; exact s.entries,by rw [ord]; exact s.names,by rw [two]; exact s.symbols⟩,four,five,
    seven,eight⟩

theorem build_runs (q : Views h g) (free : ∀ j l, Q j (.Forwarding l)) (built : ∀ j, Q j .Rebuilt)
    (p : State Q b x y m g (i+pass) (r+pass+1) c) {w : katlang_kernel.rewrite.Builder} {e : Nat}
    (s : Supplied w e) {ps : graph.Patterns} (tight : Tight h ps) :
    katlang_kernel.rewrite.Builder.build w g m ps ⦃ o _w z u => o.val < z.rows.val.length ∧
      State Q b x y u z i r c ∧ Moves m g u z ∧ Fresh g z 402653184 ∧ Fresh g z (added g z) ⦄ := by
  obtain ⟨v,_,_,run⟩ := q.items tight.low
  unfold katlang_kernel.rewrite.Builder.build
  rw [run,bind_ok]
  obtain ⟨⟨o,w',z,u⟩,run,_,low,_,three,four,five⟩ := finishes
    (part_runs q free built p s tight 0#usize (Slice.len (alloc.vec.Vec.deref v)))
  exact returns run ⟨low,three,four,five⟩

end RustM4.Configured.SourceRenewing

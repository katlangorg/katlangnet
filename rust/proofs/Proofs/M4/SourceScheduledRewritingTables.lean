import Proofs.M4.SourceScheduledRewritingBuild

/-! The tables of a rewrite. Each of them grows by a known number of entries,
and every row or expression in them is stored. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly)
open Host.Storage (TermAddress)

/-- A sound catalog with at most `z` keys. -/
structure Few (c : catalog.Catalog) (z : Nat) : Prop where
  keys : RustM3.Names.Indexed c
  size : c.keys.val.length ≤ z

theorem Few.find {c : catalog.Catalog} {z : Nat} (h : Few c z) (k : catalog.Key) :
    catalog.Catalog.find c k ⦃ _o => True ⦄ := by
  obtain ⟨_,run,_⟩ := RustM3.Names.find h.keys k
  exact returns run trivial

theorem Few.intern {c : catalog.Catalog} {z : Nat} (h : Few c z) (k : catalog.Key)
    (room : z < Usize.max) : catalog.Catalog.intern c k ⦃ _a d => Few d (z+1) ⦄ := by
  have := h.size
  obtain ⟨i,added,d,run,ok,_,step⟩ := RustM3.Names.intern h.keys k (by omega)
  refine returns run ⟨ok,?_⟩
  cases added
  · simp only [Bool.false_eq_true,↓reduceIte] at step
    rw [step]
    omega
  · simp only [↓reduceIte] at step
    rw [step.2.2,List.length_append,List.length_singleton]
    omega

theorem Few.new : catalog.Catalog.new ⦃ c => Few c 0 ⦄ :=
  returns (x := RustM3.Names.blank) (by simp [catalog.Catalog.new,RustM3.Names.blank])
    ⟨RustM3.Names.empty,by simp [RustM3.Names.blank]⟩

/-- An index with at most `z` entries. -/
structure Short {α : Type} (t : scope.Index α) (z : Nat) : Prop where
  aligned : Aligned t
  size : t.entries.val.length ≤ z

theorem Short.insert {α : Type} {t : scope.Index α} {z : Nat} (h : Short t z) (i j : Usize) (x : α)
    (room : z < Usize.max) : scope.Index.insert t i j x ⦃ _b u => Short u (z+1) ∧
      ∀ a ∈ u.entries.val, a ∈ t.entries.val ∨ a = x ⦄ := by
  have := h.size
  obtain ⟨fresh,u,run,ok,_,step⟩ := Ownership.insert h.aligned i j x (by omega)
  cases fresh
  · simp only [Bool.false_eq_true,↓reduceIte] at step
    subst step
    exact returns run ⟨⟨ok,by omega⟩,fun _ hit => .inl hit⟩
  · simp only [↓reduceIte] at step
    refine returns run ⟨⟨ok,?_⟩,fun a hit => ?_⟩
    · rw [step.1,List.length_append,List.length_singleton]
      omega
    · rw [step.1,List.mem_append,List.mem_singleton] at hit
      exact hit

theorem Short.new (α : Type) : scope.Index.new α ⦃ t => Short t 0 ⦄ := by
  obtain ⟨t,run,ok,blank,_⟩ := Ownership.empty α
  exact returns run ⟨ok,by simp [blank]⟩

theorem Short.get {α : Type} {t : scope.Index α} {z : Nat} (h : Short t z) (i j : Usize) :
    scope.Index.get t i j ⦃ _o => True ⦄ := truly (index_runs h.aligned i j)

/-- Everything that one recorded call names is stored. -/
def Logged (p : graph.Graph) (x : rewrite.Application) : Prop :=
  x.owner.val < p.bodies.val.length ∧ x.demand.reference.val < p.nodes.val.length ∧
    x.demand.patterns.val < p.patterns.val.length ∧ x.call.val < p.nodes.val.length ∧
      x.arguments.val < p.rows.val.length

/-- Everything that one recorded problem names is stored. -/
def Faulted (p : graph.Graph) (x : rewrite.forward.Fault) : Prop :=
  x.owner.val < p.bodies.val.length ∧ match x.problem with
    | .Unsupplied d _ => d.reference.val < p.nodes.val.length
    | .Family n i _ _ => n.val < p.nodes.val.length ∧ i.val < p.bodies.val.length

/-- The tables of a rewrite of `p` with at most `z` entries each. -/
structure Noted (p : graph.Graph) (r : rewrite.Rewrites) (z : Nat) : Prop where
  lifted : Short r.lifted z
  ordinary : Short r.ordinary z ∧ ∀ a ∈ r.ordinary.entries.val, Aligned a.names
  arranged : Few r.arranged.keys z ∧ r.arranged.values.val.length ≤ z ∧
    ∀ q ∈ r.arranged.values.val, q.val < p.rows.val.length
  calls : Few r.calls z ∧ r.bundles.val.length ≤ z ∧
    ∀ q ∈ r.bundles.val, q.val < p.rows.val.length
  applications : r.applications.val.length ≤ z ∧ ∀ x ∈ r.applications.val, Logged p x
  issues : r.issues.val.length ≤ z ∧ ∀ x ∈ r.issues.val, Faulted p x
  omissions : r.omissions.val.length ≤ z

variable {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map} {n : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j d z e : Nat} {t : rewrite.Rewrites}
  {w : rewrite.Builder} {ps : graph.Patterns} {s : signature.Selection}

theorem Few.more {t : catalog.Catalog} (h : Few t z) (le : z ≤ e) : Few t e :=
  ⟨h.keys,h.size.trans le⟩

theorem Short.more {α : Type} {t : scope.Index α} (h : Short t z) (le : z ≤ e) : Short t e :=
  ⟨h.aligned,h.size.trans le⟩

theorem Noted.grow (a : Noted p t z) (nodes : p.nodes.val.length ≤ g.nodes.val.length)
    (rows : p.rows.val.length ≤ g.rows.val.length)
    (patterns : p.patterns.val.length ≤ g.patterns.val.length)
    (bodies : g.bodies.val.length = p.bodies.val.length) (le : z ≤ e) : Noted g t e := by
  obtain ⟨one,two,⟨three,four,five⟩,⟨six,seven,eight⟩,⟨nine,ten⟩,⟨a1,a2⟩,a3⟩ := a
  refine ⟨one.more le,⟨two.1.more le,two.2⟩,⟨three.more le,by omega,fun q hit => (five q hit).trans_le rows⟩,
    ⟨six.more le,by omega,fun q hit => (eight q hit).trans_le rows⟩,⟨by omega,fun a hit => ?_⟩,
    ⟨by omega,fun a hit => ?_⟩,by omega⟩
  · obtain ⟨p1,p2,p3,p4,p5⟩ := ten a hit
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  · obtain ⟨p1,p2⟩ := a2 a hit
    refine ⟨by omega,?_⟩
    cases kind : a.problem <;> rw [kind] at p2 <;> simp only at p2 ⊢ <;> omega

theorem Noted.move (a : Noted p t z) (under : Under p g) (le : z ≤ e) : Noted g t e :=
  a.grow under.nodes.length_le under.rows.length_le under.patterns.length_le under.count le

theorem Noted.cached (a : Noted p t z) (key : catalog.Key) :
    rewrite.Rewrites.cached t key ⦃ o => ∀ q, o = some q → q.val < p.rows.val.length ⦄ := by
  unfold rewrite.Rewrites.cached
  obtain ⟨o,run,_⟩ := finishes (a.calls.1.find key)
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl (by simp)
  | some i =>
    simp only [fetch,deref_val,bind_ok]
    cases read : t.bundles.val[i.val]? with
    | none => exact returns rfl (by simp)
    | some q =>
      refine returns rfl ?_
      rintro _ ⟨⟩
      exact a.calls.2.2 _ (List.mem_of_getElem? read)

theorem Noted.register (a : Noted p t z) (room : z < Usize.max) (key : catalog.Key)
    {q : graph.Rows} (low : q.val < p.rows.val.length) :
    rewrite.Rewrites.register t key q ⦃ t' => Noted p t' (z+1) ⦄ := by
  unfold rewrite.Rewrites.register
  obtain ⟨⟨_,c⟩,run,few⟩ := finishes (a.calls.1.intern key room)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have size := a.calls.2.1
  obtain ⟨v,push,eq⟩ := RustM2.push t.bundles q (by omega)
  rw [push,bind_ok]
  have up := a.move (.refl p) (Nat.le_succ z)
  refine returns rfl ⟨up.lifted,up.ordinary,up.arranged,⟨few,by
    change v.val.length ≤ _
    simp [eq]; omega,?_⟩,up.applications,up.issues,up.omissions⟩
  intro q' hit
  change q' ∈ v.val at hit
  rw [eq,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact a.calls.2.2 q' hit
  · exact low

/-! ## Shared arguments -/

/-- The rest of a list comes from a stored row or from a walk of its own. -/
theorem suffix_runs (q : Reads h g) (free : ∀ j l, Q j (.Forwarding l)) (built : ∀ j, Q j .Rebuilt)
    (p : State Q b x y m g (i+walk) (r+walk+1) c) (s : Supplied w e) (note : Noted g0 t z)
    (move : Moves m0 g0 m g) (room : z < Usize.max) (low : ps.val < h.patterns.val.length)
    (f : signature.lists.Form) :
    rewrite.Rewrites.suffix t g m w ps f ⦃ o t' z' u w' => Noted z' t' (z+1) ∧
      (o.val < g0.rows.val.length ∨ o.val = g.rows.val.length) ∧ o.val < z'.rows.val.length ∧
      Supplied w' e ∧ State Q b x y u z' i r c ∧ Moves m g u z' ⦄ := by
  unfold rewrite.Rewrites.suffix
  obtain ⟨key,run,_⟩ := Ownership.pair 0#usize f.shared
  dsimp only
  rw [run,bind_ok]
  obtain ⟨o,run,known⟩ := finishes (note.cached key)
  rw [run,bind_ok]
  cases o with
  | some o =>
    have here := known o rfl
    exact returns (x := (o,t,g,m,w)) rfl ⟨note.move move.under (Nat.le_succ z),.inl here,
      here.trans_le move.under.rows.length_le,s,
      p.weaken (by omega) (by omega) le_rfl,.refl m g⟩
  | none =>
    obtain ⟨v,_,_,run⟩ := q.items low
    dsimp only
    rw [run,bind_ok]
    obtain ⟨⟨o,w',z',u⟩,run,at_,sound,state,step,v',read,_⟩ := finishes
      (part_runs q free built p s low f.head (Slice.len (alloc.vec.Vec.deref v)))
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    have here := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨t',run,last⟩ := finishes ((note.move (move.trans step).under le_rfl).register room key
      here)
    rw [run,bind_ok]
    exact returns rfl ⟨last,.inr at_,here,sound,state,step⟩

/-- The entries of one row go to the end of another new row. -/
private theorem merged {one two : graph.Rows} {list : alloc.vec.Vec graph.Node}
    (new : g0.rows.val.length ≤ one.val) (base : b.rows.val.length ≤ one.val)
    (apart : two.val ≠ one.val) : ∀ (k : Nat) (g : graph.Graph) (j : Usize),
    j.val + k = list.val.length → State Q b x y m g i r c → Moves m0 g0 m g →
    g.rows.val[two.val]? = some list →
    (∃ v, g.rows.val[one.val]? = some v ∧ v.val.length + k + r ≤ y) →
    rewrite.Rewrites.composed_loop g one two j ⦃ z => State Q b x y m z i r c ∧ Moves m0 g0 m z ∧
      z.rows.val.length = g.rows.val.length ∧ z.nodes = g.nodes ⦄ := by
  intro k
  induction k with
  | zero =>
    intro g j last p move read _
    rw [rewrite.Rewrites.composed_loop.eq_def]
    unfold graph.Graph.bundle_items
    simp only [fetch,deref_val,read,bind_ok]
    rw [List.getElem?_eq_none (by omega)]
    exact returns rfl ⟨p,move,rfl,rfl⟩
  | succ k ih =>
    intro g j last p move read ⟨v,at_,room⟩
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
    obtain ⟨z',run,a,b',count,same⟩ := finishes (ih z (core.num.Usize.saturating_add j 1#usize)
      (by omega) state step (longer.other _ _ apart read) ⟨w,here,by omega⟩)
    exact returns run ⟨a,b',count.trans longer.count,same.trans longer.nodes⟩

/-- A list that is split into its own part and a shared rest. -/
theorem composed_runs (q : Reads h g) (free : ∀ j l, Q j (.Forwarding l))
    (built : ∀ j, Q j .Rebuilt) (p : State Q b x y m g (i+walk+walk) (r+walk+walk+1+walk+1) c)
    (s : Supplied w e) (note : Noted g t z) (room : z < Usize.max)
    (low : ps.val < h.patterns.val.length) (f : signature.lists.Form) :
    rewrite.Rewrites.composed t g m w ps f ⦃ o t' z' u _w => Noted z' t' (z+1) ∧
      o.val < z'.rows.val.length ∧ State Q b x y u z' i r c ∧ Moves m g u z' ⦄ := by
  have before := p.under.rows.length_le
  unfold rewrite.Rewrites.composed
  obtain ⟨⟨one,w1,g1,m1⟩,run,at_,sound,state,step,v,read,few⟩ := finishes
    (part_runs q free built p s low 0#usize f.head)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨two,t1,g2,m2,w2⟩,run,note1,place,inside,_,state,next⟩ := finishes
    (suffix_runs (q.move step) free built state sound note step room low f)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have here := (List.getElem?_eq_some_iff.mp read).choose
  have apart : two.val ≠ one.val := by omega
  have again := next.under.row read
  have list := List.getElem?_eq_getElem inside
  have wide := state.left.wide _ (List.getElem_mem inside)
  obtain ⟨g3,run,last,moves,count,same⟩ := finishes (merged (m0 := m) (g0 := g) (r := r)
    (at_.symm.le) (by omega) apart _ g2 0#usize (by simp; rfl) (state.weaken le_rfl (by omega) le_rfl)
    (step.trans next) list ⟨v,again,by omega⟩)
  rw [run,bind_ok]
  have here' : one.val < g3.rows.val.length := by
    rw [count]
    exact (List.getElem?_eq_some_iff.mp again).choose
  have through := step.trans next
  exact returns rfl ⟨note1.grow (by rw [same]) count.ge (by rw [moves.patterns,through.patterns])
    (by rw [moves.bodies,through.bodies]) le_rfl,here',last,moves⟩

/-! ## Keys -/

/-- The naming expressions of a map are loaded ones. -/
structure Titled (m : overlay.Map) (g : graph.Graph) : Prop where
  aligned : Aligned m.named
  written : ∀ n ∈ m.named.entries.val, Written g n

theorem Titled.move (a : Titled m g) (move : Moves m g u k) : Titled u k :=
  ⟨by rw [move.named]; exact a.aligned,by
    rw [move.named]
    exact fun n hit => move.under.written (a.written n hit)⟩

theorem entry_mem {α : Type} {t : scope.Index α} {i j : Usize} {a : α} (hit : Entry t i j a) :
    a ∈ t.entries.val := by
  obtain ⟨_,_,_,_,_,read⟩ := hit
  exact List.mem_of_getElem? read

private theorem view_loop : ∀ d (t : graph.Term) (key : catalog.Key), d ≤ 1024 →
    (∀ m k x o c, t = .Dot m k x o c → Tall g d m) → key.symbols.val.length + 2 * d + 3 ≤ Usize.max →
    overlay.Map.view_key_loop (some t) g key ⦃ k => k.symbols.val.length ≤
      key.symbols.val.length + 2 * d + 2 ⦄ := by
  have done : ∀ (key : catalog.Key) j, key.symbols.val.length ≤ j →
      overlay.Map.view_key_loop none g key ⦃ k => k.symbols.val.length ≤ j ⦄ := by
    intro key j le
    rw [overlay.Map.view_key_loop.eq_def]
    exact returns rfl le
  intro d
  induction d with
  | zero =>
    intro t key _ dot room
    rw [overlay.Map.view_key_loop.eq_def]
    cases t <;> dsimp only
    case Read a =>
      obtain ⟨v,push,one⟩ := RustM2.push key.symbols 1#usize (by omega)
      obtain ⟨w,push',two⟩ := RustM2.push v a (by simp [one]; omega)
      rw [push,bind_ok,push',bind_ok]
      exact done _ _ (by simp [two,one])
    case Dot m k x o c => cases dot m k x o c rfl
    all_goals exact done _ _ (by omega)
  | succ d ih =>
    intro t key le dot room
    rw [overlay.Map.view_key_loop.eq_def]
    cases t <;> dsimp only
    case Read a =>
      obtain ⟨v,push,one⟩ := RustM2.push key.symbols 1#usize (by omega)
      obtain ⟨w,push',two⟩ := RustM2.push v a (by simp [one]; omega)
      rw [push,bind_ok,push',bind_ok]
      exact done _ _ (by simp [two,one])
    case Dot m k x o c =>
      cases o with
      | some _ => exact done _ _ (by omega)
      | none =>
        obtain ⟨v,push,one⟩ := RustM2.push key.symbols 1#usize (by omega)
        obtain ⟨w,push',two⟩ := RustM2.push v k (by simp [one]; omega)
        dsimp only
        rw [push,bind_ok,push',bind_ok]
        obtain ⟨a,run,tall⟩ := finishes (plain_tall (by omega) (dot m k x none c rfl))
        rw [run,bind_ok]
        cases tall with
        | @intro _ _ e read grace dot' _ _ _ =>
          rw [(Admit.expr_iff ..).mpr read,bind_ok]
          have size : w.val.length = key.symbols.val.length + 2 := by simp [two,one]
          obtain ⟨z,run,fact⟩ := finishes (ih e.term {key with symbols := w} (by omega) dot' (by
            change w.val.length + 2 * d + 3 ≤ _
            omega))
          refine returns run ?_
          change z.symbols.val.length ≤ w.val.length + 2 * d + 2 at fact
          omega
    all_goals exact done _ _ (by omega)

theorem Titled.view_key (a : Titled m g) (n : graph.Node) (key : catalog.Key)
    (room : key.symbols.val.length + 2060 ≤ Usize.max) :
    overlay.Map.view_key m g n key ⦃ k => k.symbols.val.length ≤ key.symbols.val.length + 2060 ⦄ := by
  unfold overlay.Map.view_key overlay.Map.naming
  obtain ⟨o,run,known⟩ := finishes (index_runs a.aligned n 0#usize)
  rw [run,bind_ok]
  have last : ∀ (k : catalog.Key), k.symbols.val.length ≤ key.symbols.val.length + 2059 →
      (do
        let v ← alloc.vec.Vec.push k.symbols 0#usize
        Result.ok {k with symbols := v}) ⦃ k => k.symbols.val.length ≤
          key.symbols.val.length + 2060 ⦄ := by
    intro k le
    obtain ⟨v,push,one⟩ := RustM2.push k.symbols 0#usize (by omega)
    rw [push,bind_ok]
    refine returns rfl ?_
    change v.val.length ≤ _
    simp [one]
    omega
  cases o with
  | none =>
    simp only [bind_ok]
    rw [show overlay.Map.view_key_loop none g key = .ok key by
      rw [overlay.Map.view_key_loop.eq_def],bind_ok]
    exact last key (by omega)
  | some i =>
    dsimp only
    obtain ⟨r,run,tall⟩ := finishes (plain_runs (a.written i (entry_mem (known i rfl))))
    rw [run,bind_ok]
    cases tall with
    | @intro _ _ e read grace dot _ _ _ =>
      rw [(Admit.expr_iff ..).mpr read]
      simp only [bind_ok]
      obtain ⟨k,run,le⟩ := finishes (view_loop 1023 e.term key (by omega) dot (by omega))
      rw [run,bind_ok]
      exact last k (by omega)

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

/-! ## The selection -/

theorem key_runs (q : Elected h s) {id : graph.Instance} (low : id.val < h.bodies.val.length) :
    signature.System.key s.system id ⦃ _o => True ⦄ := by
  unfold signature.System.key signature.System.signature
  have read := List.getElem?_eq_getElem (q.signatures ▸ low : id.val < s.system.signatures.val.length)
  simp only [fetch,deref_val,read,bind_ok]
  split
  · split <;> exact returns rfl trivial
  · exact returns rfl trivial
  · exact returns rfl trivial

theorem usage_runs (q : Elected h s) (low : n.val < h.nodes.val.length) :
    signature.System.usage s.system n ⦃ o => o ∈ s.system.uses.val ⦄ := by
  unfold signature.System.usage
  have read := List.getElem?_eq_getElem (q.uses ▸ low : n.val < s.system.uses.val.length)
  simp only [fetch,deref_val,read,bind_ok]
  exact returns rfl (List.getElem_mem _)

theorem answer_runs (k : signature.Key) :
    signature.Selection.answer s k ⦃ o => ∀ a, o = some a → some a ∈ s.answers.val ⦄ := by
  unfold signature.Selection.answer
  simp only [fetch,deref_val,bind_ok]
  cases read : s.answers.val[k.val]? with
  | none => exact returns rfl (by simp)
  | some a =>
    refine returns rfl ?_
    rintro a rfl
    exact List.mem_of_getElem? read

theorem value_runs (role : signature.Role) : signature.Selection.value s role ⦃ _o => True ⦄ := by
  unfold signature.Selection.value
  cases role with
  | Callable => exact returns rfl trivial
  | Value => exact returns rfl trivial
  | Guarded k =>
    obtain ⟨o,run,_⟩ := finishes (answer_runs (s := s) k)
    dsimp only
    rw [run,bind_ok]
    cases o with
    | none => exact returns rfl trivial
    | some a => dsimp only; split <;> exact returns rfl trivial

theorem uniform_runs (q : Elected h s) {d : signature.seal.Demand}
    (low : d.callee.val < h.bodies.val.length) :
    signature.Selection.uniform s d ⦃ _o => True ⦄ := by
  unfold signature.Selection.uniform signature.System.current
  obtain ⟨o,run,_⟩ := finishes (key_runs q low)
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl trivial
  | some k =>
    simp only [bind_ok]
    split
    · exact returns rfl trivial
    · simp only [fetch,deref_val,bind_ok]
      split
      · exact returns rfl trivial
      · split
        · exact returns rfl trivial
        · split <;> exact returns rfl trivial

theorem divided_runs (q : Elected h s) (key : catalog.Key) :
    signature.bundles.Selection.divided s key ⦃ _o => True ⦄ := by
  unfold signature.bundles.Selection.divided catalog.Table.get
  obtain ⟨o,run,_⟩ := RustM3.Names.find q.bundles.1 key
  rw [run,bind_ok]
  cases o with
  | none => simp only [bind_ok]; exact returns rfl trivial
  | some i =>
    simp only [fetch,deref_val,bind_ok]
    split
    · exact returns rfl trivial
    · split <;> exact returns rfl trivial

theorem composed_form (q : Elected h s) (ps : graph.Patterns) :
    signature.bundles.Selection.composed s ps ⦃ _o => True ⦄ := by
  unfold signature.bundles.Selection.composed
  obtain ⟨o,run,_⟩ := finishes (index_runs q.forms ps 0#usize)
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl trivial
  | some f => dsimp only; split <;> exact returns rfl trivial

/-- The arguments of one demand, shared with equal ones. -/
theorem shared_runs (q : Reads h g) (choose : Elected h s) (free : ∀ j l, Q j (.Forwarding l))
    (built : ∀ j, Q j .Rebuilt) (p : State Q b x y m g (i+walk+walk) (r+walk+walk+1+walk+1) c)
    (sound : Supplied w e) (few : e + 4096 ≤ Usize.max) (note : Noted g t z) (room : z + 1 < Usize.max)
    (titled : Titled m g) {owner : graph.Instance} (own : owner.val < h.bodies.val.length)
    {d : signature.seal.Demand} (callee : d.callee.val < h.bodies.val.length)
    (low : d.patterns.val < h.patterns.val.length) :
    rewrite.Rewrites.share t g m w s owner d ⦃ o t' z' u => Noted z' t' (z+2) ∧
      o.val < z'.rows.val.length ∧ State Q b x y u z' i r c ∧ Moves m g u z' ⦄ := by
  unfold rewrite.Rewrites.share
  obtain ⟨key,run,one,_⟩ := Ownership.pair 0#usize d.patterns
  dsimp only
  rw [run,bind_ok]
  obtain ⟨o,run,_⟩ := finishes (key_runs choose own)
  rw [run,bind_ok]
  refine via (fun k : catalog.Key => k.symbols.val.length ≤ 3) ?_ fun key1 size => ?_
  · split
    · obtain ⟨key2,run,two,_⟩ := Ownership.pair 1#usize owner
      rw [run,bind_ok]
      obtain ⟨v,push,eq⟩ := RustM2.push key2.symbols d.patterns (by simp [two]; have := RustM2.room; omega)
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
  obtain ⟨o,run,known⟩ := finishes (note.cached key3)
  rw [run,bind_ok]
  cases o with
  | some o => exact returns rfl ⟨note.move (.refl g) (by omega),known o rfl,
      p.weaken (by omega) (by omega) le_rfl,.refl m g⟩
  | none =>
    dsimp only
    obtain ⟨split,run,_⟩ := finishes (divided_runs choose key3)
    rw [run,bind_ok]
    have plain : (do
        let (args1,_,arena2,map2) ← rewrite.Builder.build w g m d.patterns
        Result.ok (t,arena2,map2,args1)) ⦃ t' z' u o => Noted z' t' (z+1) ∧
          o.val < z'.rows.val.length ∧ State Q b x y u z' i r c ∧ Moves m g u z' ⦄ := by
      obtain ⟨⟨o,w',z',u⟩,run,low,state,move⟩ := finishes (build_runs (i := i) (r := r) q free built
        (p.weaken (by omega) (by omega) le_rfl) sound low)
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact returns rfl ⟨note.move move.under (Nat.le_succ z),low,state,move⟩
    refine via (fun a : rewrite.Rewrites × graph.Graph × overlay.Map × graph.Rows =>
      Noted a.2.1 a.1 (z+1) ∧ a.2.2.2.val < a.2.1.rows.val.length ∧
        State Q b x y a.2.2.1 a.2.1 i r c ∧ Moves m g a.2.2.1 a.2.1) ?_ ?_
    · cases split
      · simp only [Bool.false_eq_true,↓reduceIte]
        exact plain
      · simp only [↓reduceIte]
        obtain ⟨form,run,_⟩ := finishes (composed_form choose d.patterns)
        rw [run,bind_ok]
        cases form with
        | none => exact plain
        | some f =>
          obtain ⟨⟨o,t',z',u,w'⟩,run,note',here,state,move⟩ := finishes
            (composed_runs q free built p sound note (by omega) low f)
          dsimp only
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          exact returns rfl ⟨note',here,state,move⟩
    rintro ⟨t',z',u,o⟩ ⟨note',here,state,move⟩
    simp only [uncurry_apply_pair] at *
    obtain ⟨t2,run,last⟩ := finishes (note'.register room key3 here)
    rw [run,bind_ok]
    exact returns rfl ⟨last,here,state,move⟩

theorem Noted.arrange (a : Noted p t z) (room : z < Usize.max) (key : catalog.Key)
    {q : graph.Rows} (low : q.val < p.rows.val.length) :
    ∃ l, catalog.Table.insert t.arranged key q = .ok l ∧ Noted p {t with arranged := l} (z+1) := by
  unfold catalog.Table.insert
  obtain ⟨⟨⟨_,new⟩,d⟩,run,few⟩ := finishes (a.arranged.1.intern key room)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have up := a.move (.refl p) (Nat.le_succ z)
  have size := a.arranged.2.1
  cases new
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨_,rfl,up.lifted,up.ordinary,⟨few,size.trans (Nat.le_succ z),a.arranged.2.2⟩,up.calls,
      up.applications,up.issues,up.omissions⟩
  · simp only [↓reduceIte]
    obtain ⟨v,push,eq⟩ := RustM2.push t.arranged.values q (by omega)
    rw [push,bind_ok]
    refine ⟨_,rfl,up.lifted,up.ordinary,⟨few,by
      change v.val.length ≤ _
      simp [eq]; omega,?_⟩,up.calls,up.applications,
      up.issues,up.omissions⟩
    intro q' hit
    rw [eq,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact a.arranged.2.2 q' hit
    · exact low

end RustM4.Configured.SourceScheduledRewriting

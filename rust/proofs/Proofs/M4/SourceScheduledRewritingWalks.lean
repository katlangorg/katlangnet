import Proofs.M4.SourceScheduledRewritingTables

/-! The walks of a forwarded call. Every pattern list is finite, so each walk
ends, and it stores at most one name or one omission for a pattern. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly)
open Patterns (Expansion Contents child Ready)

variable {b g h k g0 p : graph.Graph} {m u v m0 : overlay.Map} {n : graph.Node}
  {x y i r c j d z e : Nat} {t : rewrite.Rewrites} {w : rewrite.Builder} {ps : graph.Patterns}
  {s : signature.Selection} {sc : scope.Scopes} {used : graph.Instance → Prop}
  {id : graph.Instance} {a : graph.Pattern}

/-- What a rewrite looks up in the scopes. -/
structure Reaches (h : graph.Graph) (sc : scope.Scopes) (used : graph.Instance → Prop) : Prop where
  levels : sc.levels.val.length = h.bodies.val.length
  binding : ∀ i : graph.Instance, i.val < h.bodies.val.length → ∀ n,
    scope.Scopes.binding sc i n ⦃ _o => True ⦄
  select : ∀ i : graph.Instance, i.val < h.bodies.val.length → ∀ n,
    scope.Scopes.select sc i n .Lexical ⦃ _o => True ⦄
  parents : ∀ l ∈ sc.levels.val, ∀ i, l.parent = some i → i.val < h.bodies.val.length
  places : ∀ n, scope.Scopes.position sc n ⦃ _o => True ⦄
  signed : ∀ i : graph.Instance, used i → ∀ l, sc.levels.val[i.val]? = some l →
    l.signature.val < h.patterns.val.length

theorem Reaches.level (q : Reaches h sc used) (low : id.val < h.bodies.val.length) :
    ∃ l, sc.levels.val[id.val]? = some l ∧ scope.Scopes.level sc id = .ok l :=
  ⟨_,List.getElem?_eq_getElem (q.levels ▸ low),
    (SourceScheduledTables.level_iff _).mpr (List.getElem?_eq_getElem (q.levels ▸ low))⟩

theorem spend_ends (m : budget.Meter) (k : Usize) : ∃ b t, budget.Meter.spend m k = .ok (b,t) := by
  obtain ⟨b,t,run,_⟩ := SourceScheduledProcess.spend m k
  exact ⟨b,t,run⟩

theorem allocate_ends (m : budget.Meter) (k : Usize) :
    ∃ b t, budget.Meter.allocate m k = .ok (b,t) := by
  unfold budget.Meter.allocate budget.Meter.stop
  simp only [lift,bind_ok]
  split
  · split <;> simp only [bind_ok] <;> exact ⟨_,_,rfl⟩
  · rw [bind_ok]
    exact ⟨_,_,rfl⟩

/-! ## Finite lists -/

theorem expansion_all {xs ys} (e : Expansion g xs ys) : ∀ p ∈ ys, ∀ id, child p = some id →
    id.val < g.patterns.val.length := by
  induction e with
  | empty => intro p hit; cases hit
  | @node p ps children below rest kid _ _ one two =>
    intro a hit id eq
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold Contents at kid
      rw [eq] at kid
      obtain ⟨v,read,_⟩ := kid
      exact (List.getElem?_eq_some_iff.mp read).choose
    · rcases List.mem_append.mp hit with hit | hit
      · exact one a hit id eq
      · exact two a hit id eq

theorem expansion_mem {xs ys} (e : Expansion g xs ys) : ∀ p ∈ xs, p ∈ ys := by
  induction e with
  | empty => intro p hit; cases hit
  | node _ _ _ _ two =>
    intro a hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (two a hit))

theorem expansion_long {xs ys} (e : Expansion g xs ys) : xs.length ≤ ys.length := by
  induction e with
  | empty => simp
  | node _ _ _ _ two => simp only [List.length_cons,List.length_append]; omega

/-- The list inside a pattern is stored. -/
def Kid (h : graph.Graph) (p : graph.Pattern) : Prop :=
  ∀ id, child p = some id → id.val < h.patterns.val.length

theorem Readable.kids (q : Readable h) {v} (mem : v ∈ h.patterns.val) : ∀ p ∈ v.val, Kid h p := by
  obtain ⟨ys,full,_⟩ := q.finite v mem
  exact fun p hit id eq => expansion_all full p (expansion_mem full p hit) id eq

theorem Readable.short (q : Readable h) {v} (mem : v ∈ h.patterns.val) : v.val.length ≤ 268435456 := by
  obtain ⟨ys,full,few⟩ := q.finite v mem
  exact (expansion_long full).trans few

/-- A walk through one list. -/
theorem Reads.walk (q : Reads h g) (low : ps.val < h.patterns.val.length) :
    ∃ ys c, ys.length ≤ 268435456 ∧ walk.PatternWalk.start ps = .ok c ∧ Ready g c ys ∧
      ∀ p ∈ ys, Kid h p := by
  obtain ⟨v,read,mem,_⟩ := q.items low
  obtain ⟨ys,full,few⟩ := q.lists.finite v mem
  obtain ⟨c,run,ready⟩ := Patterns.start (g := g) (by rw [q.patterns]; exact read)
    (expansion_same q.patterns full)
  exact ⟨ys,c,few,run,ready,expansion_all full⟩

/-! ## Builders -/

theorem Supplied.more (a : Supplied w e) (le : e ≤ d) : Supplied w d :=
  ⟨a.source,a.ordinary,a.work,a.entries.trans le,a.names.trans le,a.symbols.trans le⟩

theorem Supplied.new (own : Bool) : rewrite.Builder.new own ⦃ w => Supplied w 0 ⦄ := by
  unfold rewrite.Builder.new catalog.Key.new
  obtain ⟨i,run,few⟩ := finishes (Short.new rewrite.Source)
  obtain ⟨i1,run1,few1⟩ := finishes (Short.new Unit)
  obtain ⟨q,start,stack⟩ := Stack.fresh rewrite.Step
  simp only [bind_ok]
  rw [run,bind_ok,run1,bind_ok,start,bind_ok]
  exact returns rfl ⟨few.aligned,few1.aligned,stack,few.size,few1.size,by simp⟩

/-- A name goes into the key only the first time. -/
theorem supply_runs (a : Supplied w e) (room : e < Usize.max) (b : graph.Capture)
    (src : rewrite.Source) (slot : Usize) :
    rewrite.forward.Builder.supply w b src slot ⦃ w' => Supplied w' (e+1) ⦄ := by
  unfold rewrite.forward.Builder.supply
  obtain ⟨⟨f,i⟩,run,few,_⟩ := finishes ((Short.mk a.source a.entries).insert b.name slot src room)
  dsimp only
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have plain : Supplied {w with source := i} (e+1) :=
    ⟨few.aligned,a.ordinary,a.work,few.size,a.names.trans (Nat.le_succ e),
      a.symbols.trans (Nat.le_succ e)⟩
  refine via (fun _ => True) (by cases b.mode <;> exact returns rfl trivial) fun c _ => ?_
  split
  · refine via (fun _ => True) (by cases src.mode <;> exact returns rfl trivial) fun d _ => ?_
    split
    · exact returns rfl plain
    · obtain ⟨⟨f2,i2⟩,run,few2,_⟩ := finishes ((Short.mk a.ordinary a.names).insert b.name 0#usize ()
        room)
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      split
      · have := a.symbols
        obtain ⟨v,push,eq⟩ := RustM2.push w.key.symbols b.name (by omega)
        rw [push,bind_ok]
        exact returns rfl ⟨few.aligned,few2.aligned,a.work,few.size,few2.size,by
          change v.val.length ≤ _
          simp [eq]
          omega⟩
      · exact returns rfl ⟨few.aligned,few2.aligned,a.work,few.size,few2.size,
          a.symbols.trans (Nat.le_succ e)⟩
  · exact returns rfl plain

theorem binding_ends (a : Noted p t z) (q : Reaches h sc used) (low : id.val < h.bodies.val.length)
    (n : graph.Name) : rewrite.Rewrites.binding t sc id n ⦃ _o => True ⦄ := by
  unfold rewrite.Rewrites.binding
  obtain ⟨o,run,_⟩ := finishes (a.lifted.get id n)
  rw [run,bind_ok]
  cases o with
  | some x => exact returns rfl trivial
  | none =>
    obtain ⟨o,run,_⟩ := finishes (q.select id low n)
    dsimp only
    rw [run,bind_ok]
    cases o with
    | none => exact returns rfl trivial
    | some d => cases d <;> exact returns rfl trivial

private theorem sources_loop (note : Noted p t z) (q : Reaches h sc used)
    (low : id.val < h.bodies.val.length) {L : Nat} (fit : L ≤ Usize.max) :
    ∀ (ys : List graph.Pattern) (c : walk.PatternWalk) (w : rewrite.Builder) (m : budget.Meter)
      (e : Nat), Ready g c ys → Supplied w e → e + ys.length ≤ L →
      rewrite.forward.Rewrites.sources_loop g t sc id m w c ⦃ o _m => ∀ w', o = some w' →
        Supplied w' L ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro c w m e ready sound room
    obtain ⟨d,get,_⟩ := Patterns.advance ready
    rw [rewrite.forward.Rewrites.sources_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_nil]
    split
    · exact returns rfl (by simp)
    · refine returns rfl ?_
      rintro _ ⟨⟩
      exact sound.more (by simpa using room)
  | cons a ys ih =>
    intro c w m e ready sound room
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    simp only [List.length_cons] at room
    rw [rewrite.forward.Rewrites.sources_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons,List.tail_cons] at next ⊢
    obtain ⟨b,m1,run⟩ := spend_ends m 1#usize
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    have skip := ih d w m1 e next sound (by omega)
    split
    · cases kind : a.kind with
      | Bind b1 =>
        dsimp only
        obtain ⟨o,run,_⟩ := finishes (binding_ends note q low b1.name)
        rw [run,bind_ok]
        cases o with
        | none => exact returns rfl (by simp)
        | some src =>
          dsimp only
          obtain ⟨w1,run,good⟩ := finishes (supply_runs sound (by omega) b1 src 0#usize)
          rw [run,bind_ok]
          exact ih d w1 m1 (e+1) next good (by omega)
      | _ => exact skip
    · exact skip

theorem sources_runs (note : Noted p t z) (q : Reaches h sc used) (lists : Reads h g)
    (low : id.val < h.bodies.val.length) {d : signature.seal.Demand}
    (inside : d.patterns.val < h.patterns.val.length) (m : budget.Meter)
    (fit : 268435456 ≤ Usize.max) :
    rewrite.forward.Rewrites.sources t g sc id d m ⦃ o _m => ∀ w', o = some w' →
      Supplied w' 268435456 ⦄ := by
  unfold rewrite.forward.Rewrites.sources
  obtain ⟨w,run,sound⟩ := finishes (Supplied.new false)
  obtain ⟨ys,c,few,start,ready,_⟩ := lists.walk inside
  rw [run,bind_ok,start,bind_ok]
  exact sources_loop note q low fit ys c w m 0 ready sound (by omega)

theorem children_is (p : graph.Pattern) : rewrite.forward.children p = .ok (child p) := by
  unfold rewrite.forward.children child
  cases p.kind <;> rfl

private theorem any_loop (note : Noted p t z) (q : Reaches h sc used)
    (low : id.val < h.bodies.val.length) : ∀ (ys : List graph.Pattern) (c : walk.PatternWalk)
      (found : Bool), Ready g c ys →
      rewrite.forward.Rewrites.any_bound_loop g t sc id found c ⦃ _o => True ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro c found ready
    obtain ⟨d,get,_⟩ := Patterns.advance ready
    rw [rewrite.forward.Rewrites.any_bound_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_nil]
    exact returns rfl trivial
  | cons a ys ih =>
    intro c found ready
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    rw [rewrite.forward.Rewrites.any_bound_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons,List.tail_cons] at next ⊢
    cases kind : a.kind with
    | Bind b1 =>
      dsimp only
      obtain ⟨o,run,_⟩ := finishes (binding_ends note q low b1.name)
      rw [run,bind_ok]
      split
      · exact ih d true next
      · exact ih d found next
    | _ => exact ih d found next

theorem any_runs (note : Noted p t z) (q : Reaches h sc used) (lists : Reads h g)
    (low : id.val < h.bodies.val.length) (kid : Kid h a) :
    rewrite.forward.Rewrites.any_bound t g sc id a ⦃ _o => True ⦄ := by
  unfold rewrite.forward.Rewrites.any_bound
  rw [children_is,bind_ok]
  cases inner : child a with
  | none => exact returns rfl trivial
  | some items =>
    obtain ⟨ys,c,_,start,ready,_⟩ := lists.walk (kid items inner)
    dsimp only
    rw [start,bind_ok]
    exact any_loop note q low ys c false ready

private theorem group_key (lists : Reads h g) {items : graph.Patterns}
    (low : items.val < h.patterns.val.length) (key : catalog.Key) (tag : Usize)
    (room : key.symbols.val.length + 2 ≤ Usize.max) :
    rewrite.forward.group g key tag items ⦃ o k => o = items ∧ k.symbols.val.length ≤
      key.symbols.val.length + 2 ⦄ := by
  unfold rewrite.forward.group
  obtain ⟨v,push,eq⟩ := RustM2.push key.symbols tag (by omega)
  obtain ⟨w,_,_,run⟩ := lists.items low
  rw [push,bind_ok,run,bind_ok]
  obtain ⟨v1,push,eq1⟩ := RustM2.push v (Slice.len (alloc.vec.Vec.deref w)) (by simp [eq]; omega)
  dsimp only
  rw [push,bind_ok]
  exact returns rfl ⟨rfl,by change v1.val.length ≤ _; simp [eq1,eq]⟩

theorem encode_runs (lists : Reads h g) (kid : Kid h a) (key : catalog.Key)
    (room : key.symbols.val.length + 2 ≤ Usize.max) :
    rewrite.forward.encode g a key ⦃ o k => o = child a ∧ k.symbols.val.length ≤
      key.symbols.val.length + 2 ⦄ := by
  have two : ∀ i j : Usize, (do
      let v ← alloc.vec.Vec.push key.symbols i
      let v1 ← alloc.vec.Vec.push v j
      Result.ok ((none : Option graph.Patterns),{key with symbols := v1})) ⦃ o k => o = none ∧
        k.symbols.val.length ≤ key.symbols.val.length + 2 ⦄ := by
    intro i j
    obtain ⟨v,push,eq⟩ := RustM2.push key.symbols i (by omega)
    rw [push,bind_ok]
    obtain ⟨v1,push,eq1⟩ := RustM2.push v j (by simp [eq]; omega)
    rw [push,bind_ok]
    exact returns rfl ⟨rfl,by change v1.val.length ≤ _; simp [eq1,eq]⟩
  have one : (do
      let v ← alloc.vec.Vec.push key.symbols 6#usize
      Result.ok ((none : Option graph.Patterns),{key with symbols := v})) ⦃ o k => o = none ∧
        k.symbols.val.length ≤ key.symbols.val.length + 2 ⦄ := by
    obtain ⟨v,push,eq⟩ := RustM2.push key.symbols 6#usize (by omega)
    rw [push,bind_ok]
    exact returns rfl ⟨rfl,by change v.val.length ≤ _; simp [eq]⟩
  have deep : ∀ (tag : Usize) (items : graph.Patterns), child a = some items → (do
      let (p1,key1) ← rewrite.forward.group g key tag items
      Result.ok (some p1,key1)) ⦃ o k => o = some items ∧ k.symbols.val.length ≤
        key.symbols.val.length + 2 ⦄ := by
    intro tag items inner
    obtain ⟨⟨o,k⟩,run,rfl,le⟩ := finishes (group_key lists (kid items inner) key tag room)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    exact returns rfl ⟨rfl,le⟩
  unfold rewrite.forward.encode
  cases kind : a.kind with
  | Bind b =>
    have none_ : child a = none := by simp [child,kind]
    rw [none_]
    dsimp only
    cases b.mode <;> exact two _ _
  | Sequence l =>
    have some_ : child a = some l := by simp [child,kind]
    rw [some_]
    exact deep _ l some_
  | List l =>
    have some_ : child a = some l := by simp [child,kind]
    rw [some_]
    exact deep _ l some_
  | Unpack l =>
    have some_ : child a = some l := by simp [child,kind]
    rw [some_]
    exact deep _ l some_
  | Number _ | Text _ | Boolean _ =>
    have none_ : child a = none := by simp [child,kind]
    rw [none_]
    exact one

private theorem describe_loop (lists : Reads h g) : ∀ (ys : List graph.Pattern)
    (c : walk.PatternWalk) (key : catalog.Key), Ready g c ys → (∀ p ∈ ys, Kid h p) →
    key.symbols.val.length + 2 * ys.length ≤ Usize.max →
    rewrite.forward.describe_loop g key c ⦃ _k => True ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro c key ready _ _
    obtain ⟨d,get,_⟩ := Patterns.advance ready
    rw [rewrite.forward.describe_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_nil]
    exact returns rfl trivial
  | cons a ys ih =>
    intro c key ready kids room
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    simp only [List.length_cons] at room
    rw [rewrite.forward.describe_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons,List.tail_cons] at next ⊢
    obtain ⟨⟨o,k⟩,run,_,le⟩ := finishes (encode_runs lists (kids a List.mem_cons_self) key (by omega))
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    exact ih d k next (fun p hit => kids p (List.mem_cons_of_mem _ hit)) (by omega)

theorem describe_runs (lists : Reads h g) (kid : Kid h a) (fit : 536870914 ≤ Usize.max) :
    rewrite.forward.describe g a ⦃ _k => True ⦄ := by
  unfold rewrite.forward.describe catalog.Key.new
  simp only [bind_ok]
  obtain ⟨⟨o,k⟩,run,rfl,le⟩ := finishes (encode_runs lists kid
    ⟨alloc.vec.Vec.new Usize,alloc.vec.Vec.new _⟩ (by simp; omega))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  cases inner : child a with
  | none => exact returns rfl trivial
  | some items =>
    obtain ⟨ys,c,few,start,ready,kids⟩ := lists.walk (kid items inner)
    dsimp only
    rw [start,bind_ok]
    refine describe_loop lists ys c k ready kids ?_
    simp at le
    omega

private theorem group_loop {L : Nat} (fit : L ≤ Usize.max) : ∀ (ys : List graph.Pattern)
    (c : walk.PatternWalk) (w : rewrite.Builder) (e : Nat), Ready g c ys → Supplied w e →
    e + ys.length ≤ L → rewrite.forward.Builder.group_loop g w id c ⦃ w' => Supplied w' L ⦄ := by
  intro ys
  induction ys with
  | nil =>
    intro c w e ready sound room
    obtain ⟨d,get,_⟩ := Patterns.advance ready
    rw [rewrite.forward.Builder.group_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_nil]
    exact returns rfl (sound.more (by simpa using room))
  | cons a ys ih =>
    intro c w e ready sound room
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    simp only [List.length_cons] at room
    rw [rewrite.forward.Builder.group_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons,List.tail_cons] at next ⊢
    cases kind : a.kind with
    | Bind b1 =>
      dsimp only
      obtain ⟨w1,run,good⟩ := finishes (supply_runs sound (by omega) b1 ⟨id,b1.mode⟩ 1#usize)
      rw [run,bind_ok]
      exact ih d w1 (e+1) next good (by omega)
    | _ => exact ih d w e next sound (by omega)

theorem group_runs (lists : Reads h g) (low : ps.val < h.patterns.val.length) (sound : Supplied w e)
    (fit : e + 268435456 ≤ Usize.max) :
    rewrite.forward.Builder.group w g id ps ⦃ w' => Supplied w' (e + 268435456) ⦄ := by
  unfold rewrite.forward.Builder.group
  obtain ⟨ys,c,few,start,ready,_⟩ := lists.walk low
  rw [start,bind_ok]
  exact group_loop fit ys c w e ready sound (by omega)

end RustM4.Configured.SourceScheduledRewriting

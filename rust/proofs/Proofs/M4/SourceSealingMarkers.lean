import Proofs.M4.SourceSealingPlans
import Proofs.M4.SourceSealingPotential

/-! The marking of positions returns. It goes through the kept nodes of every body and through the
arguments of every call, and at most one argument waits. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceChoosing SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {r : signature.roles.References} {R : graph.Node → Prop} {W : graph.Instance → Nat}
  {c d : signature.Selection} {n b : Nat}

theorem Flagged.good (h : Flagged c d) (good : Good g c) : Good g d := by
  have same := h.2
  rw [h.1]
  refine uses_good good (by simpa using congrArg List.length same) ?_
  intro u mem i eq
  have hit : {u with spread_requires_call := false} ∈ d.system.uses.val.map
      (fun u => ({u with spread_requires_call := false} : signature.Use)) := List.mem_map_of_mem mem
  rw [same] at hit
  obtain ⟨z,old,equal⟩ := List.mem_map.mp hit
  exact good.system.callees z old i ((congrArg signature.Use.callee equal).trans eq)

theorem Flagged.neat (h : Flagged c d) (neat : ∀ x ∈ c.system.uses.val, Neat g x) :
    ∀ x ∈ d.system.uses.val, Neat g x := by
  intro u mem
  have hit : {u with spread_requires_call := false} ∈ d.system.uses.val.map
      (fun u => ({u with spread_requires_call := false} : signature.Use)) := List.mem_map_of_mem mem
  rw [h.2] at hit
  obtain ⟨z,old,equal⟩ := List.mem_map.mp hit
  have marker := congrArg signature.Use.marker equal
  have demand := congrArg signature.Use.demand equal
  dsimp only at marker demand
  obtain ⟨one,two⟩ := neat z old
  exact ⟨fun i eq => one i (marker.trans eq),fun q eq => two q (demand.trans eq)⟩

/-- The arguments of one call, and the receiver that stands before them. -/
private def Supplied (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop)
    (x : signature.roles.markers.Supply) : Prop :=
  (∃ v, g.rows.val[x.args.val]? = some v ∧ ∀ m ∈ v.val, Kept g t R m) ∧ ∀ m, x.receiver = some m → Kept g t R m

private theorem Trees.all {k : Nat} {ns : List graph.Node} (h : Trees g t R k ns) : ∀ m ∈ ns, Kept g t R m := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro m mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head.kept
    · exact ih m mem

private theorem extension_runs (good : Good g c) {n m : graph.Node} (low : n.val < g.nodes.val.length)
    (below : m.val < g.nodes.val.length) (x : signature.roles.markers.Supply) :
    signature.roles.markers.extension g c n m x ⦃ o => ∀ y, o = some y → y = x ⦄ := by
  unfold signature.roles.markers.extension
  step with usage_fit good.system low as ⟨u,_⟩
  split
  · split
    · exact returns rfl (by simp)
    · step with value_good good as ⟨b⟩
      split
      · step with expr_low below as ⟨e,_⟩
        flag
        split
        · exact returns rfl (by simp)
        · exact returns rfl (by simp)
      · exact returns rfl (by simp)
  · exact returns rfl (by simp)

private theorem edge_runs (w : World g r.scopes r.facts r.map R) (good : Good g c) {n : graph.Node} {k : Nat}
    (tree : Tree g r.map R k n) :
    signature.roles.markers.edge g r c n ⦃ o => ∀ x, o = some x → Supplied g r.map R x ⦄ := by
  obtain ⟨e,es,p,read,parts,trees,_⟩ := tree.parts
  have kept := tree.kept
  have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
  unfold signature.roles.markers.edge
  rw [get,bind_ok]
  cases term : e.term
  case Call function args =>
    simp only [term,children,Option.map_eq_some_iff] at parts
    obtain ⟨v,list,rfl⟩ := parts
    simp only [List.map_cons,arguments_fst] at trees
    have all := Trees.all trees
    dsimp only [tagged] at all ⊢
    step with callable_ref w (all function (by simp)) as ⟨o,known⟩
    step with slots_ref w known as ⟨kind⟩
    ends (fun x eq => by cases eq; exact ⟨⟨v,list,fun m mem => all m (by simp [mem])⟩,by simp⟩)
  case Dot receiver member caller args fallback =>
    dsimp only
    cases args with
    | none => exact returns rfl (by simp)
    | some i =>
      simp only [term,children,Option.map_eq_some_iff] at parts
      obtain ⟨v,list,rfl⟩ := parts
      simp only [List.map_cons,arguments_fst] at trees
      have all := Trees.all trees
      dsimp only [tagged] at all ⊢
      have one : Kept g r.map R receiver := all receiver (by simp)
      have two : Kept g r.map R fallback := all fallback (by simp)
      have rest : ∀ m ∈ v.val, Kept g r.map R m := fun m mem => all m (by simp [mem])
      step with route_ref w kept as ⟨route,_⟩
      split
      · exact returns rfl (by simp)
      · step with callable_ref w kept as ⟨o,known⟩
        step with slots_ref w known as ⟨kind⟩
        ends (fun x eq => by cases eq; exact ⟨⟨v,list,rest⟩,by simp⟩)
      · exact returns rfl (by simp)
      · exact returns rfl (by simp)
      · exact returns rfl (by simp)
      · split
        · step with callable_ref w two as ⟨o,known⟩
          step with slots_ref w known as ⟨kind⟩
          refine WP.spec_mono (extension_runs good kept.1 one.1 _) fun o same x eq => ?_
          cases same x eq
          exact ⟨⟨v,list,rest⟩,by simp⟩
        · step with callable_ref w two as ⟨o,known⟩
          step with slots_ref w known as ⟨kind⟩
          ends (fun x eq => by cases eq; exact ⟨⟨v,list,rest⟩,by rintro _ ⟨⟩; exact one⟩)
  all_goals exact returns rfl (by simp)

private theorem possible_runs (p : signature.roles.potential.Potential) (k : signature.Key) :
    signature.roles.potential.Potential.possible p k ⦃ _b => True ⦄ := by
  unfold signature.roles.potential.Potential.possible
  simp only [deref_val,fetch,bind_ok]
  split <;> exact returns rfl trivial

private theorem lift_runs (good : Good g c) (p : signature.roles.potential.Potential) {n : graph.Node}
    (low : n.val < g.nodes.val.length) :
    signature.roles.markers.Selection.static_lift c g p n ⦃ _l => True ⦄ := by
  unfold signature.roles.markers.Selection.static_lift
  step with usage_fit good.system low as ⟨u,callee⟩
  split
  · exact returns rfl trivial
  · rename_i i eq
    have below := callee i eq
    have rest : (do
        let o1 ← signature.roles.Selection.peer c i
        match o1 with
        | none => ok signature.roles.markers.Lift.Read
        | some k =>
          let b ← signature.roles.potential.Potential.possible p k
          if b then ok signature.roles.markers.Lift.Selected
          else ok signature.roles.markers.Lift.Read) ⦃ _l => True ⦄ := by
      step with peer_runs good below as ⟨o,_⟩
      split
      · exact returns rfl trivial
      · step with possible_runs as ⟨b⟩
        split <;> exact returns rfl trivial
    step with early_runs good below as ⟨o,list⟩
    split
    · exact rest
    · step with requires_low (list _ rfl) as ⟨b⟩
      split
      · split <;> exact returns rfl trivial
      · exact rest

/-- Stepping may rewrite a condition without its decision procedure. Both branches are proved then. -/
private theorem branch {α : Type} {p : Prop} {_ : Decidable p} {x y : Result α} {P : WP.Post α}
    (one : p → WP.spec x P) (two : ¬p → WP.spec y P) : WP.spec (if p then x else y) P := by
  split
  · exact one ‹_›
  · exact two ‹_›

/-- At most one stored node waits. -/
private def Calm (g : graph.Graph) (k : signature.roles.markers.Cursor) : Prop :=
  ∃ ks, RustM4.Stack k.waiting ks ∧ ks.length ≤ 1 ∧ ∀ m ∈ ks, m.val < g.nodes.val.length

private theorem drain_runs : ∀ (ks : List graph.Node) (p : walk.Pending graph.Node) (y : signature.System),
    RustM4.Stack p ks → (∀ m ∈ ks, m.val < y.uses.val.length) →
    signature.roles.markers.Cursor.slot_loop p y ⦃ q _z => RustM4.Stack q [] ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro p y stack _
    rw [signature.roles.markers.Cursor.slot_loop.eq_def,RustM4.Stack.nil stack,bind_ok]
    exact returns rfl stack
  | cons k ks ih =>
    intro p y stack low
    obtain ⟨q,pop,stack'⟩ := RustM4.Stack.pop stack
    obtain ⟨u,read⟩ : ∃ u, y.uses.val[k.val]? = some u := ⟨_,List.getElem?_eq_getElem (low k (by simp))⟩
    rw [signature.roles.markers.Cursor.slot_loop.eq_def,pop,bind_ok]
    simp only [uncurry_apply_pair]
    rw [at_known read,bind_ok]
    exact ih q _ stack' fun m mem => by simpa [RustM3.write_val] using low m (by simp [mem])

private theorem slot_runs (w : World g r.scopes r.facts r.map R) (good : Good g c)
    {k : signature.roles.markers.Cursor} (calm : Calm g k) (p : signature.roles.potential.Potential) {n : graph.Node}
    (kept : Kept g r.map R n) (i : Usize) :
    signature.roles.markers.Cursor.slot k g r c p n i ⦃ _b k' _d => Calm g k' ⦄ := by
  obtain ⟨ks,stack,few,low⟩ := calm
  have same : Calm g k := ⟨ks,stack,few,low⟩
  unfold signature.roles.markers.Cursor.slot
  step with usage_fit good.system kept.1 as ⟨u,_⟩
  step with expr_low kept.1 as ⟨e,_⟩
  flag
  split
  · exact returns rfl same
  step with marked_call_ref w kept as ⟨b1⟩
  split
  · exact returns rfl same
  step with position_runs as ⟨b2⟩
  split
  · step with lift_runs good p kept.1 as ⟨l⟩
    flag
    split
    · exact returns rfl same
    · step with drain_runs ks k.waiting c.system stack (fun m mem => by rw [good.system.uses]; exact low m mem)
        as ⟨q,z,empty⟩
      refine branch (fun _ => ?_) fun _ => ?_
      · flag
        split
        · exact returns rfl ⟨[],empty,by simp,by simp⟩
        · step with stacked empty (by simp only [List.length_nil]; scalar_tac) n as ⟨q',one⟩
          ends ⟨[n],one,by simp,by simpa using kept.1⟩
      · exact returns rfl ⟨[],empty,by simp,by simp⟩
  · exact returns rfl same

private theorem receiver_runs (good : Good g c) {k : signature.roles.markers.Cursor}
    (empty : RustM4.Stack k.waiting []) (p : signature.roles.potential.Potential) {n : graph.Node}
    (low : n.val < g.nodes.val.length) :
    signature.roles.markers.Cursor.receiver k g c p n ⦃ _b k' => Calm g k' ⦄ := by
  have same : Calm g k := ⟨[],empty,by simp,by simp⟩
  unfold signature.roles.markers.Cursor.receiver
  step with expr_low low as ⟨e,_⟩
  flag
  rename_i x _
  obtain ⟨term,b⟩ := x
  simp only [uncurry_apply_pair]
  split
  · exact returns rfl same
  step with bare_ref as ⟨b1⟩
  split
  · step with usage_fit good.system low as ⟨u,_⟩
    refine branch (fun _ => ?_) fun _ => ?_
    · step with position_runs as ⟨b3⟩
      split
      · step with lift_runs good p low as ⟨l⟩
        split
        · exact returns rfl same
        · exact returns rfl same
        · step with stacked empty (by simp only [List.length_nil]; scalar_tac) n as ⟨q',one⟩
          ends ⟨[n],one,by simp,by simpa using low⟩
      · exact returns rfl same
    · exact returns rfl same
  · exact returns rfl same

/-- Both loops of a scan have this body. -/
private def scanning (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
    (p : signature.roles.potential.Potential)
    (loop : Iter graph.Node → signature.roles.markers.Cursor → signature.Selection → Usize → Bool →
      Result (signature.roles.markers.Cursor × signature.Selection))
    (it : Iter graph.Node) (k : signature.roles.markers.Cursor) (c : signature.Selection) (i : Usize) (known : Bool) :
    Result (signature.roles.markers.Cursor × signature.Selection) := do
  let (o,it1) ← core.slice.iter.IteratorSliceIter.next it
  match o with
  | none => ok (k,c)
  | some n =>
    if known then
      let (known1,k1,c1) ← signature.roles.markers.Cursor.slot k g ⟨s,f,t⟩ c p n i
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      loop it1 k1 c1 i1 known1
    else loop it1 k c i known

private theorem scanning_runs (w : World g s f t R) (p : signature.roles.potential.Potential)
    {loop : Iter graph.Node → signature.roles.markers.Cursor → signature.Selection → Usize → Bool →
      Result (signature.roles.markers.Cursor × signature.Selection)}
    (same : ∀ it k c i b, loop it k c i b = scanning g s f t p loop it k c i b) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (k : signature.roles.markers.Cursor) (c : signature.Selection)
      (i : Usize) (b : Bool), Rest it xs → (∀ m ∈ xs, Kept g t R m) → Good g c → Calm g k →
      loop it k c i b ⦃ _k _d => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it k c i b rest _ _ _
    rw [same]
    unfold scanning
    rw [exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons n xs ih =>
    intro it k c i b rest kept good calm
    obtain ⟨it',next,rest'⟩ := more rest
    rw [same]
    unfold scanning
    rw [next,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · obtain ⟨⟨b',k',d⟩,run,calm'⟩ := finishes (slot_runs (r := ⟨s,f,t⟩) w good calm p (kept n (by simp)) i)
      have flags := slot_flags run
      rw [run,bind_ok]
      simp only [uncurry_apply_pair,lift,bind_ok]
      exact ih it' k' d _ b' rest' (fun m mem => kept m (by simp [mem])) (flags.good good) calm'
    · exact ih it' k c i b rest' (fun m mem => kept m (by simp [mem])) good calm

private theorem scan_runs (w : World g r.scopes r.facts r.map R) (good : Good g c)
    {k : signature.roles.markers.Cursor} (empty : RustM4.Stack k.waiting []) (p : signature.roles.potential.Potential)
    {x : signature.roles.markers.Supply} (supplied : Supplied g r.map R x) :
    signature.roles.markers.Cursor.scan k g r c p x ⦃ _k _d => True ⦄ := by
  obtain ⟨⟨v,read,all⟩,receiver⟩ := supplied
  have start : ∀ s : Slice graph.Node, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s =
      .ok ⟨s,0⟩ := fun _ => rfl
  unfold signature.roles.markers.Cursor.scan
  split
  · step with rows_low (List.getElem?_eq_some_iff.mp read).1 as ⟨u,ws,items,eq⟩
    have same : u.val = v.val := by rw [read] at items; cases items; exact eq
    rw [start,bind_ok]
    exact scanning_runs w p (loop := fun it k c i b =>
      signature.roles.markers.Cursor.scan_loop0 it k g r.scopes r.facts r.map c p i b)
      (fun it k c i b => signature.roles.markers.Cursor.scan_loop0.eq_def ..) u.val _ k c _ _ (rest_start u)
      (by rw [same]; exact all) good ⟨[],empty,by simp,by simp⟩
  · rename_i n eq
    step with receiver_runs good empty p (receiver n eq).1 as ⟨b,k',calm⟩
    split
    · step with rows_low (List.getElem?_eq_some_iff.mp read).1 as ⟨u,ws,items,eq⟩
      have same : u.val = v.val := by rw [read] at items; cases items; exact eq
      rw [start,bind_ok]
      exact scanning_runs w p (loop := fun it k c i b =>
        signature.roles.markers.Cursor.scan_loop1 it k g r.scopes r.facts r.map c p i b)
        (fun it k c i b => signature.roles.markers.Cursor.scan_loop1.eq_def ..) u.val _ k' c _ _ (rest_start u)
        (by rw [same]; exact all) good calm
    · exact returns rfl trivial

private theorem sensitive_runs (w : World g r.scopes r.facts r.map R) (good : Good g c)
    (p : signature.roles.potential.Potential) {n : graph.Node} {k : Nat} (tree : Tree g r.map R k n) :
    signature.roles.markers.Selection.sensitive c g r p n ⦃ _d => True ⦄ := by
  unfold signature.roles.markers.Selection.sensitive
  step with edge_runs w good tree as ⟨o,supplied⟩
  split
  · exact returns rfl trivial
  · rename_i x
    flag
    rename_i y _
    obtain ⟨kind,b⟩ := y
    simp only [uncurry_apply_pair]
    split
    · obtain ⟨q,start,empty⟩ := RustM4.Stack.fresh graph.Node
      rw [start,bind_ok]
      step with scan_runs (k := ⟨kind,q⟩) (x := {x with kind := kind}) w good empty p (supplied x rfl) as ⟨k',d⟩
    · exact returns rfl trivial

private theorem body_loop_runs (w : World g s f t R) (p : signature.roles.potential.Potential) {i : graph.Instance}
    {v : alloc.vec.Vec graph.Node} (stored : Stored g t R v) : ∀ (k : Nat) (c : signature.Selection) (j : Usize),
      v.val.length - j.val = k → c.system.rows.val[i.val]? = some v → Good g c →
      signature.roles.markers.Selection.sensitive_body_loop c g p i s f t j
        ⦃ _z _v₁ _v₂ _v₃ _v₄ _v₅ _v₆ _v₇ _v₈ _v₉ _x₁ _x₂ _x₃ _x₄ _x₅ _x₆ _x₇ _x₈ _x₉ _y => True ⦄ := by
  intro k
  induction k with
  | zero =>
    intro c j rest read good
    rw [signature.roles.markers.Selection.sensitive_body_loop.eq_def]
    have out : v.val[j.val]? = none := by rw [List.getElem?_eq_none_iff]; omega
    simp only [deref_val,fetch,read,bind_ok,out]
    exact returns rfl trivial
  | succ k ih =>
    intro c j rest read good
    rw [signature.roles.markers.Selection.sensitive_body_loop.eq_def]
    have less : j.val < v.val.length := by omega
    obtain ⟨n,at_j⟩ : ∃ n, v.val[j.val]? = some n := ⟨_,List.getElem?_eq_getElem less⟩
    have next := follows j less v.property
    obtain ⟨_,tree⟩ := stored n (List.mem_of_getElem? at_j)
    simp only [deref_val,fetch,read,bind_ok,at_j]
    obtain ⟨d,run,_⟩ := finishes (sensitive_runs (r := ⟨s,f,t⟩) w good p tree)
    have flags := sensitive_flags run
    rw [run,bind_ok]
    simp only [lift,bind_ok]
    exact ih d _ (by rw [next]; omega) (by rw [flags.1]; exact read) (flags.good good)

private theorem body_runs (w : World g s f t R) (p : signature.roles.potential.Potential) (good : Good g c)
    (filed : Filed g t R W c.system) (i : graph.Instance) :
    signature.roles.markers.Selection.sensitive_body c g s f t p i ⦃ _d => True ⦄ := by
  unfold signature.roles.markers.Selection.sensitive_body
  refine via (fun _ => True) ?_ ?_
  · cases read : c.system.rows.val[i.val]? with
    | none =>
      rw [signature.roles.markers.Selection.sensitive_body_loop.eq_def]
      simp only [deref_val,fetch,read,bind_ok]
      exact returns rfl trivial
    | some v => exact body_loop_runs w p (filed i v read).1 _ c 0#usize rfl read good
  · intro x _
    exact returns rfl trivial

private theorem marked_loop_runs (w : World g s f t R) (p : signature.roles.potential.Potential) :
    ∀ (k : Nat) (c : signature.Selection) (j : Usize), c.system.order.val.length - j.val = k → Good g c →
      Filed g t R W c.system → (∀ i ∈ c.system.order.val, i.val < g.bodies.val.length) →
      signature.roles.markers.Selection.marked_loop c g s f.prelude f.summaries f.references f.settled f.candidates
        f.absent f.branch_names f.recovered f.offered f.offers f.spreads t p j
        ⦃ _z _v₁ _v₂ _v₃ _v₄ _v₅ _v₆ _v₇ _v₈ _v₉ _x₁ _x₂ _x₃ _x₄ _x₅ _x₆ _x₇ _x₈ _x₉ _y => True ⦄ := by
  intro k
  induction k with
  | zero =>
    intro c j rest good filed stored
    rw [signature.roles.markers.Selection.marked_loop.eq_def]
    have out : c.system.order.val[j.val]? = none := by rw [List.getElem?_eq_none_iff]; omega
    simp only [deref_val,fetch,bind_ok,out]
    exact returns rfl trivial
  | succ k ih =>
    intro c j rest good filed stored
    rw [signature.roles.markers.Selection.marked_loop.eq_def]
    have less : j.val < c.system.order.val.length := by omega
    obtain ⟨i,at_j⟩ : ∃ i, c.system.order.val[j.val]? = some i := ⟨_,List.getElem?_eq_getElem less⟩
    have next := follows j less c.system.order.property
    simp only [deref_val,fetch,bind_ok,at_j]
    step with level_low w (stored i (List.mem_of_getElem? at_j)) as ⟨v,_⟩
    step with refused_runs as ⟨no⟩
    refine via (fun d => Flagged c d) ?_ ?_
    · split
      · exact returns rfl (.refl c)
      · obtain ⟨d,run,_⟩ := finishes (body_runs w p good filed i)
        exact returns run (body_flags _ _ _ _ _ _ _ d run)
    · intro d flags
      simp only [lift,bind_ok]
      have order : d.system.order = c.system.order := by rw [flags.1]
      have rows : d.system.rows = c.system.rows := by rw [flags.1]
      exact ih d _ (by rw [order,next]; omega) (flags.good good)
        (fun i v read => filed i v (by rw [←rows]; exact read)) (by rw [order]; exact stored)

/-- The expressions of the bodies in the order of the scopes are counted. Each of them needs a level. -/
private theorem fresh_runs (listed : ∀ i ∈ s.order.val, i.val < s.levels.val.length) :
    scope.Scopes.fresh s ⦃ _n => True ⦄ := by
  have loop : ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (n : Usize), Rest it xs →
      (∀ i ∈ xs, i ∈ s.order.val) →
      scope.Scopes.fresh_loop it s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties s.captures
        s.inferred s.excluded s.indexed s.module_reads n ⦃ _n => True ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro it n rest _
      rw [scope.Scopes.fresh_loop.eq_def,exhausted rest,bind_ok]
      exact returns rfl trivial
    | cons i xs ih =>
      intro it n rest inside
      obtain ⟨j,next,tail⟩ := more rest
      have read := List.getElem?_eq_getElem (listed i (inside i (by simp)))
      rw [scope.Scopes.fresh_loop.eq_def,next,bind_ok]
      simp only [uncurry_apply_pair]
      rw [show scope.Scopes.level ⟨s.levels,s.order,s.earlier,s.start,s.regions,s.unused,s.sites,s.properties,
        s.captures,s.inferred,s.excluded,s.indexed,s.module_reads⟩ i = .ok _ from
          (SourceScheduledTables.level_iff _).mpr read,bind_ok]
      simp only [lift,bind_ok]
      exact ih j _ tail fun x mem => inside x (by simp [mem])
  unfold scope.Scopes.fresh
  simp only [core.slice.Slice.iter,bind_ok]
  exact loop _ _ _ (by simpa using rest_start (alloc.vec.Vec.deref s.order)) fun _ mem => mem

/-- Marking returns for every meter. It first counts the expressions of the bodies in the order of
the scopes, and each of these needs a level. -/
theorem source_marked_uses (w : World g s f t R) (_lists : Lists g) (p : Planted g s t R W) (good : Good g c)
    (filed : Filed g t R W c.system) (stored : ∀ i ∈ c.system.order.val, i.val < g.bodies.val.length)
    (alone : (c.system.equations.val.map fun e => e.owner).Nodup)
    (listed : ∀ i ∈ s.order.val, i.val < s.levels.val.length) (m : budget.Meter) :
    signature.roles.markers.Selection.marked c g s f t m ⦃ d u => Flagged c d ∧ Later m u ⦄ := by
  have total : signature.roles.markers.Selection.marked c g s f t m ⦃ _d u => Later m u ⦄ := by
    unfold signature.roles.markers.Selection.marked
    step with fresh_runs listed as ⟨n⟩
    split
    · step with spend_runs as ⟨paid,m1,later,_⟩
      split
      · step with potential_runs w p good alone m1 as ⟨q,m2,later'⟩
        refine via _ (marked_loop_runs w q _ c 0#usize rfl good filed stored) ?_
        intro x _
        exact returns rfl (later.trans later')
      · exact returns rfl later
    · exact returns rfl (.refl m)
  obtain ⟨⟨d,u⟩,run,later⟩ := finishes total
  exact returns run ⟨marked_flags run,later⟩

end RustM4.Configured.SourceSealing

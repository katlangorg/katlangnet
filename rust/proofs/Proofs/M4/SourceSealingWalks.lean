import Proofs.M4.SourceReplayingSealing

/-! The walk that looks for the demanded positions of a body. It has the form of the role walk, and
the weights of the trees bound its stack and the nodes that it finds. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceChoosing SourceScheduledSettlement

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {r : signature.roles.References} {R : graph.Node → Prop} {W : graph.Instance → Nat}

/-- A body that is read as a callee is stored. -/
theorem reading_runs (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : Kept g r.map R n)
    (other : Bool) : signature.roles.potential.reading g r n other
      ⦃ o => ∀ p, o = some p → p.1.val < g.bodies.val.length ⦄ := by
  have pair : ∀ (i : graph.Instance) (b : Bool), i.val < g.bodies.val.length →
      signature.roles.potential.paired r.facts i b ⦃ o => ∀ p, o = some p → p.1.val < g.bodies.val.length ⦄ := by
    intro i b low
    unfold signature.roles.potential.paired
    step with invocation_ref w low as ⟨o,known⟩
    split
    · exact returns rfl (by simp)
    · exact returns rfl (fun _ eq => by cases eq; exact known _ rfl)
  have rest : ∀ raw, R raw → (do
      let head ← «structure».plain g raw
      let target ←
        if other then signature.roles.References.redeclared r g head
        else do
          let n1 ← «structure».order.Facts.callee_structure r.facts g head
          ok (some n1)
      match target with
      | none => ok none
      | some n1 =>
        match n1 with
        | «structure».Namespace.Pending => ok none
        | «structure».Namespace.Known id => signature.roles.potential.paired r.facts id false
        | «structure».Namespace.Runtime o2 =>
          match o2 with
          | none => ok none
          | some id => signature.roles.potential.paired r.facts id true
        | «structure».Namespace.Value => ok none
        | «structure».Namespace.Failure => ok none) ⦃ o => ∀ p, o = some p → p.1.val < g.bodies.val.length ⦄ := by
    intro raw known
    step with plain_raw w known as ⟨head,known⟩
    refine via (fun o => (∀ i, o = some (.Known i) → i.val < g.bodies.val.length) ∧
      ∀ i, o = some (.Runtime (some i)) → i.val < g.bodies.val.length) ?_ ?_
    · split
      · exact redeclared_ref w known
      · step with callee_structure_ref w known as ⟨x,one,two⟩
        ends ⟨fun i eq => one i (Option.some.inj eq),fun i eq => two i (Option.some.inj eq)⟩
    · rintro o ⟨one,two⟩
      split
      · exact returns rfl (by simp)
      · split
        · exact returns rfl (by simp)
        · exact pair _ _ (one _ rfl)
        · split
          · exact returns rfl (by simp)
          · exact pair _ _ (two _ rfl)
        · exact returns rfl (by simp)
        · exact returns rfl (by simp)
  unfold signature.roles.potential.reading
  step with member_ref w h as ⟨m,_⟩
  split
  · step with source_runs h as ⟨o,known⟩
    split
    · exact returns rfl (by simp)
    · exact rest _ (known _ rfl)
  · split
    · exact returns rfl (by simp)
    · step with source_runs h as ⟨o,known⟩
      split
      · exact returns rfl (by simp)
      · exact rest _ (known _ rfl)

private theorem kind_runs (w : World g r.scopes r.facts r.map R) {n : graph.Node} (h : Kept g r.map R n)
    (other : Bool) : signature.roles.potential.kind g r n other ⦃ _k => True ⦄ := by
  unfold signature.roles.potential.kind
  step with reading_runs w h other as ⟨o,low⟩
  split
  · exact returns rfl trivial
  · rename_i p
    obtain ⟨i,b⟩ := p
    exact slots_ref w (o := some i) (by rintro _ ⟨⟩; exact low _ rfl)

/-- What is left of a walk, with a bound on its steps and on the nodes that it can still find. -/
private inductive Ahead (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) :
    Nat → List signature.roles.potential.Step → Prop
  | nil : Ahead g t R 0 []
  | visit {n : graph.Node} {value : Bool} {a q b : Nat} {rest : List signature.roles.potential.Step}
      (tree : Tree g t R a n) (cost : q + 1 = 4 * a) (more : Ahead g t R b rest) :
      Ahead g t R (q+b) (.Visit n value::rest)
  | children {n : graph.Node} {e : graph.Expression} {es : List Address} {i : Usize} {a b : Nat}
      {rest : List signature.roles.potential.Step} (read : g.nodes.val[n.val]? = some e)
      (parts : children g e.term = some es) (small : es.length ≤ Usize.max)
      (trees : Trees g t R a ((es.map Prod.fst).drop i.val)) (more : Ahead g t R b rest) :
      Ahead g t R (1+4*a+b) (.Children n i::rest)
  | slot {l : graph.Rows} {v : alloc.vec.Vec graph.Node} {i : Usize} {x : signature.roles.Argument}
      {o : signature.roles.Slots} {a b : Nat} {rest : List signature.roles.potential.Step}
      (read : g.rows.val[l.val]? = some v) (trees : Trees g t R a (v.val.drop i.val))
      (more : Ahead g t R b rest) : Ahead g t R (1+4*a+b) (.Slot l i x o::rest)

private theorem Ahead.length {b : Nat} {xs : List signature.roles.potential.Step} (h : Ahead g t R b xs) :
    xs.length ≤ b := by
  induction h with
  | nil => simp
  | visit tree cost _ ih => have := tree.pos; simp; omega
  | children _ _ _ _ _ ih => simp; omega
  | slot _ _ _ ih => simp; omega

/-- A walk after one step: the steps left weigh less, and at most one node is new. -/
private structure Moved (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (n : Nat)
    (x : signature.roles.potential.Walk) (y : signature.roles.potential.Walk) : Prop where
  work : ∃ ys j, Ahead g t R j ys ∧ RustM4.Stack y.work ys ∧ j + 1 ≤ n ∧
    y.found.val.length + j ≤ x.found.val.length + n
  found : Stored g t R y.found

/-- One branch of an optional path: the slots of its call and its receiver. -/
private theorem edge_runs (w : World g r.scopes r.facts r.map R) {n m l : graph.Node} (kept : Kept g r.map R n)
    {a j b : Nat} (tree : Tree g r.map R a m) (fallback : Kept g r.map R l) {args : Option graph.Rows}
    (stored : ∀ i, args = some i → ∃ v, g.rows.val[i.val]? = some v ∧ Trees g r.map R j v.val)
    {x : signature.roles.potential.Walk} {xs : List signature.roles.potential.Step} (ahead : Ahead g r.map R b xs)
    (stack : RustM4.Stack x.work xs) (room : 4*a + (1+4*j) + b ≤ Usize.max) :
    signature.roles.potential.Walk.edge x g r n m (l,args) ⦃ y => y.found = x.found ∧
      ∃ ys k, Ahead g r.map R k ys ∧ RustM4.Stack y.work ys ∧ k + 1 ≤ 4*a + (1+4*j) + b ⦄ := by
  have below := tree.kept
  have pos := tree.pos
  have few := ahead.length
  unfold signature.roles.potential.Walk.edge
  simp only [uncurry_apply_pair]
  step with route_ref w kept as ⟨route,_⟩
  flag
  refine via (fun _ => True) ?_ ?_
  · split
    · step with expr_low kept.1 as ⟨e,_⟩
      split <;> first
        | exact returns rfl trivial
        | exact WP.spec_mono (missed_runs (g := g) _ _ _) (fun _ _ => trivial)
    · exact returns rfl trivial
  intro route1 _
  step with arguments_runs as ⟨input⟩
  refine via (fun _ => True) ?_ ?_
  · split
    · exact returns rfl trivial
    · step with kind_runs w kept false as ⟨k⟩
      step with arguments_runs as ⟨input2⟩
    · exact returns rfl trivial
    · exact returns rfl trivial
    · exact returns rfl trivial
    · step with kind_runs w fallback false as ⟨k⟩
      step with kind_runs w fallback true as ⟨k'⟩
      step with position_runs as ⟨b1⟩
      refine via (fun _ => True) ?_ ?_
      · split
        · exact returns rfl trivial
        · exact position_runs _ _ _
      intro value _
      step with expr_low below.1 as ⟨e,_⟩
      flag
      step with arguments_runs as ⟨input2⟩
  rintro ⟨value,input1,other⟩ _
  simp only [uncurry_apply_pair]
  refine via (fun y => y.found = x.found ∧ ∃ ys k, Ahead g r.map R k ys ∧ RustM4.Stack y.work ys ∧
    k ≤ 1+4*j+b) ?_ ?_
  · cases args with
    | none => exact returns rfl ⟨rfl,xs,b,ahead,stack,by omega⟩
    | some i =>
      obtain ⟨v,read,trees⟩ := stored i rfl
      dsimp only
      step with stacked stack (by omega) as ⟨p,pile⟩
      ends ⟨_,_,.slot read (by simpa using trees) ahead,pile,le_rfl⟩
  rintro y ⟨same,ys,k,ahead',stack',le⟩
  have few' := ahead'.length
  step with stacked stack' (by omega) as ⟨p,pile⟩
  ends ⟨same,_,_,.visit (q := 4*a-1) tree (by omega) ahead',pile,by omega⟩

private theorem visit_runs (w : World g r.scopes r.facts r.map R) {n : graph.Node} {k b : Nat}
    (tree : Tree g r.map R k n) {x : signature.roles.potential.Walk} {xs : List signature.roles.potential.Step}
    (ahead : Ahead g r.map R b xs) (stack : RustM4.Stack x.work xs) (found : Stored g r.map R x.found)
    (room : 4*k + b ≤ Usize.max) (space : x.found.val.length + 4*k + b ≤ Usize.max) (value : Bool) :
    signature.roles.potential.Walk.visit x g r n value ⦃ y => Moved g r.map R (4*k-1+b) x y ⦄ := by
  obtain ⟨e,es,p,read,parts,trees,size⟩ := tree.parts
  have kept := tree.kept
  have few := ahead.length
  have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
  unfold signature.roles.potential.Walk.visit
  rw [get,bind_ok]
  have same : Moved g r.map R (4*k-1+b) x x := ⟨⟨xs,b,ahead,stack,by omega,by omega⟩,found⟩
  have note : alloc.vec.Vec.push x.found n ⦃ v => v.val.length = x.found.val.length + 1 ∧ Stored g r.map R v ⦄ := by
    obtain ⟨v,push,grown⟩ := RustM2.push x.found n (by omega)
    refine returns push ⟨by rw [grown]; simp,?_⟩
    intro y mem
    rw [grown,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact found y old
    · exact ⟨_,tree⟩
  cases term : e.term
  case Read =>
    dsimp only
    split
    · step with note as ⟨v,long,ok⟩
      ends ⟨⟨xs,b,ahead,stack,by omega,by dsimp only; omega⟩,ok⟩
    · exact returns rfl same
  case Grace inner _ _ =>
    simp only [term,children,Option.some.injEq] at parts
    subst parts
    obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
    have pos := head.pos
    dsimp only
    step with stacked stack (by omega) as ⟨x1,pile⟩
    ends ⟨⟨_,_,.visit (q := 4*a-1) head (by omega) ahead,pile,by omega,by dsimp only; omega⟩,found⟩
  case Call function args =>
    simp only [term,children,Option.map_eq_some_iff] at parts
    obtain ⟨v,list,rfl⟩ := parts
    simp only [List.map_cons,arguments_fst] at trees
    obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
    have pos := head.pos
    dsimp only [tagged] at head ⊢
    step with kind_runs w head.kept false as ⟨k1⟩
    step with arguments_runs as ⟨arg⟩
    step with kind_runs w head.kept true as ⟨k2⟩
    step with stacked stack (by omega) as ⟨x1,pile⟩
    have next : Ahead g r.map R (1+4*z+b) (.Slot args 0#usize arg k2::xs) :=
      .slot list (by simpa using tail) ahead
    have few' := next.length
    step with stacked pile (by omega) as ⟨x2,pile2⟩
    ends ⟨⟨_,_,.visit (q := 4*a-1) head (by omega) next,pile2,by omega,by dsimp only; omega⟩,found⟩
  case Dot receiver member caller args fallback =>
    have shape : ∃ a₁ a₂ a₃, Tree g r.map R a₁ receiver ∧ Tree g r.map R a₂ fallback ∧ a₁ + a₂ + a₃ = p ∧
        ∀ i, args = some i → ∃ v, g.rows.val[i.val]? = some v ∧ Trees g r.map R a₃ v.val := by
      cases args with
      | none =>
        simp only [term,children,Option.some.injEq] at parts
        subst parts
        obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
        obtain ⟨a',z',head',tail',sum'⟩ := tail.uncons
        exact ⟨a,a',z',head,head',by omega,by simp⟩
      | some i =>
        simp only [term,children,Option.map_eq_some_iff] at parts
        obtain ⟨v,list,rfl⟩ := parts
        simp only [List.map_cons,arguments_fst] at trees
        obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
        obtain ⟨a',z',head',tail',sum'⟩ := tail.uncons
        exact ⟨a,a',z',head,head',by omega,by rintro _ ⟨⟩; exact ⟨v,list,tail'⟩⟩
    obtain ⟨a₁,a₂,a₃,left,right,sum,rest⟩ := shape
    have pos₁ := left.pos
    have pos₂ := right.pos
    dsimp only
    refine via (fun y => y.work = x.work ∧ y.found.val.length ≤ x.found.val.length + 1 ∧
      Stored g r.map R y.found) ?_ ?_
    · have stay : x.work = x.work ∧ x.found.val.length ≤ x.found.val.length + 1 ∧ Stored g r.map R x.found :=
        ⟨rfl,by omega,found⟩
      split
      · split
        · step with route_ref w kept as ⟨route,_⟩
          flag
          split
          · step with note as ⟨v,long,ok⟩
            ends ⟨by omega,ok⟩
          · exact returns rfl stay
        · exact returns rfl stay
      · exact returns rfl stay
    rintro y ⟨same,long,ok⟩
    refine WP.spec_mono (edge_runs w kept left right.kept rest ahead (by rw [same]; exact stack) (by omega)) ?_
    rintro z ⟨equal,ys,j,ahead',stack',le⟩
    exact ⟨⟨ys,j,ahead',stack',by omega,by rw [equal]; omega⟩,by rw [equal]; exact ok⟩
  case Capture | List | Select | Spread | Unary | Binary | Comparison =>
    dsimp only
    step with stacked stack (by omega) as ⟨x1,pile⟩
    ends ⟨⟨_,_,.children read parts (by have := trees.length; simp only [List.length_map] at this; omega)
      (by simpa using trees) ahead,pile,by omega,by dsimp only; omega⟩,found⟩
  all_goals exact returns rfl same

private theorem advance_runs (w : World g r.scopes r.facts r.map R) {b : Nat} {x : signature.roles.potential.Walk}
    {y : signature.roles.potential.Step} {xs : List signature.roles.potential.Step} (ahead : Ahead g r.map R b (y::xs))
    (stack : RustM4.Stack x.work xs) (found : Stored g r.map R x.found) (room : b < Usize.max)
    (space : x.found.val.length + b < Usize.max) :
    signature.roles.potential.Walk.advance x g r y ⦃ z => Moved g r.map R b x z ⦄ := by
  unfold signature.roles.potential.Walk.advance
  cases ahead with
  | @visit n value a q b _ tree cost more =>
    have eq : 4*a-1+b = q+b := by omega
    have := visit_runs w tree more stack found (by omega) (by omega) value
    rw [eq] at this
    exact this
  | @children n e es i a b _ read parts small trees more =>
    have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
    have few := more.length
    dsimp only
    rw [get,bind_ok]
    step with child_runs parts i as ⟨o,same⟩
    cases o with
    | none => ends ⟨⟨_,_,more,stack,by omega,by omega⟩,found⟩
    | some p =>
      obtain ⟨child,k⟩ := p
      have low : i.val < (es.map Prod.fst).length := (List.getElem?_eq_some_iff.mp same.symm).1
      have next := follows i low (by simpa using small)
      have split : (es.map Prod.fst).drop i.val = child :: (es.map Prod.fst).drop (i.val+1) := by
        obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp same.symm
        rw [List.drop_eq_getElem_cons low,eq]
      rw [split] at trees
      obtain ⟨a₁,a₂,head,tail,sum⟩ := trees.uncons
      have pos := head.pos
      simp only [lift,bind_ok,uncurry_apply_pair]
      have todo1 : Ahead g r.map R (1+4*a₂+b) (.Children n (core.num.Usize.saturating_add i 1#usize)::xs) :=
        .children read parts small (by rw [next]; exact tail) more
      step with stacked stack (by omega) as ⟨x2,pile⟩
      step with stacked pile (by simp only [List.length_cons]; omega) as ⟨x3,pile'⟩
      ends ⟨⟨_,_,.visit (q := 4*a₁-1) head (by omega) todo1,pile',by omega,by dsimp only; omega⟩,found⟩
  | @slot k v i arg other a b _ read trees more =>
    have few := more.length
    dsimp only
    step with rows_low (List.getElem?_eq_some_iff.mp read).1 as ⟨u,ws,items,eq⟩
    have same : u.val = v.val := by rw [read] at items; cases items; exact eq
    step with fetched as ⟨o,at_i⟩
    cases o with
    | none => ends ⟨⟨_,_,more,stack,by omega,by omega⟩,found⟩
    | some n =>
      rw [same] at at_i
      have low : i.val < v.val.length := (List.getElem?_eq_some_iff.mp at_i.symm).1
      have next := follows i low v.property
      have split : v.val.drop i.val = n :: v.val.drop (i.val+1) := by
        obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp at_i.symm
        rw [List.drop_eq_getElem_cons low,eq]
      rw [split] at trees
      obtain ⟨a₁,a₂,head,tail,sum⟩ := trees.uncons
      have pos := head.pos
      dsimp only
      refine via (fun _ => True) ?_ ?_
      · split
        · step with expr_low head.kept.1 as ⟨e,_⟩
          flag
          exact returns rfl trivial
        · exact returns rfl trivial
      intro known _
      simp only [lift,bind_ok]
      step with arguments_runs as ⟨arg'⟩
      have todo1 : Ahead g r.map R (1+4*a₂+b)
          (.Slot k (core.num.Usize.saturating_add i 1#usize) arg' other::xs) :=
        .slot read (by rw [next]; exact tail) more
      step with stacked stack (by omega) as ⟨x2,pile⟩
      step with position_runs as ⟨b1⟩
      refine via (fun _ => True) ?_ ?_
      · split
        · exact returns rfl trivial
        · exact position_runs _ _ _
      intro value _
      step with stacked pile (by simp only [List.length_cons]; omega) as ⟨x3,pile'⟩
      ends ⟨⟨_,_,.visit (q := 4*a₁-1) head (by omega) todo1,pile',by omega,by dsimp only; omega⟩,found⟩

private theorem found_runs (w : World g s f t R) (b : Nat) :
    ∀ (x : signature.roles.potential.Walk) (xs : List signature.roles.potential.Step) (m : budget.Meter),
      Ahead g t R b xs → RustM4.Stack x.work xs → Stored g t R x.found → b < Usize.max →
      x.found.val.length + b < Usize.max →
      signature.roles.potential.demands_loop1 g s f t m x ⦃ l u => Later m u ∧ Stored g t R l ∧
        l.val.length ≤ x.found.val.length + b ⦄ := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro x xs m ahead stack found room space
    rw [signature.roles.potential.demands_loop1.eq_def]
    cases xs with
    | nil =>
      rw [RustM4.Stack.nil stack,bind_ok]
      exact returns rfl ⟨.refl m,found,by omega⟩
    | cons y xs =>
      obtain ⟨x1,pop,stack1⟩ := RustM4.Stack.pop stack
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      step with spend_runs as ⟨paid,m1,later,_⟩
      split
      · step with advance_runs (r := ⟨s,f,t⟩) (x := {x with work := x1}) w ahead stack1 found room space as ⟨z,moved⟩
        obtain ⟨⟨ys,j,ahead',stack',less,sum⟩,found'⟩ := moved
        change _ ≤ x.found.val.length + b at sum
        step with ih j (by omega) z ys m1 ahead' stack' found' (by omega) (by omega) as ⟨l,u,later',ok,size⟩
        exact ⟨later.trans later',ok,by omega⟩
      · exact returns rfl ⟨later,found,by omega⟩

private theorem rows_start {i : graph.Instance} {v : scope.Level} (level : s.levels.val[i.val]? = some v)
    {a : scope.Row → Nat}
    (trees : ∀ x ∈ v.written.val, ∃ p, t.places.val[x.value.val]? = some p ∧ Tree g t R (a x) p.detected) :
    ∀ (xs : List scope.Row) (j : Usize) (p : walk.Pending signature.roles.potential.Step)
      (ys : List signature.roles.potential.Step) (b : Nat), v.written.val.drop j.val = xs → Ahead g t R b ys →
      RustM4.Stack p ys → b + 4 * (xs.map a).sum ≤ Usize.max →
      signature.roles.potential.demands_loop0 s t i p j ⦃ q => ∃ zs k, Ahead g t R k zs ∧ RustM4.Stack q zs ∧
        k ≤ b + 4 * (xs.map a).sum ⦄ := by
  have get : scope.Scopes.level s i = .ok v := (SourceScheduledTables.level_iff _).mpr level
  intro xs
  induction xs with
  | nil =>
    intro j p ys b rest ahead stack room
    rw [signature.roles.potential.demands_loop0.eq_def,get,bind_ok]
    have out : v.written.val[j.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      have := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at this
      omega
    simp only [deref_val,fetch,out,bind_ok]
    exact returns rfl ⟨ys,b,ahead,stack,by simp⟩
  | cons x xs ih =>
    intro j p ys b rest ahead stack room
    rw [signature.roles.potential.demands_loop0.eq_def,get,bind_ok]
    have at_j : v.written.val[j.val]? = some x := by
      have := congrArg (fun l => l[0]?) rest
      simpa using this
    have less : j.val < v.written.val.length := (List.getElem?_eq_some_iff.mp at_j).1
    have next := follows j less v.written.property
    simp only [deref_val,fetch,at_j,bind_ok,lift]
    obtain ⟨q,place,tree⟩ := trees x (List.mem_of_getElem? at_j)
    simp only [List.map_cons,List.sum_cons] at room ⊢
    have spot : overlay.Map.at t x.value = .ok q := by simp [overlay.Map.at,deref_val,fetch,place]
    rw [spot,bind_ok]
    have pos := tree.pos
    have few := ahead.length
    step with stacked stack (by omega) as ⟨p',pile⟩
    step with ih (core.num.Usize.saturating_add j 1#usize) p' _ (4*a x-1+b) (by
      rw [next,←List.tail_drop,rest]; rfl) (.visit tree (by omega) ahead) pile (by omega) as ⟨z,zs,k,ahead',stack',le⟩
    exact ⟨zs,k,ahead',stack',by omega⟩

/-- A body of weight `k` demands at most `4 * k` positions. -/
theorem demands_runs (w : World g s f t R) (p : Planted g s t R W) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) (m : budget.Meter) :
    signature.roles.potential.demands g s f t i m ⦃ l u => Later m u ∧ Stored g t R l ∧ l.val.length ≤ 4 * W i ⦄ := by
  have most : W i ≤ 134217728 := by simpa using p.total [i] (by simp)
  have wide : 536870912 < Usize.max := by scalar_tac
  obtain ⟨x,start,empty⟩ := RustM4.Stack.fresh signature.roles.potential.Step
  unfold signature.roles.potential.demands
  rw [start,bind_ok]
  step with projected_low low as ⟨skip⟩
  split
  · exact returns rfl ⟨.refl m,by intro n mem; simp at mem,by simp⟩
  obtain ⟨v,level⟩ : ∃ v, s.levels.val[i.val]? = some v := ⟨_,List.getElem?_eq_getElem (w.levels ▸ low)⟩
  obtain ⟨a,trees,sum⟩ := p.rows i v level
  step with rows_start level trees v.written.val 0#usize x [] 0 (by simp) .nil empty (by omega)
    as ⟨q,zs,k,ahead,stack,le⟩
  step with found_runs w k ⟨q,alloc.vec.Vec.new graph.Node⟩ zs m ahead stack (by intro n mem; simp at mem)
    (by omega) (by simp; omega) as ⟨l,u,later,ok,size⟩
  exact ⟨later,ok,by simp at size; omega⟩

end RustM4.Configured.SourceSealing

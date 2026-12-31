import Proofs.M4.SourceScheduledSettlementState

/-! Walks along one written path. The path has at most 1024 parts, which
bounds the pending steps as well. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

/-- At most `m` pending steps, all of which meet `P`. -/
structure Stack {α : Type} (P : α → Prop) (m : Nat) (x : walk.Pending α) : Prop where
  fits : x.cursor.val ≤ x.slots.val.length
  size : x.slots.val.length ≤ m
  all : ∀ y ∈ x.slots.val, P y

theorem Stack.weaken {α : Type} {P : α → Prop} {m n : Nat} {x : walk.Pending α} (h : Stack P m x)
    (le : m ≤ n) : Stack P n x := ⟨h.fits,h.size.trans le,h.all⟩

theorem stack_new {α : Type} (P : α → Prop) :
    walk.Pending.new α ⦃ x => Stack P 0 x ⦄ :=
  returns rfl ⟨by simp,by simp,by simp⟩

/-- One wait is still free unless the value is pending. -/
def Free (g : graph.Graph) (past : Nat × Nat) (cap top k : Nat) (f : «structure».Facts)
    (c : «structure».solve.Changes) (pending : Prop) : Prop :=
  Fuel g past cap top f c k ∧ (¬pending → Fuel g past cap top f c (k+1))

theorem Free.full {pending : Prop} (h : Fuel g past cap top f c (k+1)) : Free g past cap top k f c pending :=
  ⟨h.weaken (Nat.le_succ k),fun _ => h⟩

/-- An observed value uses the wait only when it is pending. -/
theorem free_runs (h : Fuel g past cap top f c (k+1)) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) {v : «structure».Namespace} (ok : Spaced g v) :
    «structure».solve.Changes.observe c i v ⦃ o r => Spaced g o ∧
      Free g past cap top k f r (o = .Pending) ⦄ := by
  unfold «structure».solve.Changes.observe
  step with read_runs as ⟨_,r,deps,answers⟩
  have fuel := h.keep deps answers
  cases v
  case Pending =>
    branches
    step with wait_runs fuel low as ⟨z,out⟩
    exact ⟨ok,out,by simp⟩
  all_goals ends ⟨ok,.full fuel⟩

theorem small_max : 1025 ≤ Usize.max := by scalar_tac

theorem push_runs {α : Type} {P : α → Prop} {m : Nat} {x : walk.Pending α} (h : Stack P m x)
    (room : m < Usize.max) {y : α} (ok : P y) :
    walk.Pending.push x y ⦃ z => Stack P (m+1) z ⦄ := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      x.slots.slice x.cursor = .ok (x.slots.val[x.cursor.val]?,x.slots.slice.set_opt x.cursor) :=
    RustM3.update _ _
  have fits := h.fits
  have size := h.size
  have next : (core.num.Usize.saturating_add x.cursor 1#usize).val = x.cursor.val + 1 := by
    rw [RustM3.add_val _ _ (by have : (1#usize : Usize).val = 1 := rfl; omega)]
    rfl
  rcases Nat.lt_or_ge x.cursor.val x.slots.val.length with low | high
  · refine returns (x := ⟨RustM3.write x.slots x.cursor y,core.num.Usize.saturating_add x.cursor 1#usize⟩)
      ?_ ⟨?_,?_,?_⟩
    · simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_getElem low]
      rfl
    · simp only [RustM3.write_val,List.length_set,next]
      omega
    · simp only [RustM3.write_val,List.length_set]
      omega
    · intro z hit
      simp only [RustM3.write_val] at hit
      rcases List.mem_or_eq_of_mem_set hit with old | rfl
      · exact h.all z old
      · exact ok
  · obtain ⟨v,push,eq⟩ := RustM2.push x.slots y (by omega)
    have same := RustM3.Slots.untouched x.slots x.cursor
    refine returns (x := ⟨v,core.num.Usize.saturating_add x.cursor 1#usize⟩) ?_ ⟨?_,?_,?_⟩
    · simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_none high]
      rw [same,push,bind_ok]
    · simp only [eq,List.length_append,List.length_singleton,next]
      omega
    · simp only [eq,List.length_append,List.length_singleton]
      omega
    · intro z hit
      simp only [eq,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact h.all z old
      · exact ok

theorem pop_runs {α : Type} {P : α → Prop} {m : Nat} {x : walk.Pending α} (h : Stack P m x) :
    walk.Pending.pop x ⦃ o z => Stack P m z ∧ ∀ y, o = some y → P y ∧ z.cursor.val + 1 = x.cursor.val ⦄ := by
  unfold walk.Pending.pop
  split
  · ends ⟨h,by simp⟩
  · next more =>
    simp only [lift,bind_ok,fetch,deref_val]
    have positive : x.cursor.val ≠ 0 := fun zero => more (by scalar_tac)
    have less : (core.num.Usize.saturating_sub x.cursor 1#usize).val = x.cursor.val - 1 := by
      rw [RustM3.sub_val]
      rfl
    refine returns rfl ⟨⟨?_,h.size,h.all⟩,?_⟩
    · have := h.fits
      change (core.num.Usize.saturating_sub x.cursor 1#usize).val ≤ x.slots.val.length
      omega
    · intro y hit
      refine ⟨h.all y (List.mem_of_getElem? hit),?_⟩
      change (core.num.Usize.saturating_sub x.cursor 1#usize).val + 1 = _
      omega

private theorem plain_loop : ∀ h (n : graph.Node), h ≤ 1024 → Tall g h n →
    «structure».plain_loop g n ⦃ m => Tall g h m ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    have whole := t
    obtain ⟨e,read,_⟩ := t.sound le
    rw [«structure».plain_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
    cases t with
    | intro read' grace _ _ _ _ =>
      cases Option.some.inj (read.symm.trans read')
      cases eq : e.term
      case Grace m a b =>
        obtain ⟨z,run,ok⟩ := finishes (ih m (by omega) (grace m a b eq))
        exact returns run (ok.weaken (Nat.le_succ h))
      all_goals exact returns rfl whole

theorem plain_tall {n : graph.Node} {h : Nat} (le : h ≤ 1024) (t : Tall g h n) :
    «structure».plain g n ⦃ m => Tall g h m ⦄ := plain_loop h n le t

theorem plain_runs {n : graph.Node} (at_ : Written g n) :
    «structure».plain g n ⦃ m => Written g m ⦄ := plain_loop 1024 n le_rfl at_

/-- The part one level down, for a name selected without arguments. -/
theorem receiver_tall {n m : graph.Node} {h : Nat} {e : graph.Expression} {k x o c}
    (t : Tall g (h+1) n) (read : g.nodes.val[n.val]? = some e) (eq : e.term = .Dot m k x o c) :
    Tall g h m := by
  cases t with
  | intro read' _ dot _ _ _ =>
    cases Option.some.inj (read.symm.trans read')
    exact dot m k x o c eq

private theorem head_loop (skip : Bool) : ∀ h (n : graph.Node), h ≤ 1024 → Tall g h n →
    «structure».queries.head_loop g skip n ⦃ m => Written g m ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    obtain ⟨e,read,_⟩ := t.sound le
    have whole : Written g n := t.weaken le
    rw [«structure».queries.head_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
    cases eq : e.term
    case Dot m k x o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => ends whole
      | none =>
        cases skip with
        | false => exact ih m (by omega) down
        | true =>
          simp only [↓reduceIte]
          step with plain_tall (by omega) down as ⟨z,ok⟩
          exact ih z (by omega) ok
    all_goals exact returns rfl whole

theorem head_runs {n : graph.Node} (at_ : Written g n) (skip : Bool) :
    «structure».queries.head g n skip ⦃ m => Written g m ⦄ := by
  unfold «structure».queries.head
  refine via (fun m => Written g m) ?_ (fun m ok => head_loop skip 1024 m le_rfl ok)
  cases skip
  · ends at_
  · exact plain_runs at_

theorem path_head_runs {n : graph.Node} (at_ : Written g n) :
    «structure».queries.path_head g n ⦃ m => Written g m ⦄ := head_runs at_ true

private theorem route_loop : ∀ h (n : graph.Node) (x : walk.Pending graph.Node) (m : Nat),
    h + m ≤ 1024 → Tall g h n → Stack (Written g) m x →
    «structure».opens.Facts.path_loop g x n ⦃ a z => Written g a ∧ Stack (Written g) 1024 z ⦄ := by
  intro h
  induction h with
  | zero => intro n _ _ _ t; cases t
  | succ h ih =>
    intro n x m le t stack
    have whole : Written g n := t.weaken (by omega)
    obtain ⟨e,read,_⟩ := whole.sound
    rw [«structure».opens.Facts.path_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => ends ⟨whole,stack.weaken (by omega)⟩
      | none =>
        step with push_runs stack (by have := small_max; omega) whole as ⟨z,ok⟩
        exact ih r z (m+1) (by omega) down ok
    all_goals ends ⟨whole,stack.weaken (by omega)⟩

/-- The head of one open target and the steps after it. -/
theorem route_runs {n : graph.Node} (at_ : Written g n) :
    «structure».opens.Facts.path g n ⦃ a z => Written g a ∧ Stack (Written g) 1024 z ⦄ := by
  unfold «structure».opens.Facts.path
  step with stack_new (Written g) as ⟨x,ok⟩
  exact route_loop 1024 n x 0 le_rfl at_ ok

/-- The member names after the head of a lone row. -/
theorem names_runs (go : graph.Graph → walk.Pending graph.Name → graph.Node →
      Result (walk.Pending graph.Name))
    (step : ∀ x n, go g x n = (do
      let e ← graph.Graph.expr g n
      match e.term with
      | .Dot receiver member _ none _ => do
        let y ← walk.Pending.push x member
        let m ← «structure».plain g receiver
        go g y m
      | _ => .ok x)) : ∀ h (n : graph.Node) (x : walk.Pending graph.Name) (m : Nat),
    h + m ≤ 1024 → Tall g h n → Stack (fun _ => True) m x →
    go g x n ⦃ z => Stack (fun _ => True) 1024 z ⦄ := by
  intro h
  induction h with
  | zero => intro n _ _ _ t; cases t
  | succ h ih =>
    intro n x m le t stack
    obtain ⟨e,read,_⟩ := (t.weaken (by omega) : Tall g 1024 n).sound le_rfl
    rw [step,(Admit.expr_iff ..).mpr read,bind_ok]
    cases eq : e.term
    case Dot r k y o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => ends (stack.weaken (by omega))
      | none =>
        step with push_runs stack (by have := small_max; omega) trivial as ⟨z,ok⟩
        step with plain_tall (by omega) down as ⟨a,low⟩
        exact ih a z (m+1) (by omega) low ok
    all_goals ends (stack.weaken (by omega))

end RustM4.Configured.SourceScheduledSettlement

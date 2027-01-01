import Proofs.M4.SourceScheduledReportsLaid

/-! The steps of the detection walk that only put work aside. The stack is
read as a list, and a body or an expression pays for the steps it adds. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {i : graph.Instance}
  {n : graph.Node}

/-- What a waiting step needs. -/
def Valid (g : graph.Graph) : reports.detection.Step → Prop
  | .Enter x => x.body.val < g.bodies.val.length
  | .Check i => i.val < g.bodies.val.length
  | .Visit n => SourceScheduledResolution.Whole g n
  | .MemberGrace n => SourceScheduledResolution.Whole g n
  | .Children n _ => SourceScheduledResolution.Whole g n
  | .Arguments r _ => ∃ xs, g.rows.val[r.val]? = some xs ∧
      ∀ n ∈ xs.val, SourceScheduledResolution.Whole g n

/-- The steps that a checked body puts aside. -/
def inner (g : graph.Graph) (s : scope.Scopes) (i : Nat) : Nat :=
  ((s.levels.val[i]?.map fun l => l.written.val.length).getD 0) +
    ((g.bodies.val[i]?.map fun a => a.properties.val.length + a.arms.val.length).getD 0)

/-- The places that a step can still need. -/
def breadth (g : graph.Graph) (s : scope.Scopes) : reports.detection.Step → Nat
  | .Check i => 1 + inner g s i.val
  | _ => 1

def breadths (g : graph.Graph) (s : scope.Scopes) (xs : List reports.detection.Step) : Nat :=
  (xs.map (breadth g s)).sum

/-- A list on top of the stack returns below its next element. -/
def over : List reports.detection.Step → Nat
  | .Children _ _ :: _ => 1
  | .Arguments _ _ :: _ => 1
  | _ => 0

theorem over_le (xs : List reports.detection.Step) : over xs ≤ 1 := by
  unfold over
  split <;> omega

/-- What is left to do while no body and no expression is new. -/
def effort (g : graph.Graph) (s : scope.Scopes) : reports.detection.Step → Nat
  | .Check i => 1 + inner g s i.val
  | .Children _ i => 1 + 2 * (Usize.max - i.val)
  | .Arguments _ i => 1 + 2 * (Usize.max - i.val)
  | _ => 1

def efforts (g : graph.Graph) (s : scope.Scopes) (xs : List reports.detection.Step) : Nat :=
  (xs.map (effort g s)).sum

@[simp] theorem breadths_nil : breadths g s [] = 0 := rfl
@[simp] theorem breadths_cons (x xs) : breadths g s (x::xs) = breadth g s x + breadths g s xs := by
  simp [breadths]
@[simp] theorem breadths_append (xs ys) : breadths g s (xs ++ ys) = breadths g s xs + breadths g s ys := by
  simp [breadths]
@[simp] theorem efforts_nil : efforts g s [] = 0 := rfl
@[simp] theorem efforts_cons (x xs) : efforts g s (x::xs) = effort g s x + efforts g s xs := by
  simp [efforts]
@[simp] theorem efforts_append (xs ys) : efforts g s (xs ++ ys) = efforts g s xs + efforts g s ys := by
  simp [efforts]

theorem length_le (xs : List reports.detection.Step) : xs.length ≤ breadths g s xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [breadths_cons,List.length_cons]
    have : 1 ≤ breadth g s x := by unfold breadth; split <;> omega
    omega

theorem entering (xs : List scope.Inner) :
    breadths g s (xs.map .Enter) = xs.length ∧ efforts g s (xs.map .Enter) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih.1,ih.2,breadth,effort,Nat.add_comm]

theorem visiting (xs : List graph.Node) :
    breadths g s (xs.map .Visit) = xs.length ∧ efforts g s (xs.map .Visit) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih.1,ih.2,breadth,effort,Nat.add_comm]

theorem stacked {α : Type} {w : walk.Pending α} {xs : List α} (h : RustM4.Stack w xs) (x : α)
    (room : xs.length < Usize.max) : walk.Pending.push w x ⦃ z => RustM4.Stack z (x::xs) ⦄ := by
  obtain ⟨t,run,more⟩ := h.push x room
  exact returns run more

theorem lowered (i : Usize) : (core.num.Usize.saturating_sub i 1#usize).val = i.val - 1 := by
  rw [RustM3.sub_val]
  rfl

private theorem enter_loop (list : Slice scope.Inner) : ∀ (n : Nat) (i : Usize)
    (k : reports.detection.State) (xs : List reports.detection.Step), i.val = n →
      n ≤ list.val.length → RustM4.Stack k.work xs → xs.length + n ≤ Usize.max →
      reports.detection.State.enter_loop k list i ⦃ z => z = {k with work := z.work} ∧
        RustM4.Stack z.work ((list.val.take n).map .Enter ++ xs) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i k xs zero low stack room
    rw [reports.detection.State.enter_loop.eq_def]
    have : ¬ i > 0#usize := by scalar_tac
    simp only [this,ite_false]
    exact returns rfl ⟨rfl,by simpa using stack⟩
  | succ n ih =>
    intro i k xs size low stack room
    rw [reports.detection.State.enter_loop.eq_def]
    have : i > 0#usize := by scalar_tac
    have next := lowered i
    rw [size,Nat.add_sub_cancel] at next
    obtain ⟨x,read⟩ : ∃ x, list.val[n]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    simp only [this,ite_true,lift,bind_ok,fetch,next,read]
    refine via _ (stacked stack (.Enter x) (by omega)) (fun y pile => ?_)
    obtain ⟨z,run,same,pile⟩ := finishes (ih _ {k with work := y} _ next (by omega) pile
      (by simp; omega))
    refine returns run ⟨same,?_⟩
    have split : list.val.take (n+1) = list.val.take n ++ [x] := by
      rw [List.take_add_one,read]; rfl
    rw [split]
    simpa using pile

theorem entering_runs (list : alloc.vec.Vec scope.Inner) {k : reports.detection.State}
    {xs : List reports.detection.Step} (stack : RustM4.Stack k.work xs)
    (room : xs.length + list.val.length ≤ Usize.max) :
    reports.detection.State.enter k (alloc.vec.Vec.deref list) ⦃ z => z = {k with work := z.work} ∧
      RustM4.Stack z.work (list.val.map .Enter ++ xs) ⦄ := by
  unfold reports.detection.State.enter
  have := enter_loop (alloc.vec.Vec.deref list) list.val.length
    (Slice.len (alloc.vec.Vec.deref list)) k xs (by simp) (by simp) stack room
  simpa using this

/-- Whether a row is the value of an assignment. -/
def assigned (r : scope.Row) : Bool :=
  match r.position with
  | .Assignment => true
  | _ => false

private theorem nodes_loop (rows : alloc.vec.Vec scope.Row) (own : Bool) : ∀ (n : Nat) (i : Usize)
    (k : reports.detection.State) (xs : List reports.detection.Step), i.val = n →
      n ≤ rows.val.length → RustM4.Stack k.work xs →
        xs.length + ((rows.val.take n).filter fun r => assigned r = own).length ≤ Usize.max →
      reports.detection.State.nodes_loop k own rows i ⦃ z => z = {k with work := z.work} ∧
        RustM4.Stack z.work ((((rows.val.take n).filter fun r => assigned r = own).map
          fun r => .Visit r.value) ++ xs) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i k xs zero low stack room
    rw [reports.detection.State.nodes_loop.eq_def]
    have : ¬ i > 0#usize := by scalar_tac
    simp only [this,ite_false]
    exact returns rfl ⟨rfl,by simpa using stack⟩
  | succ n ih =>
    intro i k xs size low stack room
    rw [reports.detection.State.nodes_loop.eq_def]
    have : i > 0#usize := by scalar_tac
    have next := lowered i
    rw [size,Nat.add_sub_cancel] at next
    obtain ⟨x,read⟩ : ∃ x, rows.val[n]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have split : rows.val.take (n+1) = rows.val.take n ++ [x] := by
      rw [List.take_add_one,read]; rfl
    simp only [this,ite_true,lift,bind_ok,fetch,deref_val,next,read]
    refine via (fun b => b = assigned x) ?_ (fun b same => ?_)
    · unfold assigned
      cases x.position <;> exact returns rfl rfl
    subst same
    rw [split,List.filter_append,List.length_append] at room
    rw [split,List.filter_append]
    split
    · next hit =>
      simp only [hit,decide_true,List.filter_cons_of_pos,List.filter_nil,List.length_singleton] at room
      refine via _ (stacked stack (.Visit x.value) (by omega)) (fun y pile => ?_)
      obtain ⟨z,run,same,pile⟩ := finishes (ih _ {k with work := y} _ next (by omega) pile
        (by simp; omega))
      refine returns run ⟨same,?_⟩
      simpa [hit] using pile
    · next miss =>
      obtain ⟨z,run,same,pile⟩ := finishes (ih _ k _ next (by omega) stack (by omega))
      refine returns run ⟨same,?_⟩
      simpa [miss] using pile

/-- The rows of one kind, in their order. -/
theorem nodes_runs {l : scope.Level} (read : s.levels.val[i.val]? = some l) (own : Bool)
    {k : reports.detection.State} {xs : List reports.detection.Step}
    (stack : RustM4.Stack k.work xs) (room : xs.length +
      (l.written.val.filter fun r => assigned r = own).length ≤ Usize.max) :
    reports.detection.State.nodes k s i own ⦃ z => z = {k with work := z.work} ∧
      RustM4.Stack z.work (((l.written.val.filter fun r => assigned r = own).map
        fun r => .Visit r.value) ++ xs) ⦄ := by
  unfold reports.detection.State.nodes
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  have := nodes_loop l.written own l.written.val.length (alloc.vec.Vec.len l.written) k xs (by simp)
    le_rfl stack (by simpa using room)
  simpa using this

end RustM4.Configured.SourceScheduledReports

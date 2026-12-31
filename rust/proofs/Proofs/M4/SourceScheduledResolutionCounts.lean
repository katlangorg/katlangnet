import Proofs.M4.SourceScheduledResolutionTurns

/-! One body counts its votes over a list of reads, may turn them once in each
direction, and compares two orders. All of it returns on stored reads. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».inputs (Votes Vote Direction)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d : Nat}
  {v u : Votes} {m a b : Nat} {i : graph.Instance}

private theorem backward : ∀ (r : Nat) (v : Votes) (i : Usize), i.val ≤ r →
    Tally g v m a b → Placed v →
    Votes.reorder_loop0 v i ⦃ u _j => Turned g v m a b u ⦄ := by
  intro r
  induction r with
  | zero =>
    intro v i le h p
    rw [Votes.reorder_loop0.eq_def]
    rw [ite_eq_right (by scalar_tac)]
    exact returns (x := (v,i)) rfl ⟨h,p,rfl,rfl⟩
  | succ r ih =>
    intro v i le h p
    rw [Votes.reorder_loop0.eq_def]
    split
    case isFalse => exact returns (x := (v,i)) rfl ⟨h,p,rfl,rfl⟩
    next some =>
    refine via _ (sub_runs _ _) (fun j less => ?_)
    have less : j.val ≤ r := by
      rw [less,RustM3.sub_val,show (1#usize : Usize).val = 1 from rfl]
      omega
    simp only [fetch,deref_val,bind_ok]
    cases get : v.original.val[j.val]? with
    | none => exact ih v j less h p
    | some key =>
      dsimp only
      refine via _ (turn_runs .Right _ v h p (p.original key (List.mem_of_getElem? get))
        (fun x _ => (Nat.sub_le _ _).trans (UScalar.hBounds _).le)) (fun u ok => ?_)
      obtain ⟨⟨w,k⟩,run,last⟩ := finishes (ih u j less ok.tally ok.placed)
      exact returns run ⟨last.tally,last.placed,last.size.trans ok.size,
        last.original.trans ok.original⟩

private theorem forward : ∀ (r : Nat) (v : Votes) (i : Usize),
    v.original.val.length ≤ i.val + r → Tally g v m a b → Placed v →
    Votes.reorder_loop1 v i ⦃ fun o => ∃ u, Turned g v m a b u ∧
      o = (u.index,u.values,u.order,u.original) ⦄ := by
  intro r
  induction r with
  | zero =>
    intro v i le h p
    rw [Votes.reorder_loop1.eq_def]
    simp only [fetch,deref_val,bind_ok]
    rw [List.getElem?_eq_none (by omega)]
    exact returns rfl ⟨v,⟨h,p,rfl,rfl⟩,rfl⟩
  | succ r ih =>
    intro v i le h p
    rw [Votes.reorder_loop1.eq_def]
    simp only [fetch,deref_val,bind_ok]
    cases get : v.original.val[i.val]? with
    | none => exact returns rfl ⟨v,⟨h,p,rfl,rfl⟩,rfl⟩
    | some key =>
      dsimp only
      refine via _ (turn_runs .Left _ v h p (p.original key (List.mem_of_getElem? get))
        (fun x _ => (Nat.sub_le _ _).trans (UScalar.hBounds _).le)) (fun u ok => ?_)
      refine via _ (add_runs _ _) (fun j next => ?_)
      have low := (List.getElem?_eq_some_iff.mp get).choose
      have size : v.original.val.length ≤ Usize.max := v.original.property
      have one : (1#usize : Usize).val = 1 := rfl
      have next : j.val = i.val + 1 := by
        rw [next,RustM3.add_val _ _ (by omega),one]
      obtain ⟨o,run,w,last,eq⟩ :=
        finishes (ih u j (by rw [ok.original]; omega) ok.tally ok.placed)
      exact returns run ⟨w,⟨last.tally,last.placed,last.size.trans ok.size,
        last.original.trans ok.original⟩,eq⟩

theorem reorder_runs (h : Tally g v m a b) (p : Placed v) :
    Votes.reorder v ⦃ u => Tally g u m a b ⦄ := by
  unfold Votes.reorder
  refine via _ (backward _ v _ le_rfl h p) (fun ⟨u,i⟩ ok => ?_)
  refine via _ (forward _ u i (Nat.le_add_left _ _) ok.tally ok.placed) (fun o ok => ?_)
  obtain ⟨w,last,rfl⟩ := ok
  exact returns rfl last.tally

theorem undecided_runs (h : Held g f) {n : graph.Node} (at_ : Written g n) :
    «structure».inputs.Facts.undecided f g n ⦃ _b => True ⦄ := by
  unfold «structure».inputs.Facts.undecided
  refine via _ (truly (expr_runs at_)) (fun e _ => ?_)
  have look := truly (reference_runs h at_)
  repeat' first
    | with_reducible exact returns rfl trivial
    | with_reducible exact look
    | with_reducible exact intrinsic_runs f _
    | with_reducible refine via (fun _ => True) ?_ (fun _ _ => ?_)
    | split

theorem counted_runs (q : Ground g s d) (h : Held g f) {n : graph.Node} (at_ : Written g n) :
    «structure».inputs.Facts.counted f g s i n ⦃ o => ∀ x, o = some x → x.first = n ⦄ := by
  unfold «structure».inputs.Facts.counted
  refine via _ (expr_runs at_) (fun e _ => ?_)
  cases term : e.term
  case Read word =>
    dsimp only
    refine via _ (truly (site_reads s n)) (fun o _ => ?_)
    cases o with
    | none => exact returns rfl (by simp)
    | some r =>
      dsimp only
      split
      · exact returns rfl (by simp)
      refine via _ (truly (reference_runs h at_)) (fun x _ => ?_)
      refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
      split
      case isFalse => exact returns rfl (by simp)
      refine via _ (fallback_runs q n) (fun guard ok => ?_)
      cases guard with
      | none => exact returns rfl (by rintro x ⟨⟩; rfl)
      | some edge =>
        dsimp only
        refine via _ (truly (reference_runs h (ok edge rfl))) (fun y _ => ?_)
        refine via (fun _ : Bool => True) (by choices) (fun b _ => ?_)
        split
        · exact returns rfl (by rintro x ⟨⟩; rfl)
        split
        · exact returns rfl (by rintro x ⟨⟩; rfl)
        refine via _ (undecided_runs h (ok edge rfl)) (fun b _ => ?_)
        split
        · exact returns rfl (by rintro x ⟨⟩; rfl)
        · exact returns rfl (by simp)
  all_goals exact returns rfl (by simp)

private theorem tally_loop (q : Ground g s d) (h : Held g f) (i : graph.Instance)
    {left right : graph.Node → Nat} (marks : ∀ n, Marked g s n (left n) (right n)) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (v : Votes) (m a b : Nat), Rest it xs →
      (∀ n ∈ xs, Written g n) → Tally g v m a b → Placed v → m + xs.length ≤ Usize.max →
      a + (xs.map left).sum ≤ Usize.max → b + (xs.map right).sum ≤ Usize.max →
      «structure».inputs.Facts.tally_loop it f g s i v
        ⦃ u => ∃ a b, Tally g u (m + xs.length) a b ∧ Placed u ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v m a b pending _ tally p _ _ _
    rw [«structure».inputs.Facts.tally_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨a,b,by simpa using tally,p⟩
  | cons n ns ih =>
    intro it v m a b pending written tally p room one two
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have at_ := written n List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons] at one two room ⊢
    have rest : ∀ u a' b', Tally g u (m+1) a' b' → Placed u → a' ≤ a + left n →
        b' ≤ b + right n → «structure».inputs.Facts.tally_loop next f g s i u
          ⦃ u => ∃ a b, Tally g u (m + (ns.length+1)) a b ∧ Placed u ⦄ := by
      intro u a' b' ok p le ge
      have := ih next u (m+1) a' b' later
        (fun x hit => written x (List.mem_cons_of_mem _ hit)) ok p (by omega) (by omega) (by omega)
      rwa [show m + 1 + ns.length = m + (ns.length+1) by omega] at this
    rw [«structure».inputs.Facts.tally_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (counted_runs q h at_) (fun o ok => ?_)
    cases o with
    | none =>
      exact rest v a b (tally.weaken (Nat.le_succ m) le_rfl le_rfl) p (Nat.le_add_right _ _)
        (Nat.le_add_right _ _)
    | some x =>
      obtain ⟨word,first,guard⟩ := x
      obtain rfl : first = n := ok _ rfl
      exact via _ (counted_vote q tally p (by omega) at_ (marks first) (by omega) (by omega) word
        guard) (fun u ok => rest u _ _ ok.1 ok.2 le_rfl le_rfl)

/-- The votes of a list of stored reads whose marks fit into the counters. -/
theorem tally_runs (q : Ground g s d) (h : Held g f) (i : graph.Instance)
    {left right : graph.Node → Nat} (marks : ∀ n, Marked g s n (left n) (right n))
    (ns : alloc.vec.Vec graph.Node) (written : ∀ n ∈ ns.val, Written g n)
    (one : (ns.val.map left).sum ≤ Usize.max) (two : (ns.val.map right).sum ≤ Usize.max) :
    «structure».inputs.Facts.tally f g s i (alloc.vec.Vec.deref ns)
      ⦃ v => ∃ a b, Tally g v ns.val.length a b ∧ Placed v ⦄ := by
  obtain ⟨t,new,good,none⟩ := Ownership.empty Usize
  unfold «structure».inputs.Facts.tally «structure».inputs.Votes.new
  simp only [new,bind_ok]
  refine via _ (iter_runs ns) (fun it pending => ?_)
  have start : Tally g ⟨t,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ 0 0 0 := by
    constructor <;> simp [none,good]
  have fits : ns.val.length ≤ Usize.max := ns.property
  have run := tally_loop q h i marks _ it _ 0 0 0 pending written start
    ⟨by simp,by simp⟩ (by omega) (by omega) (by omega)
  simpa using run

theorem agrees_runs {n a' b' : Nat} (h : Tally g v m a b) (k : Tally g u n a' b') :
    Votes.agrees v u ⦃ _b => True ⦄ := by
  have loop : ∀ (xs : List Usize) (it : Cursor Usize) (same : Bool), Rest it.iter xs →
      it.count.val + xs.length ≤ Usize.max → (∀ x ∈ xs, x.val < v.values.val.length) →
      Votes.agrees_loop it v.index v.values v.order v.original u same ⦃ _b => True ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro it same pending _ _
      rw [Votes.agrees_loop.eq_def,last pending,bind_ok]
      exact returns rfl trivial
    | cons x xs ih =>
      intro it same pending room low
      obtain ⟨next,get,later,count⟩ := advance pending room
      simp only [List.length_cons] at room
      have go := fun e => ih next e later (by omega)
        (fun y hit => low y (List.mem_cons_of_mem _ hit))
      rw [Votes.agrees_loop.eq_def,get,bind_ok]
      simp only [uncurry_apply_pair,fetch,deref_val,bind_ok]
      cases at_ : u.order.val[it.count.val]? with
      | none => exact go same
      | some key =>
        dsimp only
        refine via _ (vote_runs (v := v) (low x List.mem_cons_self)) (fun w _ => ?_)
        refine via _ (vote_runs (k.listed key (List.mem_of_getElem? at_))) (fun w' _ => ?_)
        split
        · exact go false
        · exact go same
  unfold Votes.agrees
  refine via _ (iter_runs v.order) (fun it pending => ?_)
  refine via (fun c : Cursor Usize => c.iter = it ∧ c.count = 0#usize) (returns rfl ⟨rfl,rfl⟩)
    (fun c start => ?_)
  exact loop _ c true (by rw [start.1]; exact pending) (by rw [start.2]; simp) h.listed

theorem movable_runs (q : Ground g s d) (h : Held g f) (low : i.val < g.bodies.val.length) :
    «structure».inputs.Facts.movable f g s i ⦃ _b => True ⦄ := by
  have loop : ∀ (xs : List graph.Node) (it : Iter graph.Node) (settled : Bool), Rest it xs →
      (∀ n ∈ xs, Written g n) →
      «structure».inputs.Facts.movable_loop it f g s settled ⦃ _b => True ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro it settled pending _
      rw [«structure».inputs.Facts.movable_loop.eq_def,exhausted pending,bind_ok]
      exact returns rfl trivial
    | cons x xs ih =>
      intro it settled pending written
      obtain ⟨next,get,later⟩ := RustM2.more pending
      have go := fun e => ih next e later (fun y hit => written y (List.mem_cons_of_mem _ hit))
      rw [«structure».inputs.Facts.movable_loop.eq_def,get,bind_ok]
      simp only [uncurry_apply_pair]
      refine via _ (undecided_runs h (written x List.mem_cons_self)) (fun b _ => ?_)
      split
      · refine via _ (truly (site_reads s x)) (fun o _ => ?_)
        cases o with
        | none => exact go settled
        | some r =>
          dsimp only
          split
          · exact go settled
          · exact go false
      · exact go settled
  unfold «structure».inputs.Facts.movable
  refine via _ (truly (summary_runs h low)) (fun x _ => ?_)
  refine via _ (level_runs q low) (fun l ok => ?_)
  refine via _ (iter_runs l.occurrences) (fun it pending => ?_)
  exact loop _ it _ pending ok.2

end RustM4.Configured.SourceScheduledResolution

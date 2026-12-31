import Proofs.M4.SourceScheduledSettlementGuard
import Proofs.M4.SourceScheduledSettlementProject
import Proofs.M4.SourceScheduledSettlementTransport
import Proofs.M4.SourceScheduledSettlementVotes

/-! Detection counts the votes of one body. Every read of the body's level
votes once, so every table that a vote fills stays below the number of
recorded expressions. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d : Nat}
  {v : «structure».inputs.Votes} {m a b a' b' : Nat} {key : Usize}

private theorem record_runs (q : Ground g s d) (h : Tally g v m a b) (room : m < Usize.max)
    {n : graph.Node} (at_ : Written g n) (marks : Marked g s n a' b')
    (one : a + a' ≤ Usize.max) (two : b + b' ≤ Usize.max) (word : graph.Name)
    (guard : Option graph.Node) (enabled : Option Bool) :
    «structure».inputs.Votes.record v g s ⟨word,n,guard⟩ enabled
      ⦃ u => Tally g u (m+1) (a+a') (b+b') ⦄ := by
  unfold «structure».inputs.Votes.record
  refine via _ (id_runs h word room) (fun ⟨key,u⟩ ok => ?_)
  obtain ⟨tally,low,order,original⟩ := ok
  have wide := tally.weaken le_rfl (Nat.le_add_right a a') (Nat.le_add_right b b')
  refine via (fun r => r.1 = u) (by
    rcases enabled with _ | _ | _
    · exact returns (x := (u,false)) rfl rfl
    · exact returns (x := (u,true)) (by simp) rfl
    · exact returns (x := (u,false)) (by simp) rfl) (fun ⟨u',skip⟩ same => ?_)
  obtain rfl : u' = u := same
  simp only [uncurry_apply_pair]
  cases skip with
  | true => ends wide
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    split
    · refine via _ (vote_edit low) (fun ⟨w,back⟩ ok => ?_)
      obtain ⟨old,rfl⟩ := ok
      have mem := List.mem_of_getElem? old
      exact returns rfl (wide.write le_rfl le_rfl (wide.marks w mem).1 (wide.marks w mem).2
        (wide.first w mem))
    refine via _ (vote_runs low) (fun w old => ?_)
    refine via (fun y => Tally g y (m+1) a b ∧ key.val < y.values.val.length) ?_
      (fun y ok => marks_runs q marks y a b ok.1 ok.2 one two)
    cases blank : core.option.Option.is_none w.first with
    | false => exact returns rfl ⟨tally,low⟩
    | true =>
      obtain ⟨o,push,eq⟩ := RustM2.push u'.order key (by rw [order]; exact h.order.trans_lt room)
      obtain ⟨p,again,same⟩ := RustM2.push u'.original key
        (by rw [original]; exact h.original.trans_lt room)
      have next : Tally g {u' with order := o, original := p} (m+1) a b := by
        refine ⟨tally.index,tally.keys,tally.size,tally.values,?_,?_,?_,tally.marks,tally.first⟩
        · have := h.order
          simp only [eq,order,List.length_append,List.length_singleton]
          omega
        · have := h.original
          simp only [same,original,List.length_append,List.length_singleton]
          omega
        · intro x hit
          simp only [eq,List.mem_append,List.mem_singleton] at hit
          rcases hit with old | rfl
          · exact tally.listed x old
          · exact low
      obtain ⟨⟨x,back⟩,edit,known,rfl⟩ :=
        finishes (vote_edit (v := {u' with order := o, original := p}) low)
      have mem := List.mem_of_getElem? known
      simp only [↓reduceIte,push,again,bind_ok,edit,uncurry_apply_pair]
      refine returns rfl ⟨next.write le_rfl le_rfl (next.marks x mem).1 (next.marks x mem).2 ?_,?_⟩
      · intro y hit
        cases hit
        exact at_.low
      · simpa [RustM3.write_val] using low

private theorem votes_loop (q : Ground g s d) (h : Held g f) (i : graph.Instance)
    {left right : graph.Node → Nat} (marks : ∀ n, Marked g s n (left n) (right n)) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (v : «structure».inputs.Votes) (m a b : Nat)
      (runtime : Option Bool), Rest it xs → (∀ n ∈ xs, Written g n) → Tally g v m a b →
      m + xs.length ≤ Usize.max → a + (xs.map left).sum ≤ Usize.max →
      b + (xs.map right).sum ≤ Usize.max →
      «structure».inputs.Facts.votes_loop it f g s i v runtime
        ⦃ u => ∃ a b, Tally g u (m + xs.length) a b ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v m a b runtime pending _ tally _ _ _
    rw [«structure».inputs.Facts.votes_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨a,b,by simpa using tally⟩
  | cons n ns ih =>
    intro it v m a b runtime pending written tally room one two
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have at_ := written n List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons] at one two room ⊢
    have rest : ∀ u a' b', Tally g u (m+1) a' b' → a' ≤ a + left n → b' ≤ b + right n →
        «structure».inputs.Facts.votes_loop next f g s i u runtime
          ⦃ u => ∃ a b, Tally g u (m + (ns.length+1)) a b ⦄ := by
      intro u a' b' ok le ge
      have := ih next u (m+1) a' b' runtime later
        (fun x hit => written x (List.mem_cons_of_mem _ hit)) ok (by omega) (by omega) (by omega)
      rwa [show m + 1 + ns.length = m + (ns.length+1) by omega] at this
    have skip := rest v a b (tally.weaken (Nat.le_succ m) le_rfl le_rfl) (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)
    rw [«structure».inputs.Facts.votes_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (expr_runs at_) (fun e _ => ?_)
    cases term : e.term
    case Read word =>
      dsimp only
      refine via _ (site_reads s n) (fun o _ => ?_)
      cases o with
      | none => exact skip
      | some r =>
        dsimp only
        split
        · exact skip
        refine via _ (fallback_runs q n) (fun guard ok => ?_)
        refine via _ (participates_runs h at_ ok) (fun enabled _ => ?_)
        refine via (fun r => r.1 = next) (by cases runtime <;> exact returns rfl rfl)
          (fun ⟨next',decided⟩ same => ?_)
        obtain rfl : next' = next := same
        simp only [uncurry_apply_pair]
        refine via (fun _ => True) (by split <;> exact returns rfl trivial) (fun enabled _ => ?_)
        refine via (fun _ => True) (by
          repeat' first
            | with_reducible exact returns rfl trivial
            | with_reducible refine via (fun _ => True) ?_ (fun _ _ => ?_)
            | split) (fun enabled _ => ?_)
        exact via _ (record_runs q tally (by omega) at_ (marks n) (by omega) (by omega) word guard
          enabled) (fun u ok => rest u _ _ ok le_rfl le_rfl)
    all_goals exact skip

/-- All reads of one body vote. -/
theorem votes_runs (q : Ground g s d) (w : Weighed g s) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) :
    «structure».inputs.Facts.votes f g s i ⦃ v => ∃ a b, Tally g v (span s i) a b ⦄ := by
  obtain ⟨left,right,marks,small⟩ := w
  obtain ⟨t,new,good,none⟩ := Ownership.empty Usize
  unfold «structure».inputs.Facts.votes «structure».inputs.Votes.new
  simp only [new,bind_ok]
  refine via _ (referenced_runs q h inside) (fun runtime _ => ?_)
  refine via _ (level_runs q inside) (fun l ok => ?_)
  obtain ⟨read,written⟩ := ok
  refine via _ (iter_runs l.occurrences) (fun it pending => ?_)
  obtain ⟨one,two⟩ := small l (List.mem_of_getElem? read)
  have start : Tally g ⟨t,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ 0 0 0 := by
    constructor <;> simp [none,good]
  have fits : l.occurrences.val.length ≤ Usize.max := l.occurrences.property
  have run := votes_loop q h i marks _ it _ 0 0 0 runtime pending written start (by omega)
    (by omega) (by omega)
  simpa [span,read] using run

/-- The undecided names are only copied. -/
theorem unknown_runs (v : «structure».inputs.Votes) :
    «structure».inputs.Votes.unknown v ⦃ _u => True ⦄ := by
  have loop : ∀ (xs : List «structure».inputs.Vote) (it : Iter «structure».inputs.Vote)
      (ys : alloc.vec.Vec graph.Name), Rest it xs → ys.val.length + xs.length ≤ Usize.max →
      «structure».inputs.Votes.unknown_loop it ys ⦃ _u => True ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro it ys pending _
      rw [«structure».inputs.Votes.unknown_loop.eq_def,exhausted pending,bind_ok]
      exact returns rfl trivial
    | cons x xs ih =>
      intro it ys pending room
      obtain ⟨next,get,later⟩ := RustM2.more pending
      simp only [List.length_cons] at room
      have skip := ih next ys later (by omega)
      rw [«structure».inputs.Votes.unknown_loop.eq_def,get,bind_ok]
      simp only [uncurry_apply_pair]
      split
      · split
        · obtain ⟨zs,push,eq⟩ := RustM2.push ys x.name (by omega)
          rw [push,bind_ok]
          exact ih next zs later (by simp only [eq,List.length_append,List.length_singleton]; omega)
        · exact skip
      · exact skip
  unfold «structure».inputs.Votes.unknown
  refine via _ (iter_runs v.values) (fun it pending => ?_)
  have fits : v.values.val.length ≤ Usize.max := v.values.property
  exact loop _ it _ pending (by simp)

/-- The chosen inputs are stored reads, at most one for every vote. -/
theorem chosen_runs (h : Tally g v m a b) :
    «structure».inputs.Votes.chosen v ⦃ ys => (∀ y ∈ ys.val, y.first.val < g.nodes.val.length) ∧
      ys.val.length ≤ m ⦄ := by
  have loop : ∀ (xs : List Usize) (it : Iter Usize) (ys : alloc.vec.Vec «structure».Input),
      Rest it xs → (∀ x ∈ xs, x.val < v.values.val.length) →
      (∀ y ∈ ys.val, y.first.val < g.nodes.val.length) → ys.val.length + xs.length ≤ m →
      m ≤ Usize.max ∨ ys.val.length + xs.length ≤ Usize.max →
      «structure».inputs.Votes.chosen_loop it v.index v.values v.order v.original ys
        ⦃ zs => (∀ y ∈ zs.val, y.first.val < g.nodes.val.length) ∧ zs.val.length ≤ m ⦄ := by
    intro xs
    induction xs with
    | nil =>
      intro it ys pending _ stored few _
      rw [«structure».inputs.Votes.chosen_loop.eq_def,exhausted pending,bind_ok]
      exact returns rfl ⟨stored,by simpa using few⟩
    | cons x xs ih =>
      intro it ys pending listed stored few room
      obtain ⟨next,get,later⟩ := RustM2.more pending
      simp only [List.length_cons] at few room
      have rest := fun x hit => listed x (List.mem_cons_of_mem _ hit)
      rw [«structure».inputs.Votes.chosen_loop.eq_def,get,bind_ok]
      simp only [uncurry_apply_pair]
      refine via _ (vote_runs (v := v) (listed x List.mem_cons_self)) (fun w old => ?_)
      cases first : w.first with
      | none => exact ih next ys later rest stored (by omega) (by omega)
      | some y =>
        obtain ⟨zs,push,eq⟩ := RustM2.push ys y (by omega)
        dsimp only
        rw [push,bind_ok]
        refine ih next zs later rest ?_ ?_ ?_
        · intro z hit
          simp only [eq,List.mem_append,List.mem_singleton] at hit
          rcases hit with old' | rfl
          · exact stored z old'
          · exact h.first w (List.mem_of_getElem? old) _ first
        all_goals
          simp only [eq,List.length_append,List.length_singleton]
          omega
  unfold «structure».inputs.Votes.chosen
  refine via _ (iter_runs v.order) (fun it pending => ?_)
  have fits : v.order.val.length ≤ Usize.max := v.order.property
  exact loop _ it _ pending h.listed (by simp) (by simpa using h.order) (.inr (by simp))

end RustM4.Configured.SourceScheduledSettlement

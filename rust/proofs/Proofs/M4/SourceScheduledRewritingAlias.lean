import Proofs.M4.SourceScheduledRewritingCarry

/-! The alias step of one rewritten body. Its last form is read from the
loaded facts, and only the kind and the output of the body change. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly)
open scoped SourceScheduledResolution

variable {b g h k : graph.Graph} {m u v : overlay.Map} {n o : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j z e d : Nat} {s : signature.Selection}
  {sc : scope.Scopes} {f : «structure».Facts} {id : graph.Instance}

/-- Every chain of plain receivers ends. -/
def Falls (g : graph.Graph) : Prop := ∃ rank : Nat → Nat, ∀ (i : Nat) e q l o k,
  g.nodes.val[i]? = some e → e.term = .Dot q l o none k → rank q.val < rank i

/-- New expressions name smaller receivers, so the chains of a longer program end as well. -/
theorem State.falls (p : State Q h x y m g i r c) (base : Inside h) (old : Falls h) : Falls g := by
  obtain ⟨rank,down⟩ := old
  let n := h.nodes.val.length
  let top := ((List.range n).map rank).sum
  have most : ∀ q, q < n → rank q ≤ top := fun q low =>
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_range.mpr low))
  refine ⟨fun i => if i < n then rank i else top + i + 1,fun i e q l o k read dot => ?_⟩
  by_cases low : i < n
  · have same : h.nodes.val[i]? = some e := by
      have := List.getElem?_eq_getElem low
      rw [this,← read]
      exact (p.under.read this).symm
    have small : q.val < n := by
      have ok := base.terms e (List.mem_of_getElem? same)
      rw [dot] at ok
      cases ok with
      | ordinary ok => exact ok.1
    simp only [low,small,↓reduceIte]
    exact down i e q l o k same dot
  · have less := p.sinks i e (by omega) read q l o k dot
    simp only [low,↓reduceIte]
    split
    · have := most q.val (by assumption)
      omega
    · omega

private theorem supplied_loop (falls : Falls g) (inside : Inside g) (low : n.val < g.nodes.val.length) :
    rewrite.supplied_loop g n ⦃ m => m.val < g.nodes.val.length ⦄ := by
  obtain ⟨rank,down⟩ := falls
  suffices all : ∀ N (n : graph.Node), rank n.val < N → n.val < g.nodes.val.length →
      rewrite.supplied_loop g n ⦃ m => m.val < g.nodes.val.length ⦄ from all _ n (Nat.lt_succ_self _) low
  intro N
  induction N with
  | zero => intro n bad; omega
  | succ N ih =>
    intro n small low
    obtain ⟨e,read,run⟩ := expr_known low
    rw [rewrite.supplied_loop.eq_def,run,bind_ok]
    cases kind : e.term with
    | Dot q l o w k =>
      cases w with
      | some _ => exact returns rfl low
      | none =>
        have less := down n.val e q l o k read kind
        have ok := inside.terms e (List.mem_of_getElem? read)
        rw [kind] at ok
        cases ok with
        | ordinary ok => exact ih q (by omega) ok.1
    | _ => exact returns rfl low

theorem supplied_ends (p : State Q h x y m g i r c) (base : Inside h) (falls : Falls h)
    (low : n.val < g.nodes.val.length) : rewrite.supplied g m n ⦃ _b => True ⦄ := by
  unfold rewrite.supplied
  refine via _ (supplied_loop (p.falls base falls) p.inside low) (fun q small => ?_)
  obtain ⟨e,_,run⟩ := expr_known small
  rw [run,bind_ok]
  refine via (fun _ => True) (by cases e.term <;> exact returns rfl trivial) (fun a _ => ?_)
  obtain ⟨start,w⟩ := a
  simp only [uncurry_apply_pair]
  split
  · exact returns rfl trivial
  obtain ⟨a,_,run⟩ := at_runs' (p.placed.length ▸ low : n.val < m.places.val.length)
  rw [run,bind_ok]
  choices

private theorem recovered_over (over : Under b g) (q : Known b sc f) {m : graph.Member}
    (low : m.val < b.members.val.length) :
    «structure».Facts.recovered_member f g m ⦃ z => z.val < b.members.val.length ⦄ := by
  unfold «structure».Facts.recovered_member scope.Index.len
  rw [bind_ok]
  split
  · refine via (fun _ => True) (truly (property_over over q.ground low)) (fun p _ => ?_)
    refine via _ (index_runs q.recovered.1 p.owner p.name) (fun o hit => ?_)
    cases o with
    | none => exact returns rfl low
    | some last => exact returns rfl (q.recovered.2 last (entry_mem (hit last rfl)))
  · exact returns rfl low

theorem completed_over (over : Under b g) (q : Known b sc f) (low : id.val < b.bodies.val.length)
    {first : «structure».Endpoint} (ok : Ended b first) :
    rewrite.completed g f id first ⦃ e => Ended b e ⦄ := by
  unfold rewrite.completed
  refine via _ (SourceScheduledResolution.lone_runs q.held low) (fun o known => ?_)
  cases o with
  | none => exact returns rfl ok
  | some row =>
    dsimp only
    refine via _ (reference_runs q.held (known row rfl)) (fun w good => ?_)
    have found := good.2.resolution
    cases eq : w.resolution <;> rw [eq] at found <;> try exact returns rfl ok
    dsimp only
    refine via _ (recovered_over over q found) (fun last low' => ?_)
    split
    · refine via _ (property_over over q.ground low') (fun p inside => ?_)
      refine via _ (summary_runs q.held inside) (fun w good => ?_)
      exact returns rfl good.2.endpoint
    · exact returns rfl ok

private theorem late_ends (over : Under b g) (inner : Inside g) (q : Known b sc f)
    (choose : Elected h s) (lists : Reads h g) (count : h.bodies.val.length = b.bodies.val.length)
    (low : id.val < b.bodies.val.length) : (do
      let (l,_) ← «structure».queries.Facts.formation f g id
      let b1 ← match l with
        | .Pending => .ok false
        | .Calculation => .ok false
        | .Runtime _ => .ok true
        | .Target _ => .ok false
      if b1 then do
        let o ← signature.seal.Selection.contract s id
        let b2 ← match o with
          | none => .ok false
          | some ps => do
            let s ← graph.Graph.items g ps
            let b3 ← core.slice.Slice.is_empty s
            if b3 then .ok false else .ok true
        .ok (¬ b2)
      else .ok false) ⦃ _b => True ⦄ := by
  obtain ⟨⟨l,w⟩,run,_⟩ := finishes (formation_over over inner q.ground q.held low)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  refine via (fun _ => True) (by cases l <;> exact returns rfl trivial) (fun c _ => ?_)
  split
  · refine via _ (contract_ends choose (count ▸ low)) (fun o known => ?_)
    refine via (fun _ => True) ?_ (fun c' _ => returns rfl trivial)
    cases o with
    | none => exact returns rfl trivial
    | some ps =>
      obtain ⟨v,_,_,run⟩ := lists.items (known ps rfl)
      dsimp only
      rw [run,bind_ok]
      refine via (fun _ => True) (returns rfl trivial) (fun c' _ => ?_)
      split <;> exact returns rfl trivial
  · exact returns rfl trivial

theorem runtime_ends (over : Under b g) (inner : Inside g) (q : Known b sc f)
    (choose : Elected h s) (lists : Reads h g) (count : h.bodies.val.length = b.bodies.val.length)
    {w : «structure».Endpoint} (ok : Ended b w) : rewrite.runtime g f s w ⦃ _b => True ⦄ := by
  unfold rewrite.runtime
  cases w with
  | Pending => exact returns rfl trivial
  | Refused => exact returns rfl trivial
  | Body i => exact late_ends over inner q choose lists count ok
  | Runtime i => exact late_ends over inner q choose lists count ok

theorem directive_ends (over : Under b g) (q : Known b sc f) (low : id.val < b.bodies.val.length) :
    rewrite.directive g f id ⦃ _b => True ⦄ := by
  unfold rewrite.directive
  refine via _ (SourceScheduledResolution.lone_runs q.held low) (fun o known => ?_)
  cases o with
  | none => exact returns rfl trivial
  | some row =>
    dsimp only
    refine via _ (plain_over over (known row rfl)) (fun n at_ => ?_)
    refine via _ (truly (reference_runs q.held at_)) (fun w _ => ?_)
    choices

theorem unbraced_ends (inner : Inside g) (low : id.val < g.bodies.val.length) :
    «structure».unbraced g id ⦃ _b => True ⦄ := by
  have read := List.getElem?_eq_getElem low
  unfold «structure».unbraced
  rw [(Admit.body_iff ..).mpr read,bind_ok]
  split
  · exact returns rfl trivial
  dsimp only
  split
  case isFalse => exact returns rfl trivial
  refine via (fun _ => True) (returns rfl trivial) (fun c _ => ?_)
  split
  · unfold graph.Graph.bundle_items
    simp only [fetch,deref_val]
    rw [List.getElem?_eq_getElem (inner.bodies _ (List.getElem_mem low)).1]
    simp only [bind_ok]
    exact returns rfl trivial
  · exact returns rfl trivial

/-- The two edits of one alias. -/
private theorem State.aliased (p : State Q h x y m g i r c) {a : graph.Algorithm}
    (read : g.bodies.val[id.val]? = some a) (low : n.val < g.nodes.val.length) (w v : Bool) : (do
      let (a1,back) ← graph.Graph.edit g id
      let g1 := back {a1 with kind := .Alias n w v}
      let (a2,back1) ← graph.Graph.edit g1 id
      .ok (back1 {a2 with output := 0#usize})) ⦃ k => State Q h x y m k i r c ∧
        Shifts m g m k ⦄ := by
  have ok := p.inside.bodies a (List.mem_of_getElem? read)
  rw [Lowering.edit read,bind_ok]
  simp only [uncurry_apply_pair]
  let a1 : graph.Algorithm := {a with kind := .Alias n w v}
  obtain ⟨p1,under⟩ := p.edit (z := a1) read rfl
    ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,low,ok.2.2.2.2.2⟩
  have here := (List.getElem?_eq_some_iff.mp read).choose
  have again : (Lowering.put g id a1).bodies.val[id.val]? = some a1 := by
    change (RustM3.write g.bodies id a1).val[id.val]? = some a1
    rw [RustM3.write_val,List.getElem?_set_self here]
  have ok1 := p1.inside.bodies a1 (List.mem_of_getElem? again)
  rw [Lowering.edit again,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨p2,under'⟩ := p1.edit (z := {a1 with output := 0#usize}) again rfl
    ⟨ok1.1,Nat.zero_lt_of_lt ok1.1,ok1.2.2.1,ok1.2.2.2.1,ok1.2.2.2.2.1,ok1.2.2.2.2.2⟩
  exact returns rfl ⟨p2,under.trans under',rfl,rfl,.refl m⟩

/-- The alias step returns and keeps the tables. -/
theorem alias_runs (q : Known b sc f) (over : Under b h) (choose : Elected h s) (lists : Reads h g)
    (base : Inside h) (falls : Falls h) (p : State Q h x y m g i r c)
    (low : id.val < h.bodies.val.length) :
    rewrite.alias g m f s id ⦃ k => State Q h x y m k i r c ∧ Shifts m g m k ⦄ := by
  have keep : (Result.ok g) ⦃ k => State Q h x y m k i r c ∧ Shifts m g m k ⦄ :=
    returns rfl ⟨p,.refl m g⟩
  have over' := over.trans p.under
  have low1 : id.val < b.bodies.val.length := over.count ▸ low
  have low2 : id.val < g.bodies.val.length := by rw [p.under.count]; exact low
  have read := List.getElem?_eq_getElem low2
  generalize g.bodies.val[id.val] = a at read
  have ok := p.inside.bodies a (List.mem_of_getElem? read)
  unfold rewrite.alias
  obtain ⟨⟨l,w⟩,run,ends⟩ := finishes (formation_over over' p.inside q.ground q.held low1)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  rw [(Admit.body_iff ..).mpr read,bind_ok]
  have row := List.getElem?_eq_getElem ok.2.1
  refine via _ (only_known row) (fun o known => ?_)
  cases o with
  | none => exact keep
  | some target =>
    have at_ : target.val < g.nodes.val.length :=
      p.inside.rows _ (List.getElem_mem ok.2.1) target (known target rfl)
    dsimp only
    refine via (fun _ => True) ?_ (fun opened _ => ?_)
    · cases l with
      | Runtime _ => exact supplied_ends p base falls at_
      | _ => exact returns rfl trivial
    split
    case isFalse => exact keep
    obtain ⟨v,_,_,run⟩ := lists.items (by rw [← lists.patterns]; exact ok.2.2.1)
    rw [run,bind_ok]
    refine via (fun _ => True) (returns rfl trivial) (fun empty _ => ?_)
    split
    case isFalse => exact keep
    refine via _ (completed_over over' q low1 ends) (fun last good => ?_)
    refine via _ (runtime_ends over' p.inside q choose lists over.count good) (fun late _ => ?_)
    split
    · refine via _ (directive_ends over' q low1) (fun c1 _ => ?_)
      split
      · exact keep
      refine via _ (unbraced_ends p.inside low2) (fun c2 _ => ?_)
      exact p.aliased read at_ c2 late
    · refine via (fun _ => True) (by cases w <;> exact returns rfl trivial) (fun c1 _ => ?_)
      split
      · exact keep
      refine via _ (directive_ends over' q low1) (fun c2 _ => ?_)
      split
      · exact keep
      refine via _ (unbraced_ends p.inside low2) (fun c3 _ => ?_)
      exact p.aliased read at_ c3 late

end RustM4.Configured.SourceScheduledRewriting

import Proofs.M4.SourceRenewingBodies
import Proofs.M4.SourceScheduledRewritingAlias

/-! The alias step of one rewritten body. It changes only the kind and the output of the body, so the
expressions and the rows stay. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting
open scoped SourceScheduledResolution

variable {b g h k : graph.Graph} {m u v : overlay.Map} {n o : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j d : Nat} {s : signature.Selection}
  {sc : scope.Scopes} {f : «structure».Facts} {id : graph.Instance} {mt : budget.Meter}

private theorem late_ends (over : Under b g) (inner : Inside g) (q : Known b sc f)
    (choose : Elected h s) (lists : Views h g) (count : h.bodies.val.length = b.bodies.val.length)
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

private theorem runtime_ends (over : Under b g) (inner : Inside g) (q : Known b sc f)
    (choose : Elected h s) (lists : Views h g) (count : h.bodies.val.length = b.bodies.val.length)
    {w : «structure».Endpoint} (ok : Ended b w) : rewrite.runtime g f s w ⦃ _b => True ⦄ := by
  unfold rewrite.runtime
  cases w with
  | Pending => exact returns rfl trivial
  | Refused => exact returns rfl trivial
  | Body i => exact late_ends over inner q choose lists count ok
  | Runtime i => exact late_ends over inner q choose lists count ok

/-- The two edits of one alias. -/
private theorem aliased (p : State Q h x y m g i r c) {a : graph.Algorithm}
    (read : g.bodies.val[id.val]? = some a) (low : n.val < g.nodes.val.length) (w v : Bool) : (do
      let (a1,back) ← graph.Graph.edit g id
      let g1 := back {a1 with kind := .Alias n w v}
      let (a2,back1) ← graph.Graph.edit g1 id
      .ok (back1 {a2 with output := 0#usize})) ⦃ k => State Q h x y m k i r c ∧
        Shifts m g m k ∧ k.nodes = g.nodes ∧ k.rows = g.rows ⦄ := by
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
  exact returns rfl ⟨p2,⟨under.trans under',rfl,rfl,.refl m⟩,rfl,rfl⟩

/-- The alias step returns and keeps the tables. -/
private theorem alias_plain (q : Known b sc f) (over : Under b h) (choose : Elected h s)
    (lists : Views h g) (base : Inside h) (falls : Falls h) (p : State Q h x y m g i r c)
    (low : id.val < h.bodies.val.length) :
    rewrite.alias g m f s id ⦃ k => State Q h x y m k i r c ∧ Shifts m g m k ∧ k.nodes = g.nodes ∧
      k.rows = g.rows ⦄ := by
  have keep : (Result.ok g) ⦃ k => State Q h x y m k i r c ∧ Shifts m g m k ∧ k.nodes = g.nodes ∧
      k.rows = g.rows ⦄ := returns rfl ⟨p,.refl m g,rfl,rfl⟩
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
      exact aliased p read at_ c2 late
    · refine via (fun _ => True) (by cases w <;> exact returns rfl trivial) (fun c1 _ => ?_)
      split
      · exact keep
      refine via _ (directive_ends over' q low1) (fun c2 _ => ?_)
      split
      · exact keep
      refine via _ (unbraced_ends p.inside low2) (fun c3 _ => ?_)
      exact aliased p read at_ c3 late

theorem Steady.alias (q : Known b sc f) (over : Under b h) (choose : Elected h s)
    (lists : Views h g) (base : Inside h) (falls : Falls h) (a : Steady Q h m g mt d c)
    (low : id.val < h.bodies.val.length) :
    rewrite.alias g m f s id ⦃ k => Steady Q h m k mt d c ∧ Shifts m g m k ⦄ := by
  obtain ⟨k,run,state,move,nodes,rows⟩ := finishes (alias_plain q over choose lists base falls a.state
    low)
  exact returns run ⟨a.edit state nodes rows,move⟩

end RustM4.Configured.SourceRenewing

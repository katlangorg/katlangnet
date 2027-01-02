import Proofs.M4.SourceRenewingAlias
import Proofs.M4.SourceScheduledRewritingPrepared

/-! All selected bodies of a metered rewrite, on 32 and on 64 bits. -/

namespace RustM4.Configured.SourceRenewing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledRewriting
open SourceChoosing (Later)

variable {K : graph.Node → Prop} {b g h k p : graph.Graph} {m u v t : overlay.Map}
  {n o : graph.Node} {Q : Nat → overlay.Origin → Prop} {c z e d P : Nat} {w : rewrite.Rewrites}
  {s : signature.Selection} {sc : scope.Scopes} {f : «structure».Facts}
  {used : graph.Instance → Prop} {id : graph.Instance} {mt mt' : budget.Meter}

theorem prepared_runs (loose : Loose Q) (q : Known b sc f) (over : Under b h)
    (reach : Reached h sc used) (finite : ∀ v ∈ h.patterns.val, ∃ ys, Patterns.Expansion h v.val ys)
    (named : ∀ v ∈ h.patterns.val, ∀ p ∈ v.val, ∀ a, p.kind = .Bind a →
      a.name.val < h.names.words.val.length)
    (choose : Elected h s) (few : Compact h s) (base : Inside h) (small : extent h ≤ 608174080)
    (falls : Falls h) (most : P ≤ 16777216) (kept : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, K n)
    (holders : ∀ i, used i → ∀ l, sc.levels.val[i.val]? = some l → ∀ r ∈ l.written.val,
      r.container.val < h.bodies.val.length) :
    ∀ (ids : List graph.Instance) (it : core.slice.iter.Iter graph.Instance) (g : graph.Graph)
      (m : overlay.Map) (w : rewrite.Rewrites) (mt : budget.Meter) (z e d : Nat), Rest it ids →
      (∀ i ∈ ids, used i ∧ i.val < h.bodies.val.length) → (ids.map (picked s)).sum = e →
      (ids.map (SourceScheduledRewriting.entered sc)).sum + ids.length = d → g.patterns = h.patterns →
      Steady Q h m g mt d (c + e) → Booked K g w z → Paid w mt P → Titled m g →
      z + 5*e ≤ Usize.max →
      katlang_kernel.rewrite.prepared_loop it g m sc f s.finished s.system.units s.system.equations
        s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
        s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
        s.rounds s.classifications s.interrupted mt w
        ⦃ g' m' mt' w' => Booked K g' w' (z + 5*e) ∧ Later mt mt' ∧ Steady Q h m' g' mt' 0 c ∧
          Shifts m g m' g' ⦄ := by
  intro ids
  induction ids with
  | nil =>
    intro it g m w mt z e d pending _ _ _ _ a note _ _ _
    rw [katlang_kernel.rewrite.prepared_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨note.move (.refl g) (by omega),.refl mt,a.less (by omega) (by omega) (.refl mt),
      .refl m g⟩
  | cons id ids ih =>
    intro it g m w mt z e d pending all cost turn same a note paid titled room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    obtain ⟨mine,low⟩ := all id List.mem_cons_self
    have rest : ∀ i ∈ ids, used i ∧ i.val < h.bodies.val.length :=
      fun i hit => all i (List.mem_cons_of_mem _ hit)
    obtain ⟨l,read,run⟩ := reach.level low
    have row := List.getElem?_eq_getElem (choose.rows.symm ▸ low :
      id.val < s.system.rows.val.length)
    generalize s.system.rows.val[id.val]'(choose.rows.symm ▸ low) = v at row
    simp only [List.map_cons,List.sum_cons,List.length_cons] at cost turn
    have one : picked s id = v.val.length := by unfold picked; rw [row]
    have two : SourceScheduledRewriting.entered sc id = turns id id l.written.val := by
      unfold SourceScheduledRewriting.entered; rw [read]
    rw [one] at cost
    rw [two] at turn
    generalize sum : (ids.map (picked s)).sum = e' at cost
    generalize count : (ids.map (SourceScheduledRewriting.entered sc)).sum = d' at turn
    subst cost
    subst turn
    rw [katlang_kernel.rewrite.prepared_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok]
    refine via (P := fun _ => True) (refused_ends s l.region) (fun skip _ => ?_)
    split
    · obtain ⟨⟨g1,m1,mt1,w1⟩,run,a1,a2,a3,a4⟩ := finishes (ih next g m w mt z e' (d' + ids.length)
        later rest sum (by rw [count]) same (a.less (by omega) (by omega) (.refl mt)) note paid titled
          (by omega))
      exact returns run ⟨a1.move (.refl _) (by omega),a2,a3,a4⟩
    obtain ⟨⟨b2,mt1⟩,run,after⟩ := finishes (spends mt 1#usize)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · have lists : Views h g := ⟨finite,named,same,a.state.under.stable.names⟩
      refine via (P := fun a : rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter =>
        Booked K a.2.1 a.1 (z + 5*v.val.length) ∧ Later mt1 a.2.2.2 ∧ Paid a.1 a.2.2.2 P ∧
          Steady Q h a.2.2.1 a.2.1 a.2.2.2 (d' + ids.length) (c + e') ∧ Shifts m g a.2.2.1 a.2.1)
        (selected_runs loose reach lists choose few base small mine low most read
          (holders id mine l read) row (kept v (List.mem_of_getElem? row)) (a.less (by omega) (by omega) after) note
            (paid.later after rfl) titled (by omega)) ?_
      rintro ⟨w1,g1,m1,mt2⟩ ⟨note1,later1,paid1,a1,move1⟩
      simp only [uncurry_apply_pair]
      dsimp only at note1 later1 paid1 a1 move1
      have same1 := move1.patterns.trans same
      refine via (P := fun k => Steady Q h m1 k mt2 (d' + ids.length) (c + e') ∧ Shifts m1 g1 m1 k)
        (a1.alias q over choose (lists.shift move1) base falls low) ?_
      rintro g2 ⟨a2,move2⟩
      have move3 := move1.trans move2
      split
      · exact returns rfl ⟨note1.move move2.under (by omega),after.trans later1,
          a2.less (by omega) (by omega) (.refl _),move3⟩
      · obtain ⟨⟨g3,m3,mt3,w3⟩,run,b1,b2,b3,b4⟩ := finishes (ih next g2 m1 w1 mt2
          (z + 5*v.val.length) e' (d' + ids.length) later rest sum
          (by rw [count]) (move2.patterns.trans same1) a2 (note1.move move2.under le_rfl) paid1
          ⟨by rw [move3.named]; exact titled.aligned,by
            rw [move3.named]
            exact fun n hit => move3.under.written (titled.written n hit)⟩ (by omega))
        exact returns run ⟨b1.move (.refl _) (by omega),(after.trans later1).trans b2,b3,move3.trans b4⟩
    · exact returns rfl ⟨(show Booked K g {w with stopped := some (id,none)} z from
        ⟨note.lifted,note.ordinary,note.arranged,note.calls,note.applications,note.issues⟩).move
          (.refl g) (by omega),after,a.less (by omega) (by omega) after,.refl m g⟩

/-- A new rewrite has empty tables. -/
theorem blank_booked (new : rewrite.Rewrites.empty = .ok w) : Booked K p w 0 ∧ spent w = 0 := by
  have note := blank_noted (p := p) new
  have none : ∀ x, x ∉ w.issues.val := by
    have := note.issues.1
    intro x hit
    have := List.length_pos_of_mem hit
    omega
  refine ⟨⟨note.lifted.aligned,⟨note.ordinary.1.aligned,note.ordinary.2⟩,note.arranged,note.calls,
    note.applications,fun x hit => absurd hit (none x)⟩,?_⟩
  have one := note.lifted.size
  have two := note.ordinary.1.size
  have three := note.omissions
  have four := note.issues.1
  unfold spent
  omega

end RustM4.Configured.SourceRenewing

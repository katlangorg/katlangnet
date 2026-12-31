import Proofs.M4.SourceScheduledRewritingAlias
import Proofs.M4.SourceScheduledRewritingDetection

/-! All selected bodies of a rewrite. On 64 bit no table can fill up, so the
pass returns for every meter, and its program stays inside its tables. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (truly narrow_room fallback_room)
open Host.Storage (cells)

variable {b g h k p : graph.Graph} {m u v t : overlay.Map} {n o : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c z e d : Nat} {w : rewrite.Rewrites}
  {s : signature.Selection} {sc : scope.Scopes} {f : «structure».Facts}
  {used : graph.Instance → Prop} {id : graph.Instance}

/-! ## Lookups -/

private theorem position_runs {n : graph.Node} (up : Rising b sc n) :
    scope.Scopes.position_loop n sc ⦃ _o => True ⦄ := by
  induction up with
  | @top n free =>
    rw [scope.Scopes.position_loop.eq_def]
    refine via _ (site_reads sc n) (fun o eq => ?_)
    cases o with
    | none => exact returns rfl trivial
    | some r =>
      have top := free r (Option.join_eq_some_iff.mp eq.symm)
      dsimp only
      rw [top]
      exact returns rfl trivial
  | @up n m r read above _ _ ih =>
    rw [scope.Scopes.position_loop.eq_def]
    refine via _ (site_reads sc n) (fun o eq => ?_)
    rw [read] at eq
    subst eq
    dsimp only [Option.join,Option.bind,id]
    rw [above]
    dsimp only
    refine via (fun _ => True) (by cases r.position <;> exact returns rfl trivial) (fun a _ => ?_)
    obtain ⟨p,w⟩ := a
    simp only [uncurry_apply_pair]
    split
    · exact ih
    · exact returns rfl trivial

/-- The scopes of a settled program answer every lookup of a rewrite. -/
theorem Ready.reaches {z : scope.Scopes} (a : Ready b z sc f) (over : Under b h) :
    Reaches h sc (fun i => i ∈ sc.order.val) := by
  have q := a.known.ground
  have count := over.count
  have grow := over.patterns.length_le
  refine ⟨q.levels.trans count.symm,fun i low n => binding_runs q (count ▸ low) n,
    fun i low n => ?_,fun l hit i up => ?_,fun n => position_runs (q.sites n),fun i hit l read => ?_⟩
  · unfold scope.Scopes.select
    exact truly (select_runs q (q.climb i (count ▸ low)) n .Lexical)
  · obtain ⟨j,low,read⟩ := List.mem_iff_getElem.mp hit
    have cap := low.trans_le sc.levels.property
    obtain ⟨j,rfl⟩ : ∃ n : Usize, n.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    have climb := q.climb j (q.levels ▸ low)
    cases climb with
    | up at_ rest =>
      cases Option.some.inj ((List.getElem?_eq_some_iff.mpr ⟨low,read⟩).symm.trans at_)
      rw [up] at rest
      exact count.symm ▸ rest.inside q
  · obtain ⟨o,first,_,_,_,same⟩ := a.ended.lists i.val l read
    rw [same]
    exact (a.housed.signed i (a.ended.order ▸ hit) o first).trans_le grow

theorem refused_ends (s : signature.Selection) (i : Usize) :
    signature.Selection.refused s i ⦃ _b => True ⦄ := by
  unfold signature.Selection.refused signature.Selection.range signature.Selection.impl.interrupted
    signature.Selection.turn
  simp only [fetch,deref_val,bind_ok]
  refine via (fun _ => True) ?_ (fun a _ => ?_)
  · split
    · exact returns rfl trivial
    · split <;> exact returns rfl trivial
  obtain ⟨one,two⟩ := a
  simp only [uncurry_apply_pair]
  split
  · exact returns rfl trivial
  split
  · refine via (fun _ => True) ?_ (fun a _ => returns rfl trivial)
    split
    · exact returns rfl trivial
    · split <;> exact returns rfl trivial
  · exact returns rfl trivial

/-! ## All bodies -/

seal nodesEach rowsEach entriesEach

/-- The occurrences that one body selects. -/
def picked (s : signature.Selection) (id : graph.Instance) : Nat :=
  match s.system.rows.val[id.val]? with
  | some v => v.val.length
  | none => 0

private theorem part_first {z L n a b M : Nat} (h : z + L * (n + 1) + (a + b) ≤ M) :
    z + L + a ≤ M := by
  rw [Nat.mul_succ] at h
  omega

theorem prepared_runs (loose : Loose Q) (q : Known b sc f) (over : Under b h)
    (reach : Reaches h sc used) (lists : Readable h) (choose : Elected h s) (base : Inside h)
    (falls : Falls h) (fit : 72057594306363392 ≤ Usize.max)
    (holders : ∀ i, used i → ∀ l, sc.levels.val[i.val]? = some l → ∀ r ∈ l.written.val,
      r.container.val < h.bodies.val.length) :
    ∀ (ids : List graph.Instance) (it : core.slice.iter.Iter graph.Instance) (g : graph.Graph)
      (m : overlay.Map) (w : rewrite.Rewrites) (mt : budget.Meter) (z e d : Nat), Rest it ids →
      (∀ i ∈ ids, used i ∧ i.val < h.bodies.val.length) → (ids.map (picked s)).sum = e →
      (ids.map (entered sc)).sum + ids.length = d → g.patterns = h.patterns →
      State Q h x y m g (i + e * nodesEach) (r + e * rowsEach + 2 * d) (c + e) → Noted g w z →
      Titled m g → z + 268435456 * ids.length + e * entriesEach ≤ Usize.max →
      rewrite.prepared_loop it g m sc f s.finished s.system.units s.system.equations
        s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
        s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
        s.rounds s.classifications s.interrupted mt w
        ⦃ g' m' _mt w' => Noted g' w' (z + 268435456 * ids.length + e * entriesEach) ∧
          State Q h x y m' g' i r c ∧ Shifts m g m' g' ⦄ := by
  intro ids
  induction ids with
  | nil =>
    intro it g m w mt z e d pending _ _ _ _ p note _ _
    rw [rewrite.prepared_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨note.move (.refl g) (by omega),p.weaken (by omega) (by omega) (by omega),
      .refl m g⟩
  | cons id ids ih =>
    intro it g m w mt z e d pending all cost turn same p note titled room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    obtain ⟨mine,low⟩ := all id List.mem_cons_self
    have rest : ∀ i ∈ ids, used i ∧ i.val < h.bodies.val.length :=
      fun i hit => all i (List.mem_cons_of_mem _ hit)
    obtain ⟨l,read,run⟩ := reach.level low
    have row := List.getElem?_eq_getElem (choose.rows.symm ▸ low :
      id.val < s.system.rows.val.length)
    generalize s.system.rows.val[id.val]'(choose.rows.symm ▸ low) = v at row
    simp only [List.map_cons,List.sum_cons,List.length_cons] at cost turn room ⊢
    have one : picked s id = v.val.length := by unfold picked; rw [row]
    have two : entered sc id = turns id id l.written.val := by unfold entered; rw [read]
    rw [one] at cost
    rw [two] at turn
    generalize sum : (ids.map (picked s)).sum = e' at cost
    generalize count : (ids.map (entered sc)).sum = d' at turn
    subst cost
    subst turn
    simp only [Nat.add_mul] at p room ⊢
    rw [rewrite.prepared_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok]
    refine via (P := fun _ => True) (refused_ends s l.region) (fun skip _ => ?_)
    split
    · obtain ⟨⟨g1,m1,mt1,w1⟩,run,a1,a2,a3⟩ := finishes (ih next g m w mt z e' (d' + ids.length) later
        rest sum (by rw [count]) same (p.weaken (by omega) (by omega) (by omega)) note titled (by omega))
      exact returns run ⟨a1.move (.refl _) (by omega),a2,a3⟩
    obtain ⟨paid,mt1,run⟩ := spend_ends mt 1#usize
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · refine via (P := fun a : rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter =>
        Noted a.2.1 a.1 (z + 268435456 + v.val.length * entriesEach) ∧
          State Q h x y a.2.2.1 a.2.1 (i + e' * nodesEach)
            (r + e' * rowsEach + 2 * (d' + ids.length)) (c + e') ∧ Shifts m g a.2.2.1 a.2.1)
        (selected_runs loose reach lists choose base mine low fit read (holders id mine l read) row
          same (p.weaken (by omega) (by omega) (by omega)) note titled (part_first room) mt1) ?_
      rintro ⟨w1,g1,m1,mt2⟩ ⟨note1,p1,move1⟩
      simp only [uncurry_apply_pair]
      dsimp only at note1 p1 move1
      have same1 := move1.patterns.trans same
      refine via (P := fun k => State Q h x y m1 k (i + e' * nodesEach)
          (r + e' * rowsEach + 2 * (d' + ids.length)) (c + e') ∧ Shifts m1 g1 m1 k)
        (alias_runs q over choose ⟨lists,same1,p1.under.stable.names⟩ base falls p1 low) ?_
      rintro g2 ⟨p2,move2⟩
      have move3 := move1.trans move2
      split
      · exact returns rfl ⟨note1.move move2.under (part_first le_rfl),
          p2.weaken (by omega) (by omega) (by omega),move3⟩
      · obtain ⟨⟨g3,m3,mt3,w3⟩,run,a1,a2,a3⟩ := finishes (ih next g2 m1 w1 mt2
          (z + 268435456 + v.val.length * entriesEach) e' (d' + ids.length) later rest sum
          (by rw [count]) (move2.patterns.trans same1) p2 (note1.move move2.under le_rfl)
          ⟨by rw [move3.named]; exact titled.aligned,by
            rw [move3.named]
            exact fun n hit => move3.under.written (titled.written n hit)⟩ (by omega))
        exact returns run ⟨a1.move (.refl _) (by omega),a2,move3.trans a3⟩
    · exact returns rfl ⟨(show Noted g {w with stopped := some (id,none)} z from
        ⟨note.lifted,note.ordinary,note.arranged,note.calls,note.applications,note.issues,
          note.omissions⟩).move (.refl g) (by omega),p.weaken (by omega) (by omega) (by omega),
        .refl m g⟩

/-- A new rewrite has empty tables. -/
theorem blank_noted (new : rewrite.Rewrites.empty = .ok w) : Noted p w 0 := by
  unfold rewrite.Rewrites.empty at new
  obtain ⟨a1,run1,one⟩ := finishes (Short.new rewrite.forward.Ordinary)
  obtain ⟨a2,run2,two⟩ := finishes (Short.new rewrite.Source)
  obtain ⟨a3,run3,three⟩ := finishes Few.new
  have table : catalog.Table.new graph.Rows = .ok ⟨a3,alloc.vec.Vec.new graph.Rows⟩ := by
    unfold catalog.Table.new
    rw [run3,bind_ok]
  rw [run1,bind_ok,run2,bind_ok,table,bind_ok,run3,bind_ok] at new
  cases Result.ok_injective new
  have none : a1.entries.val = [] := List.eq_nil_of_length_eq_zero (by have := one.size; omega)
  exact ⟨two,⟨one,by simp [none]⟩,⟨three,by simp,by simp⟩,⟨three,by simp,by simp⟩,⟨by simp,by simp⟩,
    ⟨by simp,by simp⟩,by simp⟩

end RustM4.Configured.SourceScheduledRewriting

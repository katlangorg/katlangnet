import Proofs.M4.SourceScheduledReadingsSteps

/-! The loop of the walk. One unit of the clock pays for each task, so the
loop ends. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed
open exposure.checks (Task Denied Walk)
open exposure.crossing (Crossings)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {x y : Walk} {P m k l q h u r n b d e c M : Nat}
  {site id : graph.Instance} {i outer receiver : graph.Node} {w : walk.Pending Task} {t : Task}
  {j : Usize}

private theorem refused_loop (z : Walked p g s f map a P m l q) (o : Going g P n b d e x)
    (at_ : site.val < g.bodies.val.length) (low : Stored g i)
    {r : exposure.crossing.Path} (read : x.paths.paths.val[j.val]? = some r) :
    ∀ N (v : Usize), r.checks.val.length - v.val < N →
      Walk.refused_loop v x g a site i j ⦃ o => Reported g o ⦄ := by
  intro N
  induction N with
  | zero => intro v bad; omega
  | succ N ih =>
    intro v fuel
    have here : Crossings.check x.paths j v = .ok r.checks.val[v.val]? := by
      have path : Crossings.path x.paths j = .ok r := by simp [Crossings.path,fetch,read]
      unfold Crossings.check
      rw [path,bind_ok]
      simp only [fetch,deref_val,bind_ok]
      cases r.checks.val[v.val]? <;> rfl
    rw [Walk.refused_loop.eq_def,here,bind_ok]
    cases found : r.checks.val[v.val]? with
    | none => exact returns rfl (reported_none g)
    | some v1 =>
      dsimp only
      have less := (List.getElem?_eq_some_iff.mp found).choose
      have picked := (o.paths.paths r (List.mem_of_getElem? read)).checks v1
        (List.mem_of_getElem? found)
      go denial_runs z.view.toView z.tree at_ (z.view.members ▸ picked.1) low v1.receiver true
        as o1 good
      cases o1 with
      | none =>
        simp only [lift,bind_ok]
        have top : r.checks.val.length ≤ Usize.max := by scalar_tac
        have one : (1#usize : Usize).val = 1 := rfl
        exact ih _ (by rw [RustM3.add_val _ _ (by omega)]; omega)
      | some _ => exact returns rfl good

theorem denied_runs (z : Walked p g s f map a P m l q) (o : Going g P n b d e x)
    (at_ : site.val < g.bodies.val.length) (low : Stored g i)
    (inside : j.val < x.paths.paths.val.length) :
    Walk.refused x g a site i j ⦃ o => Reported g o ⦄ :=
  refused_loop z o at_ low (List.getElem?_eq_getElem inside) _ _ (Nat.lt_succ_self _)

theorem steps_done (z : Walked p g s f map a P m l q)
    (o : Going g P (n+1) (b+1) (d+1) (e+1) x) (own : Owned g a x)
    (r : Room g m (reach l q) h (reach l q + 1) x.work) (held : Held g (h+1) t) :
    Walk.step x g ⟨s,f,map⟩ a t ⦃ y => Done g P m (reach l q) h 0 n b d e x y ⦄ := by
  have enough : l + 1 ≤ reach l q := by unfold reach; omega
  have rest : Going g P n b d e x :=
    o.less (Nat.le_succ n) (Nat.le_succ b) (Nat.le_succ d) (Nat.le_succ e)
  unfold Walk.step
  cases t with
  | Body i1 =>
    obtain ⟨y,run,r1,o1,same⟩ := finishes (enters_runs z (r.less (Nat.le_succ _)) rest held)
    exact returns run ⟨r1,o1,by rw [same]; exact .refl _⟩
  | Expression site n1 =>
    exact visits_runs z (o.less le_rfl le_rfl le_rfl (Nat.le_succ e)) own r enough held.1 held.2
  | Children site n1 v1 =>
    dsimp only
    obtain ⟨at_,inner⟩ := held
    have whole := inner
    cases inner with
    | @node _ _ v xs read list each block =>
      rw [(Admit.expr_iff ..).mpr read,bind_ok]
      obtain ⟨o1,run,edge⟩ := child_order list v1
      rw [run,bind_ok]
      cases o1 with
      | none => exact returns rfl ⟨r.less (Nat.zero_le _),rest,.refl _⟩
      | some c1 =>
        obtain ⟨next,pos⟩ := c1
        simp only [uncurry_apply_pair,lift,bind_ok]
        have mem := List.mem_of_getElem? edge.symm
        have low : Nested g h (.inr next) := by
          have := each _ mem
          cases pos <;> exact this
        obtain ⟨k1,eq⟩ : ∃ k1, reach l q = k1 + 1 := ⟨reach l q - 1,by omega⟩
        go r.again_runs z.top (t := .Children site n1 (core.num.Usize.saturating_add v1 1#usize))
          ⟨at_,whole⟩ as w1 r1
        rw [eq] at r1 ⊢
        go Room.push_runs (u := k1) r1 z.top (t := .Expression site next) ⟨at_,low⟩ as w2 r2
        exact returns rfl ⟨r2.less (Nat.zero_le _),rest.task w2,.refl _⟩
  | Opening site n1 =>
    dsimp only
    obtain ⟨at_,inner⟩ := held
    go level_runs z.view.ground (z.view.count ▸ at_) as l1 _
    refine via (fun _ => True) (by quick) fun view _ => ?_
    go follow_runs z.view z.ends z.few z.cap o.paths own inner.finite view true
      as ⟨j1,c1⟩ ⟨low,ok,on⟩
    simp only [uncurry_apply_pair]
    have next : Going g P n b (d+1) e {x with paths := c1} :=
      (o.less (Nat.le_succ n) (Nat.le_succ b) le_rfl le_rfl).path ok
    go denied_runs (x := {x with paths := c1}) z next at_ inner.low_node low as issue good
    obtain ⟨y,run,o1,same,same1⟩ := finishes (note_runs (x := {x with paths := c1}) next good)
    exact returns run ⟨by rw [same]; exact r.less (Nat.zero_le _),o1,by rw [same1]; exact on⟩

/-- The walk returns from every state with enough room, and it denies only
stored reads. -/
theorem walks_runs (z : Walked p g s f map a P m l q) : ∀ N (x : Walk), left x.paths.clock < N →
    (∃ c, Heap (Fits g m (reach l q)) m c x.work) →
      Going g P (left x.paths.clock) (left x.paths.clock) (left x.paths.clock)
        (left x.paths.clock) x → Owned g a x →
      exposure.checks.Exposure.check_loop a.complete a.members a.provisional a.rows a.levels
        a.solved g s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties
        s.captures s.inferred s.excluded s.indexed s.module_reads f map x
          ⦃ v _ => ∀ y ∈ v.val, Stored g y.read ⦄ := by
  intro N
  induction N with
  | zero => intro x bad; omega
  | succ N ih =>
    intro x fuel ⟨c,heap⟩ o own
    rw [exposure.checks.Exposure.check_loop.eq_def]
    go heap.pop_runs as ⟨t,w⟩ each
    simp only [uncurry_apply_pair]
    cases t with
    | none => exact returns rfl o.reads
    | some t =>
      obtain ⟨j1,same,⟨h1,held,fit⟩,rest⟩ := each t rfl
      dsimp only
      go spend_runs x.paths.clock as ⟨b1,m1⟩ ⟨_,le,less,_⟩
      simp only [uncurry_apply_pair]
      split
      · next paid =>
        have less := less paid
        obtain ⟨h,rfl⟩ : ∃ h, h1 = h + 1 := by
          cases h1 with
          | succ h => exact ⟨h,rfl⟩
          | zero => cases t <;> [cases held; cases held.2; cases held.2; cases held.2]
        have start : Going g P (left m1 + 1) (left m1 + 1) (left m1 + 1) (left m1 + 1)
            {x with work := w, paths := {x.paths with clock := m1}} :=
          ((o.less less less less less).task w).path
            ((o.paths.clock m1).spend less)
        go steps_done (x := {x with work := w, paths := {x.paths with clock := m1}}) z start own
          (room_of rest fit) held as y ⟨⟨c1,heap1,_⟩,o1,on⟩
        have down : left y.paths.clock ≤ left m1 := on.left
        exact ih y (by omega) ⟨c1,heap1⟩ (o1.less down down down down)
          (by unfold Owned at own ⊢; rw [on.limit]; exact own)
      · exact returns rfl o.reads

end RustM4.Configured.SourceScheduledReadings

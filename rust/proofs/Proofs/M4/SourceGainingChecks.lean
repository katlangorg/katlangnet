import Proofs.M4.SourceGainingOffers

/-! The scan of the uses of one name. The uses form a chain that goes down,
so the scan ends. It collects questions as long as it can pay for them. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {z : budget.Meter}
  {b n : Nat} {u : katlang_kernel.«structure».gain.Uses} {e : «structure».gain.Evidence}
  {site : graph.Instance}

/-- While the scan is stable, its questions are known and paid. -/
private def Collected (g : graph.Graph) (stable : Bool) (needs : alloc.vec.Vec «structure».gain.Check)
    (m : budget.Meter) : Prop :=
  stable = true → Needs g m.storage.val needs

private theorem keeps_runs (r : «structure».Route) :
    «structure».gain.keeps_member r ⦃ _ => True ⦄ := by
  unfold «structure».gain.keeps_member
  choices

private theorem scan (v : Detector g p s f) (limit : z.max_storage.val ≤ 16777216)
    (one : site.val < g.bodies.val.length) (bound supplied : Bool) : ∀ (k : Nat)
    (next : Option Usize) (u : katlang_kernel.«structure».gain.Uses)
    (needs : alloc.vec.Vec «structure».gain.Check) (certain stable : Bool),
    (∀ j, next = some j → j.val < k) → Ready g s z b n u e → Collected g stable needs u.meter →
    katlang_kernel.«structure».gain.Evidence.check_uses_loop next p s f u site bound supplied needs certain
      stable ⦃ r => Ready g s z b n r.1 e ∧ Collected g r.2.2.2 r.2.1 r.1.meter ⦄ := by
  have closed : ∀ (u : katlang_kernel.«structure».gain.Uses) (needs : alloc.vec.Vec «structure».gain.Check)
      (certain stable : Bool), Ready g s z b n u e → Collected g stable needs u.meter →
      katlang_kernel.«structure».gain.Evidence.check_uses_loop none p s f u site bound supplied needs certain
        stable ⦃ r => Ready g s z b n r.1 e ∧ Collected g r.2.2.2 r.2.1 r.1.meter ⦄ := by
    intro u needs certain stable h c
    rw [katlang_kernel.«structure».gain.Evidence.check_uses_loop.eq_def]
    exact returns rfl ⟨h,c⟩
  intro k
  induction k with
  | zero =>
    intro next u needs certain stable low h c
    cases next with
    | none => exact closed u needs certain stable h c
    | some j => exact (Nat.not_lt_zero _ (low j rfl)).elim
  | succ k ih =>
    intro next u needs certain stable low h c
    cases next with
    | none => exact closed u needs certain stable h c
    | some j =>
      rw [katlang_kernel.«structure».gain.Evidence.check_uses_loop.eq_def]
      dsimp only
      rw [fetch,deref_val,bind_ok]
      cases read : u.edges.val[j.val]? with
      | none => exact returns rfl ⟨h,c⟩
      | some t =>
        obtain ⟨edge,following⟩ := t
        have whole := h.uses.filed.edges.holds _ (List.mem_of_getElem? read)
        have down : ∀ i, following = some i → i.val < k := by
          intro i eq
          have := h.uses.filed.edges.down j.val _ read i eq
          have := low j rfl
          omega
        simp only [uncurry_apply_pair]
        refine via _ h.spend ?_
        rintro ⟨d,m⟩ ⟨h1,same⟩
        have c1 : Collected g stable needs m := by
          intro yes
          have := c yes
          rwa [← same] at this
        have never : Collected g false needs m := fun no => by cases no
        simp only [uncurry_apply_pair]
        split
        case isFalse => exact returns rfl ⟨h1,c1⟩
        cases edge with
        | none => exact closed _ needs bound false h1 never
        | some node =>
          have at_ := whole node rfl
          dsimp only
          refine via _ (v.expr at_.written) (fun e1 stored => ?_)
          cases eq : e1.term
          case Dot receiver word y o c2 =>
            have under := below at_.written stored.1 eq
            dsimp only
            refine via _ (truly (reference_runs v.held at_.written)) (fun r _ => ?_)
            have next : WP.spec (if stable = true
                then do
                  let known := alloc.vec.Vec.len needs
                  let (b3, needs1) ← «structure».gain.Facts.fixed_route f p s site receiver false needs
                  if b3 = true
                  then do
                    let i := alloc.vec.Vec.len needs1
                    let i1 ← lift (core.num.Usize.saturating_sub i known)
                    let (stable1, m1) ← budget.Meter.allocate m i1
                    katlang_kernel.«structure».gain.Evidence.check_uses_loop following p s f
                      { u with meter := m1 } site bound supplied needs1 certain stable1
                  else
                    katlang_kernel.«structure».gain.Evidence.check_uses_loop following p s f
                      { u with meter := m } site bound supplied needs1 certain false
                else
                  katlang_kernel.«structure».gain.Evidence.check_uses_loop following p s f
                    { u with meter := m } site bound supplied needs certain stable)
                (fun r => Ready g s z b n r.1 e ∧ Collected g r.2.2.2 r.2.1 r.1.meter) := by
              split
              case isFalse => exact ih following _ needs certain stable down h1 c1
              rename_i yes
              have need := c1 yes
              have space := small limit
              have stands : m.storage.val ≤ z.max_storage.val := h1.stands
              dsimp only
              refine via _ (paths v one under false need (by omega)) ?_
              rintro ⟨d,needs1⟩ more
              simp only [uncurry_apply_pair]
              split
              case isFalse => exact ih following _ needs1 certain false down h1 (fun no => by cases no)
              simp only [lift,bind_ok]
              have clock : Clocked z m := h1.uses.clock
              refine via _ (clock.allocate _) ?_
              rintro ⟨stable1,m1⟩ ⟨clock1,grown,paid⟩
              simp only [uncurry_apply_pair]
              refine ih following _ needs1 certain stable1 down (h1.meter clock1 grown) ?_
              intro fits
              have cost := paid fits
              rw [RustM3.sub_val] at cost
              have len : (alloc.vec.Vec.len needs1).val = needs1.val.length := by simp
              have len0 : (alloc.vec.Vec.len needs).val = needs.val.length := by simp
              rw [len,len0] at cost
              have known := need.2
              refine ⟨more.1,?_⟩
              dsimp only at cost ⊢
              omega
            split
            · refine via _ (keeps_runs r.route) (fun d _ => ?_)
              split
              case isFalse => exact closed _ needs certain false h1 never
              split
              · refine via _ (v.retains one under r.route) (fun d _ => ?_)
                split
                · exact closed _ needs true stable h1 c1
                · exact next
              · exact next
            · split
              · refine via _ (v.retains one under r.route) (fun d _ => ?_)
                split
                · exact closed _ needs true stable h1 c1
                · exact next
              · exact next
          all_goals exact closed _ needs bound false h1 never

/-- One question about the uses of a name. -/
theorem Ready.check (h : Ready g s z b n u e) (v : Detector g p s f)
    (few : total occurrences s.levels.val ≤ Usize.max) (limit : z.max_storage.val ≤ 16777216)
    (one : site.val < g.bodies.val.length) (claim : Usize) (word : graph.Name)
    (spelled : word.val < g.names.words.val.length) (behind bound : Bool) :
    katlang_kernel.«structure».gain.Evidence.check_uses e p s f u (claim,site,word) (behind,bound)
      ⦃ r => Ready g s z b n r.2 r.1 ⦄ := by
  unfold katlang_kernel.«structure».gain.Evidence.check_uses
  simp only [uncurry_apply_pair]
  refine via _ (h.index v few one) (fun u1 ok => ?_)
  obtain ⟨h1,_⟩ := ok
  refine via _ (h1.uses.first_use site word) (fun next low => ?_)
  split
  · split
    · exact returns rfl h1
    · refine via _ (h1.establish limit claim) (fun e1 h2 => ?_)
      exact returns rfl h2
  refine via (fun r : «structure».gain.Evidence × katlang_kernel.«structure».gain.Uses × Bool =>
    Ready g s z b n r.2.1 r.1) ?_ ?_
  · split
    · split
      · exact returns rfl h1
      · refine via _ (h1.supplies v few limit one claim word spelled) ?_
        rintro ⟨supplied,u2,e1⟩ h2
        exact returns rfl h2
    · exact returns rfl h1
  rintro ⟨e1,u2,supplied⟩ h2
  simp only [uncurry_apply_pair]
  refine via (fun _ : Bool => True) ?_ (fun stable _ => ?_)
  · split
    · exact returns rfl trivial
    · exact v.opened one none
  refine via _ (scan v limit one bound supplied _ next u2 (alloc.vec.Vec.new «structure».gain.Check)
    false stable low h2 (fun _ => ⟨by simp,by simp⟩)) ?_
  rintro ⟨u3,needs,certain,stable1⟩ ⟨h3,collected⟩
  simp only [uncurry_apply_pair]
  split
  · refine via _ (h3.establish limit claim) (fun e2 h4 => ?_)
    exact returns rfl h4
  split
  · rename_i yes
    refine via _ (h3.support limit claim (alloc.vec.Vec.deref needs) (collected yes).asked) ?_
    rintro ⟨e2,m⟩ h4
    simp only [uncurry_apply_pair]
    exact returns rfl h4
  · exact returns rfl h3

end RustM4.Configured.SourceGaining

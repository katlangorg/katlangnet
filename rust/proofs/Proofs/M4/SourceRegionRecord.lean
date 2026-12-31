import Proofs.M4.SourceRegionMeter

/-! Recover the meter returned by building the region table, without
assuming that all declarations are active. -/

namespace RustM4.SourceAdmission.SourceMeter

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph HostRules
open HostRules.Regions (Store)

variable {g : graph.Graph} {s : admission.order.Order} {p : Part}
    {r t : Store} {links : scope.Index Unit} {m w : Meter} {xs : List Arc}

private def Bills (g : graph.Graph) (s : admission.order.Order) (p : Part) :=
  ∀ {r t : Store} {links m k w},
    admission.regions.Regions.union r g s links p m = .ok (k,t,w) → Advances m w

private theorem lower {k} (bill : Bills g s p)
    (call : admission.regions.Regions.below r g s links p m = .ok (k,t,w)) :
    Advances m w := by
  rw [admission.regions.Regions.below] at call
  obtain ⟨⟨_,many⟩,_,call⟩ := returned call
  cases many
  · cases Result.ok_injective call
    exact .refl _
  exact bill call

private theorem recorded (bill : Bills g s p)
    (call : admission.regions.Regions.record r g s links p m = .ok (t,w)) :
    Advances m w := by
  unfold admission.regions.Regions.record at call
  obtain ⟨⟨_,z,_⟩,before,call⟩ := returned call
  have spent : Advances m z := by
    cases p with
    | Body id =>
      obtain ⟨_,_,before⟩ := returned before
      dsimp only at before
      split at before
      · cases Result.ok_injective before
        exact .refl _
      obtain ⟨⟨_,_,_⟩,run,before⟩ := returned before
      cases Result.ok_injective before
      exact bill run
    | Level =>
      cases Result.ok_injective before
      exact .refl _
    | Expr | Patterns | Head | Rows =>
      obtain ⟨⟨_,_,_⟩,run,before⟩ := returned before
      cases Result.ok_injective before
      exact lower bill run
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact spent
  cases Result.ok_injective call
  exact spent

theorem record (read : Children g true p xs) (bound : xs.length ≤ Usize.max)
    (call : admission.regions.Regions.record r g s links p m = .ok (t,w)) :
    Advances m w :=
  recorded (fun call => collected read bound call) call

private theorem rows {ps : List Part} {it} (tail : Rest it ps)
    (bills : ∀ q ∈ ps, ∀ {r t : Store} {m w},
      admission.regions.Regions.record r g s links q m = .ok (t,w) → Advances m w)
    (call : admission.regions.Regions.new_loop it g s.before s.after s.duplicate s.members
      s.repeated s.heads s.active s.shared s.identities m r links = .ok (w,t)) :
    Advances m w := by
  induction ps generalizing it r m with
  | nil =>
    rw [admission.regions.Regions.new_loop,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons p ps ih =>
    obtain ⟨_,get,rest⟩ := RustM2.more tail
    rw [admission.regions.Regions.new_loop,get,bind_ok] at call
    obtain ⟨⟨_,_⟩,add,call⟩ := returned call
    exact (bills p List.mem_cons_self add).trans
      (ih rest (fun q h => bills q (List.mem_cons_of_mem _ h)) call)

private theorem recorded_rows
    (bills : ∀ q ∈ s.after.val, ∀ {links} {r t : Store} {m w},
      admission.regions.Regions.record r g s links q m = .ok (t,w) → Advances m w)
    (call : admission.regions.Regions.new g s m = .ok (r,w)) :
    Advances m w := by
  rw [admission.regions.Regions.new] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only [core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,loop,call⟩ := returned call
  have tail : Rest ⟨alloc.vec.Vec.deref s.after,0⟩ s.after.val := by simp [Rest]
  have paid := rows (s := s) tail (fun q mem => bills q mem) loop
  obtain ⟨b,_,call⟩ := returned call
  cases b
  · cases Result.ok_injective call
    exact paid
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact paid

theorem regions (reads : ∀ q ∈ s.after.val, ∃ es, Children g true q es ∧ es.length ≤ Usize.max)
    (call : admission.regions.Regions.new g s m = .ok (r,w)) :
    Advances m w := by
  refine recorded_rows ?_ call
  intro q mem
  obtain ⟨_,read,len⟩ := reads q mem
  exact fun step => record read len step

theorem region_scan_charge (call : admission.regions.Regions.new g s m = .ok (r,w)) :
    Advances m w :=
  recorded_rows (fun _ _ {_ _ _ _ _} step => recorded (fun run => union_charge run) step) call

end RustM4.SourceAdmission.SourceMeter

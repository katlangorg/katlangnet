import Proofs.M4.PlainStack
import Proofs.M4.WalkSize

/-! Even if all cache hits were charged as full traversals, an
affordable expanded tree cannot encounter either meter limit. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural ParentGraph
open Admit.Walk (Table)

variable {g : graph.Graph} {d : Network} {root : Part} {xs : List PendingPart}
  {seen : List Part} {bs : List Bool} {n : Nat}

theorem Travel.upper (table : Table g d) (size : Travel g xs n)
    (plan : Charges d root seen xs bs) (width : Short.Width d seen xs) :
    bs.length ≤ n+1 ∧ bs.count true ≤ n := by
  induction size generalizing seen bs with
  | done =>
    cases plan
    simp
  | enter _ _ _ skip visit =>
    cases plan with
    | reuse _ _ _ tail =>
      have := skip tail width.tail
      simp
      omega
    | @visit _ _ _ _ b _ fresh _ tail =>
      have := visit tail (width.fresh fresh)
      cases b <;> simp <;> omega
  | @last p xs n es j kids none _ ih =>
    have same := Result.ok_injective ((Structural.child kids j).symm.trans
      (Structural.child (table.read p (width.valid _ List.mem_cons_self)) j))
    cases plan with
    | close _ tail =>
      have := ih tail width.tail
      simp
      omega
    | next _ edge => rw [none,edge] at same; cases same
  | @child p xs n es j k e _ kids some step _ ih =>
    have same := Result.ok_injective ((Structural.child kids j).symm.trans
      (Structural.child (table.read p (width.valid _ List.mem_cons_self)) j))
    cases plan with
    | close none => rw [some,none] at same; cases same
    | @next _ _ _ _ a _ l _ edge inc tail =>
      rw [some,edge] at same
      cases Option.some.inj same
      have eq : k = l := UScalar.eq_of_val_eq (step.trans inc.symm)
      subst l
      have := ih tail (width.descend table edge)
      simp
      omega

theorem debit_fits (w u : Usize) {n k : Nat} (work : bs.length ≤ n)
    (storage : 3 * bs.count true ≤ k) : debit w u n k bs = .Admitted := by
  induction bs generalizing n k with
  | nil => simp [debit]
  | cons b bs ih =>
    cases n with
    | zero => simp at work
    | succ n =>
      cases b with
      | false =>
        simp at work storage
        exact ih work storage
      | true =>
        simp at work storage
        rw [debit,ite_eq_right (show ¬k < 3 by omega)]
        exact ih work (by omega)

theorem ShortWalk.fits (table : Table g d) (here : root ∈ d.nodes) (small : ShortWalk g root)
    {m : Meter} (initial : InitialMeter g m) (plan : Charges d root [] [.enter root] bs) :
    forecast m bs = .Admitted := by
  obtain ⟨n,count,workCap,spaceCap⟩ := small.cost
  have cap := workCap.trans (min_le_left _ _)
  have size := count.travel (by omega)
  have width : Short.Width d [] [.enter root] :=
    ⟨by simp,by simp,by simpa [Short.handle] using here,by simp [Short.frames]⟩
  obtain ⟨length,visits⟩ := size.upper table plan width
  obtain ⟨⟨work,space⟩,_,limit,storage,stop⟩ := initial
  have clear : m.failure = none := by
    rw [stop]
    simp [Nat.not_lt.mpr small.nodes,Nat.not_lt.mpr small.links]
  rw [forecast,clear]
  exact debit_fits _ _ (by omega) (by omega)

end RustM4.HostRules

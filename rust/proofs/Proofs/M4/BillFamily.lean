import Proofs.M4.BillFresh
import Proofs.M4.BillWrite

/-! A single written clause uses the same address once as an arm
and once as a declaration. A conditional group takes a fresh body
for the declaration and charges each arm to its own raw address. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel RustM2 Lowering ParserRoom

variable {g h v : graph.Graph} {i : graph.Instance} {r : lower.Region}

abbrev Claims (g h : graph.Graph) (xs : List Nat) := Step g h (cost xs) (cost xs) free

theorem Step.chain {xs ys} (one : Claims g h xs) (two : Claims h v ys) :
    Claims g v (xs ++ ys) :=
  (one.trans two).adjust fun _ => by simp [cost,free]

theorem body {b j} (zero : r.bodies.val = 0) (call : lower.Region.body r b = .ok j) :
    j.val = b.val := by
  obtain ⟨_,read,eq⟩ := body_at r b (by
    have := b.hmax
    simp [Lowering.Room,zero,Usize.max,Usize.numBits] at this ⊢
    omega)
  cases Result.ok_injective (read.symm.trans call)
  simpa [Edge,zero] using eq

private theorem placed_body {c x} (zero : r.bodies.val = 0) (call : lower.Region.arm r c = .ok x) :
    x.body.val = c.body.val := by
  rw [lower.Region.arm] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,entry,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact body zero entry

private theorem append_arms {it : Iter raw.Clause} {xs : List raw.Clause} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g i = .ok h)
    (zero : r.bodies.val = 0) :
    Step g h free (cost (xs.map fun c => c.body.val)) free := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact (Step.refl _).adjust fun _ => by simp [cost,free]
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨x,place,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨list,push,call⟩ := returned call
    have first := Step.keep own {branch with kind := .Branch} rfl rfl rfl
    have step := Step.arm group {family with arms := list} (Host.pushedAny push) rfl rfl
    apply ((first.before step).trans (ih more call)).adjust
    intro k
    rw [placed_body zero place]
    rw [List.map_cons]
    have eq : ((head.body.val :: tail.map fun c => c.body.val).count k) =
        [head.body.val].count k + (tail.map fun c => c.body.val).count k :=
      by simpa only [List.singleton_append] using
        (show ([head.body.val] ++ (tail.map fun c => c.body.val)).count k = _
          from List.count_append)
    simp only [free,use,cost,eq]
    omega

theorem Step.family {text cs} (call : lower.Region.family r i cs text g = .ok h)
    (zero : r.bodies.val = 0) : Claims g h (Registry.arms cs) := by
  unfold lower.Region.family at call
  obtain ⟨o,read,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    have atHead : cs.branches.val[0]? = some head := by
      simpa [fetch] using read
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨id,entry,call⟩ := returned call
      obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
      obtain ⟨params,_,call⟩ := returned call
      obtain ⟨x,place,call⟩ := returned call
      obtain ⟨list,push,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have step := Step.arm edit {old with
        kind := .Written,parameters := params,arms := list} (Host.pushedAny push) rfl rfl
      have useHead : ∀ k, use head.body.val k ≤ cost (Registry.arms cs) k := by
        intro k
        cases eq : cs.branches.val with
        | nil => simp [eq] at atHead
        | cons c cs' =>
          rw [eq] at atHead
          have same : c = head := Option.some.inj atHead
          subst head
          unfold Registry.arms
          rw [eq,List.map_cons]
          change (([c.body.val].count k) : Int) ≤
            ↑(([c.body.val] ++ cs'.map fun (t : raw.Clause) => t.body.val).count k)
          rw [List.count_append]
          omega
      apply ((step.after (.names _ names)).trans (Step.declared stored)).adjust
      intro k
      change free k + use id.val k ≤ _ ∧ use x.body.val k + free k ≤ _ ∧ _
      rw [body zero entry,placed_body zero place]
      simpa only [free,zero_add,add_zero] using
        And.intro (useHead k) (And.intro (useHead k) (Int.le_refl 0))
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have add := append_arms (rest_start _) rows zero
    rw [deref_val] at add
    have step := ((Step.slot fresh).trans add).after (.names _ names)
    apply (step.trans (Step.declared stored)).adjust
    intro k
    simp only [free,earn,Registry.arms,cost,use,zero_add,add_zero]
    omega

end RustM4.Configured.Absent.Bill

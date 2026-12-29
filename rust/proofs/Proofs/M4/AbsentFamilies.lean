import Proofs.M4.AbsentEdit

/-! Converting a body into a branch, installing an ordinary head
and appending an arm all retain the output and open bundles. Only
a conditional family allocates an additional body. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

variable {h : graph.Graph} {r : lower.Region} {owner : graph.Instance}

private theorem arms {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g owner = .ok h) : Frame g h 0 := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .same rfl rfl rfl rfl
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨list,_,call⟩ := returned call
    have first := modify_body own {branch with kind := .Branch} rfl rfl
    have step := modify_body group {family with arms := list} rfl rfl
    exact (first.trans step).trans (ih more call)

theorem family {text cs} (call : lower.Region.family r owner cs text g = .ok h) :
    Frame g h 3 := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
      obtain ⟨params,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨list,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have step := modify_body edit {old with kind := .Written,parameters := params,arms := list}
        rfl rfl
      exact ((step.trans (.names _ names)).trans (declared stored)).raise (by decide)
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have step := (fresh slot).trans (arms (rest_start _) rows)
    exact (step.trans (.names _ names)).trans (declared stored)

end RustM4.Configured.Absent

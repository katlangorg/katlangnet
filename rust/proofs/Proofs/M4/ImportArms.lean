import Proofs.M4.ImportEarlier

/-! Conditional groups use a fresh family and translated branch
addresses. Ordinary groups write the translated head directly. -/

namespace RustM4.SourceImage.Imported.Stored

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h : graph.Graph} {i : Nat} {x : graph.Algorithm}
  {owner : graph.Instance} {r : lower.Region}

private theorem arm {a b} (call : lower.Region.arm r a = .ok b) :
    r.bodies.val ≤ b.body.val := by
  unfold lower.Region.arm at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,body,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact offset body

private theorem arms {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (old : Stored i x g) (prior : i < r.bodies.val) (past : i < owner.val)
    (call : lower.Region.family_loop it r g owner = .ok h) : Stored i x h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact old
  | cons c tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,formed,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨list,_,call⟩ := returned call
    have first := old.revised own {branch with kind := .Branch} (prior.trans_le (arm formed))
    exact ih more (first.revised group {family with arms := list} past) call

theorem family (old : Stored i x g) (prior : i < r.bodies.val) (past : i < owner.val)
    {text cs} (call : lower.Region.family r owner cs text g = .ok h) : Stored i x h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,body,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨params,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨list,_,call⟩ := returned call
      obtain ⟨⟨_,n⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have step := old.revised edit {a with kind := .Written,parameters := params,arms := list}
        (prior.trans_le (offset body))
      exact (step.names n).declared stored past
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,rows,call⟩ := returned call
    obtain ⟨⟨_,n⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨first,late⟩ := old.fresh slot
    have step := arms (rest_start _) first prior late rows
    exact (step.names n).declared stored past

end RustM4.SourceImage.Imported.Stored

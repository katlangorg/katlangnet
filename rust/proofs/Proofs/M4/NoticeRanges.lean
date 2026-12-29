import Proofs.M4.NoticeScan

/-! Reconstruct omitted ordinals from the stored contiguous range.
Ordinary siblings can share a range. Each row skips exactly the names
supplied by its own bindings. Non-shared entries require no lookup. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

abbrev Item := rewrite.forward.Omission

def needed (owns : graph.Name → Bool) (x : Item) : Bool :=
  match x.unless with
  | none => true
  | some n => !(owns n)

def Matches (s : scope.Scopes) (owner : graph.Instance) (owns : graph.Name → Bool)
    (xs : List Item) : Prop :=
  ∀ x ∈ xs, ∀ n, x.unless = some n →
    ∃ b, scope.Scopes.binding s owner n = .ok b ∧ b.isSome = owns n

variable {s : scope.Scopes} {owner : graph.Instance} {owns : graph.Name → Bool}
  {os : Omissions} {i last : Usize}

private theorem here {x xs} (matchRow : Matches s owner owns (x::xs))
    (hit : os.val[i.val]? = some x)
    (c : rewrite.Rewrites) (same : c.omissions = os) :
    rewrite.forward.Rewrites.omission c s owner i =
      .ok (if needed owns x then some x else none) := by
  rw [rewrite.forward.Rewrites.omission,RustM4.fetch,RustM2.deref_val,same,hit,bind_ok]
  cases eq : x.unless with
  | none => simp [eq,needed]
  | some n =>
    obtain ⟨b,read,present⟩ := matchRow x List.mem_cons_self n eq
    cases b <;> simp [eq,read,needed,← present,core.option.Option.is_some]

theorem range {xs after : List Item} (matchRow : Matches s owner owns xs)
    (stored : os.val.drop i.val = xs ++ after) (size : i.val + xs.length = last.val) :
    ∃ js, Positions s os owner last i js ∧ js.length = xs.countP (needed owns) := by
  induction xs generalizing i with
  | nil =>
    exact ⟨[],.stop (by simp [UScalar.lt_equiv] at size ⊢; omega),rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at size
    have lt : i < last := by rw [UScalar.lt_equiv]; omega
    have next : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
      have bound : last.val ≤ Usize.max := by
        simp only [Usize.max,Usize.numBits]
        exact Nat.le_sub_one_of_lt last.hBounds
      simpa using RustM3.add_val i 1#usize (by simp; omega)
    rw [List.cons_append] at stored
    have atI : os.val[i.val]? = some x := by
      rw [← List.head?_drop,stored]; rfl
    have tail : Matches s owner owns xs := fun _ h => matchRow _ (List.mem_cons_of_mem _ h)
    obtain ⟨js,ps,len⟩ := ih (i := core.num.Usize.saturating_add i 1#usize) tail
      (by rw [next,← List.drop_drop,stored]; rfl) (by omega)
    have read := here matchRow atI
    cases more : needed owns x with
    | false =>
      refine ⟨js,.skip lt ?_ ps,by simp [more,len]⟩
      intro c h
      simpa only [more,Bool.false_eq_true,↓reduceIte] using read c h
    | true =>
      refine ⟨i::js,.hit (x := x) lt ?_ ps,by simp [more,len]⟩
      intro c h
      simpa only [more,↓reduceIte] using read c h

theorem unshared (s : scope.Scopes) (owner : graph.Instance) {xs after : List Item}
    (plain : ∀ x ∈ xs, x.unless = none)
    (stored : os.val.drop i.val = xs ++ after) (size : i.val + xs.length = last.val) :
    ∃ js, Positions s os owner last i js ∧ js.length = last.val - i.val := by
  have matchesRow : Matches s owner (fun _ => false) xs := by
    intro x h n eq
    rw [plain x h] at eq
    contradiction
  obtain ⟨js,ps,len⟩ := range matchesRow stored size
  have all : needed (fun _ => false) = fun _ => true := by
    funext x
    unfold needed
    split <;> rfl
  simp [all] at len
  exact ⟨js,ps,by omega⟩

end RustM4.Reporting.Forward

import Proofs.M4.NoticeShared
import Proofs.M4.Directory

/-! The cache optimization is restricted to flat written signatures.
For those the pattern expansion is the original list, so the capture
directory and the scan see precisely the same names. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

private theorem shallow {g : graph.Graph} {items : Slice graph.Pattern} {j : Usize}
    {xs} (tail : items.val.drop j.val = xs)
    (flat : rewrite.forward.Rewrites.refused_ordinary_loop items true j = .ok true) :
    Patterns.Expansion g xs xs := by
  induction xs generalizing j with
  | nil => exact .empty
  | cons p ps ih =>
    have read : items.val[j.val]? = some p := by rw [← List.head?_drop,tail]; rfl
    have room := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).choose items.property
    have next : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 := by
      simpa using RustM3.add_val j 1#usize (by simp; omega)
    rw [rewrite.forward.Rewrites.refused_ordinary_loop] at flat
    simp only [↓reduceIte,RustM4.fetch,read,bind_ok,lift] at flat
    have off : rewrite.forward.Rewrites.refused_ordinary_loop items false
        (core.num.Usize.saturating_add j 1#usize) = .ok false := by
      rw [rewrite.forward.Rewrites.refused_ordinary_loop]
      rfl
    cases kind : p.kind <;> simp [kind,off] at flat
    exact .node (children := []) (below := []) (by simp [Patterns.Contents,Patterns.child,kind])
      .empty (ih (j := core.num.Usize.saturating_add j 1#usize)
        (by rw [next,←List.drop_drop,tail]; rfl) flat)

private theorem positioned (ps : List graph.Pattern) (id n : Usize) :
    (Ownership.pick id id n (ps.filterMap Ownership.named)).isSome = true ↔
      n ∈ ps.filterMap Patterns.capture := by
  induction ps with
  | nil => simp [Ownership.pick]
  | cons p ps ih =>
    cases kind : p.kind <;> simp [Ownership.named,Patterns.capture,kind,Ownership.pick,ih]
    split <;> simp_all [Patterns.capture]

theorem accounts {g s owner level items}
    (read : scope.Scopes.level s owner = .ok level)
    (found : graph.Graph.items g level.signature = .ok items)
    (flat : rewrite.forward.Rewrites.refused_ordinary_loop items true 0#usize = .ok true)
    (aligned : Ownership.Aligned s.captures)
    (visible : Ownership.Recorded g s level.signature)
    (closed : ∀ n, scope.Index.get s.inferred owner n = .ok none) :
    Accounts s owner items := by
  obtain ⟨ps,⟨v,placed,expansion⟩,recorded⟩ := visible
  simp only [graph.Graph.items,RustM4.fetch,RustM2.deref_val,placed,bind_ok] at found
  cases Result.ok_injective found
  have simple : Patterns.Expansion g v.val v.val := shallow (by simp [RustM2.deref_val]) flat
  cases Patterns.Expansion.unique expansion simple
  intro n
  obtain ⟨b,get,eq⟩ := Ownership.indexed aligned level.signature n
  have same : b = Ownership.pick level.signature level.signature n (v.val.filterMap Ownership.named) :=
    Option.ext (fun x => (eq x).trans (recorded n x).symm)
  refine ⟨b,?_,?_⟩
  · simp only [scope.Scopes.binding,read,bind_ok,get]
    cases b <;> simp [closed]
  rw [same,RustM2.deref_val]
  exact positioned _ _ _

end RustM4.Reporting.Forward

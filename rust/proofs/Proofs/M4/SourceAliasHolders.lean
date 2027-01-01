import Proofs.M4.SourceAliasPublish

/-! The detector and both branches of the rewriting pass publish
interleaved assignment holders before publishing the owner. Every
successful iteration keeps the owner's physical output. -/

namespace RustM4.Configured.AliasTrace

open Aeneas.Std katlang_kernel RustM2

abbrev Iter := core.slice.iter.Iter scope.Row

inductive Holders (it : Iter) (m : overlay.Map) (g : graph.Graph)
    (id prev : graph.Instance) (h : graph.Graph) : Prop where
  | detector {p} : overlay.Map.level_loop1 it m g id prev = .ok (h,p) →
      Holders it m g id prev h
  | absent : rewrite.Rewrites.body_loop0 it g m id prev = .ok h →
      Holders it m g id prev h
  | present : rewrite.Rewrites.body_loop2 it g m id prev = .ok h →
      Holders it m g id prev h

theorem source_holder_rows {g h : graph.Graph} {id prev : graph.Instance} {ns}
    {it : Iter} {m : overlay.Map} {xs : List scope.Row}
    (pending : Rest it xs) (rows : RowsAt g id ns)
    (run : Holders it m g id prev h) : RowsAt h id ns := by
  induction xs generalizing it g prev with
  | nil =>
    cases run with
    | detector call =>
      rw [overlay.Map.level_loop1.eq_def,exhausted pending,bind_ok] at call
      cases Result.ok_injective call
      exact rows
    | absent call =>
      rw [rewrite.Rewrites.body_loop0.eq_def,exhausted pending,bind_ok] at call
      cases Result.ok_injective call
      exact rows
    | present call =>
      rw [rewrite.Rewrites.body_loop2.eq_def,exhausted pending,bind_ok] at call
      cases Result.ok_injective call
      exact rows
  | cons row tail ih =>
    obtain ⟨next,get,later⟩ := RustM2.more pending
    cases run
    all_goals
      rename_i call
      first
      | rw [overlay.Map.level_loop1.eq_def,get,bind_ok] at call
      | rw [rewrite.Rewrites.body_loop0.eq_def,get,bind_ok] at call
      | rw [rewrite.Rewrites.body_loop2.eq_def,get,bind_ok] at call
      simp only [uncurry_apply_pair] at call
      split at call
      next different =>
        split at call
        · obtain ⟨_,pub,call⟩ := returned call
          have other : id ≠ row.container := by
            intro eq
            simp [eq] at different
          have saved := source_other_rows other rows pub
          first
          | exact ih later saved (.detector call)
          | exact ih later saved (.absent call)
          | exact ih later saved (.present call)
        first
        | exact ih later rows (.detector call)
        | exact ih later rows (.absent call)
        | exact ih later rows (.present call)
      first
      | exact ih later rows (.detector call)
      | exact ih later rows (.absent call)
      | exact ih later rows (.present call)

def Containers (g : graph.Graph) (m : overlay.Map) (id : graph.Instance)
    (xs : List scope.Row) (h : graph.Graph) : Prop :=
  ∃ it, Rest it xs ∧ Holders it m g id id h

end RustM4.Configured.AliasTrace

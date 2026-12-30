import Proofs.M4.FlagSite

/-! Bound the inner occurrence scan by the length of its unprocessed
suffix. Only the unused bits can change in the scope table. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {g : graph.Graph} {s : scope.Scopes} {c : Clause} {sites held : Nat}

theorem Routes.unused (h : Routes g s) (v) : Routes g {s with unused := v} :=
  ⟨h.size,h.entries,h.sites⟩

theorem Seeded.each_site {i : graph.Instance} {l : scope.Level} {j : Usize} {ns}
    (links : Edges g) (safe : Configured.Absent.Readable g) (routes : Routes g s)
    (seed : Seeded c sites held) (d : graph.Name) (level : s.levels.val[i.val]? = some l)
    (tail : l.occurrences.val.drop j.val = ns) (room : sites + ns.length ≤ Usize.max) :
    ∃ v t, Scopes.inspect_loop0_loop0 s g d c i j = .ok ({s with unused := v},t) ∧
      Seeded t (sites + ns.length) held := by
  induction ns generalizing s c j sites with
  | nil =>
    have endAt := List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)
    refine ⟨s.unused,c,?_,seed⟩
    rw [Scopes.inspect_loop0_loop0]
    simp [scope.Scopes.level,fetch,level,endAt]
  | cons n rest ih =>
    obtain ⟨head,more⟩ := Lifting.advance l.occurrences tail
    rw [List.length_cons] at room
    obtain ⟨v,t,step,valid⟩ := seed.site links safe routes (by omega) n d
    obtain ⟨w,u,run,ok⟩ := ih (routes.unused v) valid level more (by omega)
    refine ⟨w,u,?_,ok.more (by simp; omega) (Nat.le_refl _)⟩
    rw [Scopes.inspect_loop0_loop0]
    simpa [scope.Scopes.level,fetch,level,head,step,lift] using run

end RustM4.FixedMiss

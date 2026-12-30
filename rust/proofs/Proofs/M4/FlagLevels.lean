import Proofs.M4.FlagSites

/-! Inspect the enrolled owners. Charge each occurrence at most once
and cover every holder splice by the body's traversal cost, including
the cost of bodies whose region lets the scan skip them. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {g : graph.Graph} {s : scope.Scopes} {c : Clause} {sites held : Nat}

def fees {α} (cost : α → Nat) (xs : List α) (ids : List graph.Instance) :=
  total (fun i => (xs[i]?.map cost).getD 0) (ids.map (·.val))

theorem fee_head {α} (cost : α → Nat) {xs : List α} {i : graph.Instance} {x}
    (read : xs[i.val]? = some x) (rest : List graph.Instance) :
    fees cost xs (i::rest) = cost x + fees cost xs rest := by
  simp [fees,total,read]

theorem Seeded.levels (links : Edges g) (safe : Configured.Absent.Readable g)
    (routes : Routes g s) (seed : Seeded c sites held) (d : graph.Name) {j : Usize} {ids}
    (tail : s.order.val.drop j.val = ids) (bounds : ∀ i ∈ ids, i.val < g.bodies.val.length)
    (room : sites + fees occurrences s.levels.val ids ≤ Usize.max)
    (free : held + fees (bodyCost g) g.bodies.val ids ≤ Usize.max) :
    ∃ v t, Scopes.inspect_loop0 s g d c j = .ok (seeded {s with unused := v} t) ∧
      Seeded t (sites + fees occurrences s.levels.val ids)
        (held + fees (bodyCost g) g.bodies.val ids) := by
  induction ids generalizing s c j sites held with
  | nil =>
    have endAt := List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)
    refine ⟨s.unused,c,?_,seed⟩
    rw [Scopes.inspect_loop0]
    simp [fetch,endAt,seeded]
  | cons i rest ih =>
    obtain ⟨head,more⟩ := Lifting.advance s.order tail
    have low := bounds i (List.mem_cons_self ..)
    have later (k) (mem : k ∈ rest) := bounds k (List.mem_cons_of_mem _ mem)
    obtain ⟨l,level⟩ := Configured.Absent.element (low.trans_eq routes.size.symm)
    obtain ⟨a,body⟩ := Configured.Absent.element low
    rw [fee_head _ level] at room ⊢
    rw [fee_head _ body] at free ⊢
    have limit : splices g a ≤ bodyCost g a := by
      unfold splices bodyCost rowCount
      omega
    have atLevel : scope.Scopes.level s i = .ok l := by simp [scope.Scopes.level,fetch,level]
    rw [Scopes.inspect_loop0]
    by_cases zero : l.region.val = 0
    · obtain ⟨v,t,run,ok⟩ := ih routes seed more later (by omega) (by omega)
      refine ⟨v,t,?_,ok.more (by omega) (by omega)⟩
      simpa [fetch,head,atLevel,UScalar.eq_equiv,zero,lift] using run
    obtain ⟨u,put,seen⟩ := seed.hoisted links body (by omega)
    have size : sites + l.occurrences.val.length ≤ Usize.max := by
      change sites + occurrences l ≤ _
      omega
    obtain ⟨v,t,visit,next⟩ := seen.each_site (j := 0#usize) links safe routes d level
      (ns := l.occurrences.val) (by simp) size
    change Seeded t (sites + occurrences l) _ at next
    obtain ⟨w,z,run,ok⟩ := ih (routes.unused v) next more later
      (by change sites + occurrences l + fees occurrences s.levels.val rest ≤ _; omega) (by omega)
    refine ⟨w,z,?_,ok.more (by rw [Nat.add_assoc]) (by omega)⟩
    simpa [fetch,head,atLevel,UScalar.eq_equiv,zero,put,visit,lift] using run

end RustM4.FixedMiss

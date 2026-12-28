import Relations.M4.RoleInputs
import Proofs.M4.IndexLayout
import Proofs.M4.Missing

namespace RustM4.Roles

open Aeneas.Std katlang_kernel Ownership

variable {m : Inputs} {t u : Gates} {w w' : budget.Meter} {n : graph.Node}
  {i : graph.Instance} {j : graph.Patterns}

theorem Funded.empty {xs : List Pair} (cover : ∀ n k, m.gate n = some k → k ∈ xs)
    (room : xs.length ≤ Usize.max) (space : w.reads.val + (xs.map m.cost).sum ≤ w.max_reads.val)
    (clean : w.failure = none) :
    ∃ init, scope.Index.new Bool = .ok init ∧ Funded m init w := by
  obtain ⟨init,make,ok,len,blank⟩ := Ownership.empty Bool
  exact ⟨init,make,xs,Aligned.layout ok,(fun a b v h => by cases (blank a b v).mpr h),
    fun k key site => Or.inl (cover k key site),by simpa [len] using room,space,clean⟩

theorem Funded.hit (h : Funded m t w) (key : m.gate n = some (i,j))
    {b : Bool} (got : Entry t i j b) : m.missing n = !b := by
  obtain ⟨_,ok⟩ := h
  simp [Inputs.missing,key,ok.sound _ _ _ got]

/-- Accounting is by owner and pattern group. A cache miss removes one
reserved key. Any later visit of the same key can reuse its answer. -/
theorem Funded.miss (h : Funded m t w) (key : m.gate n = some (i,j))
    (absent : ¬∃ b, Entry t i j b) (paid : Bill w w' (m.cost (i,j))) :
    w'.failure = none ∧ ∃ u,
      scope.Index.insert t i j (m.supplied (i,j)) = .ok (true,u) ∧ Funded m u w' := by
  obtain ⟨keys,ok⟩ := h
  have inside := (ok.covered _ _ key).resolve_right (fun found => absent ⟨_,found⟩)
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem inside
  subst keys
  have slots := ok.slots
  have reads := ok.reads
  simp only [List.length_append,List.length_cons] at slots
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at reads
  have safe : w'.failure = none := by rw [paid.stop,ite_eq_right (by omega)]
  have count := paid.count
  rw [Nat.min_eq_left (by omega)] at count
  obtain ⟨fresh,u,added,aligned,iff,store⟩ :=
    insert ok.index.aligned i j (m.supplied (i,j)) (by omega)
  cases iff.mpr absent
  rw [ite_eq_left rfl] at store
  refine ⟨safe,u,added,xs ++ ys,Aligned.layout aligned,?_,?_,?_,?_,safe⟩
  · intro a b v atGate
    rcases (store.2 a b v).mp atGate with old|⟨rfl,rfl,rfl⟩
    · exact ok.sound a b v old
    rfl
  · intro node k g
    rcases ok.covered node k g with mem|old
    · simp only [List.mem_append,List.mem_cons] at mem
      rcases mem with l|rfl|r
      · exact Or.inl (List.mem_append_left _ l)
      · exact Or.inr ((store.2 _ _ _).mpr (Or.inr ⟨rfl,rfl,rfl⟩))
      exact Or.inl (List.mem_append_right _ r)
    exact Or.inr ((store.2 _ _ _).mpr (Or.inl old))
  · simp [store.1]
    omega
  · have same : w'.max_reads = w.max_reads := by rw [paid.fixed]
    rw [List.map_append,List.sum_append,same]
    omega

end RustM4.Roles

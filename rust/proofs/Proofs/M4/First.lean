import Proofs.M4.Differences
import Proofs.M4.Ranking

namespace RustM4.Written

open Aeneas.Std katlang_kernel Ownership

variable {xs : List Occurrence} {t : scope.Index graph.Instance}

theorem lookup (valid : Aligned t) (table : First xs t) (k : graph.Identity) :
    scope.Index.get t k 0#usize = .ok ((reference xs k).map (·.id)) :=
  searchable valid _ _ _ (fun id => (table k id).symm)

theorem missing {b : Occurrence} (valid : Aligned t) (table : First xs t)
    (miss : reference xs b.identity = none)
    (space : t.entries.val.length < Usize.max) :
    ∃ u, scope.Index.insert t b.identity 0#usize b.id = .ok (true,u) ∧ Aligned u ∧
      First (xs ++ [b]) u ∧ u.entries.val.length = t.entries.val.length + 1 := by
  obtain ⟨flag,u,call,aligned,fresh,added⟩ := insert valid b.identity 0#usize b.id space
  have yes := fresh.mpr (by
    rintro ⟨id,hit⟩
    have := (table _ _).mp hit
    simp [miss] at this)
  rw [yes] at call added
  obtain ⟨size,next⟩ := (show u.entries.val = t.entries.val ++ [b.id] ∧
    ∀ i j y, Entry u i j y ↔ Entry t i j y ∨
      (i = b.identity ∧ j = 0#usize ∧ y = b.id) from added)
  refine ⟨u,call,aligned,?_,by simp [size]⟩
  intro i id
  rw [next,table]
  by_cases same : i = b.identity
  · subst i
    unfold reference at *
    simp [List.find?_append,miss,eq_comm]
  unfold reference
  simp [List.find?_append,same,Ne.symm same]

theorem present {b a : Occurrence} (table : First xs t)
    (hit : reference xs b.identity = some a) : First (xs ++ [b]) t := by
  intro i id
  rw [table]
  unfold reference at *
  rw [List.find?_append]
  by_cases same : i = b.identity
  · subst i; simp [hit]
  simp [Ne.symm same]

theorem occurred {i a} (hit : reference xs i = some a) : a ∈ xs ∧ a.identity = i :=
  ⟨List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩

theorem append_prior {g s} {i a} (first : ∀ b ∈ xs, Stored g s b.id b)
    (current : Stored g s i a) :
    ∀ b ∈ xs ++ [a], Stored g s b.id b := by
  intro b mem
  rcases List.mem_append.mp mem with old|here
  · exact first _ old
  cases List.mem_singleton.mp here
  rwa [←current.address]

end RustM4.Written

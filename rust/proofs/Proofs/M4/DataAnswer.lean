import Relations.M4.Obligations
import Proofs.M4.DataBill

namespace RustM4

open Aeneas.Std katlang_kernel HostRules

/-- Only reachable declarations can participate in an identity clash. -/
theorem HostRules.DataRoot.distinct {g : graph.Graph} {e : host.Entry}
    (data : DataRoot g (Admit.start e)) : HostTree.Distinct g e := by
  intro d xs table here tour
  have noneWritten : xs.filterMap (Admit.Walk.written g) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p mem
    have kind := data _ table here p ((tour.exact p).mp mem)
    cases p <;> simp [HostRules.simple,Admit.Walk.written] at kind ⊢
  simp [Admit.Walk.stamps,noneWritten]

/-- At a data root, even a submission containing declarations does not
need the bound on keys for comparing written declarations. -/
theorem HostAnswer.data {s : host.Submission} {e : host.Entry} {g : graph.Graph}
    {a : alloc.vec.Vec host.Access} (answer : HostAnswer s e g a)
    (words : s.arena.names.words.val.length < Usize.max) (onlyData : DataRoot g (Admit.start e)) :
    (∃ v, PlainResult g (Admit.start e) v) ∧
    (∀ v, host.submit s e = .ok ⟨g,a,e,v⟩ ↔
      PlainResult g (Admit.start e) v) ∧
    (host.submit s e = .ok ⟨g,a,e,.Admitted⟩ ↔
      FitsData g (Admit.start e)) ∧
    (host.submit s e = .ok ⟨g,a,e,.Admitted⟩ →
      ∀ l stage, HostTree.Image g a.val l e stage →
        HostTree.Judged l g .Admitted stage) := by
  obtain ⟨v,got,_,charge,correct⟩ := answer.verdict words (.inl onlyData.distinct)
  have bill := charge onlyData
  have same {w} (other : host.submit s e = .ok ⟨g,a,e,w⟩) : v = w := by
    cases Result.ok_injective (got.symm.trans other)
    rfl
  refine ⟨⟨v,bill⟩,?_,?_,?_⟩
  · intro w
    constructor
    · intro other
      rwa [← same other]
    · intro result
      rwa [← data_unique onlyData bill result]
  · rw [← covered onlyData v bill]
    exact ⟨same,fun eq => eq ▸ got⟩
  intro admitted l stage image
  cases same admitted
  rcases correct l stage image (by intro f _ h; cases h) with stop|ok
  · obtain ⟨⟨_,_,_,_,eq⟩,_⟩ := stop
    contradiction
  exact ok

end RustM4

import Proofs.M4.Component
import KatLangArityLaws.SignatureCompletionLaws

namespace RustM4.Rounds.Law

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {p : Law} {r : Reading} {x : Facts} {a : State} {ks : List Key}

/-- The local proof interface need not mention rounds, snapshots,
settlement, the size of the ledger or any chosen signature. -/
structure PerKey (p : Law) : Prop where
  live : p.ks ≠ []
  unique : p.ks.Nodup
  same : ∀ a r x, p.Current a r x → Faithful p.decode a.graph
  installed : ∀ a r x t xs, p.Current a r x → Updates (tick r) t p.ks xs →
    Matches p.decode a.graph p.ks xs (p.step x) → p.domain a t
  member : ∀ a r x k, p.Current a r x → k ∈ p.ks →
    (∃ (b : State) (ans : signature.Answer),
      visit p.context (tick r) a k = .ok (some ans,b.graph,b.bill) ∧
      Continues p.decode a.graph b.graph ∧ p.Current b r x ∧
      Encodes p.decode b.graph ans (nextFact p.system p.opened p.members p.lower x.get k.val)) ∨
    (∃ b : State, visit p.context (tick r) a k = .ok (none,b.graph,b.bill) ∧
      b.bill.failure ≠ none)

theorem each (localLaw : PerKey p) (ok : p.Current a r x) (inside : ks ⊆ p.ks) :
    (∃ (b : State) (xs : List Answer),
      Simultaneous p.context (tick r) a ks b xs ∧
      Continues p.decode a.graph b.graph ∧ p.Current b r x ∧
      Matches p.decode b.graph ks xs (p.step x)) ∨
    (∃ b, Incomplete p.context (tick r) a ks b ∧ b.bill.failure ≠ none) := by
  induction ks generalizing a with
  | nil => exact .inl ⟨a,[],.nil,fun _ _ h => h,ok,by intro j k h; simp at h⟩
  | cons k ks ih =>
    have active := inside List.mem_cons_self
    rcases localLaw.member a r x k ok active with ⟨u,ans,run,first,now,answer⟩ | ⟨u,run,fail⟩
    · rcases ih now (fun j h => inside (List.mem_cons_of_mem k h)) with
        ⟨b,xs,more,last,done,entries⟩ | ⟨b,broken,failed⟩
      · refine .inl ⟨b,some ans::xs,.cons run more,fun i y h => last _ _ (first i y h),done,?_⟩
        intro j q read
        cases j with
        | zero =>
          simp at read
          subst q
          have member : k.val ∈ p.members := List.mem_map.mpr ⟨k,active,rfl⟩
          refine ⟨ans,rfl,?_⟩
          rw [step,roundStep_of_mem _ _ _ _ _ member]
          exact last _ _ answer
        | succ j => exact entries j q read
      exact .inr ⟨b,.cons run broken,failed⟩
    exact .inr ⟨u,.halt run,fail⟩

theorem simultaneous (localLaw : PerKey p) : p.Good := by
  refine ⟨localLaw.live,localLaw.unique,?_⟩
  intro a r x ok
  rcases each localLaw ok (List.Subset.refl p.ks) with ⟨b,xs,visit,retain,final,values⟩ | bad
  · exact .inl ⟨b,xs,visit,final.clean,retain,localLaw.same _ _ _ final,values,
      fun t update => localLaw.installed _ _ _ t xs final update values⟩
  exact .inr bad

end RustM4.Rounds.Law

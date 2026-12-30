import Proofs.M4.ImportDirect

/-! A cache hit charges the completed weight before touching either
destination. On success it records both the cached splice and the
parent's direct import. Neither path consumes a fresh request. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

inductive Reuse (l : Loader) (g : graph.Graph) (n : reports.Reports) (r : Request)
    (u : graph.Unit) (s : modules.source.Source) (id : graph.Instance) :
    Loader → graph.Graph → reports.Reports → Prop where
  | over {out} : ¬ l.state.aggregate.val + s.weight.val ≤ l.limits.aggregate.val →
      reports.Reports.record n .Loading r.site (.Loading (.Aggregate r.target.url s.weight
        (core.num.Usize.saturating_add l.state.aggregate s.weight) l.limits.aggregate true))
        .Error = .ok out →
      Reuse l g n r u s id (missing l) g out
  | paid {b k h} : l.state.aggregate.val + s.weight.val ≤ l.limits.aggregate.val →
      k.state.aggregate.val = l.state.aggregate.val + s.weight.val →
      Receipt (charged l s.weight) b r u true →
      Replacement g h r.literal.node r.literal.holder id →
      Direct b k r.context.owner u →
      Reuse l g n r u s id k h n

variable {l k : Loader} {g h base : graph.Graph} {r : Request} {u : graph.Unit}
    {s : modules.source.Source} {id : graph.Instance} {price : Nat}
    {rs : List Resource} {units : List graph.Unit} {x : Step} {todo : List Step}

private theorem retains {owner} (step : Direct l k owner u) :
    k.work = l.work ∧ k.state.aggregate = l.state.aggregate ∧
      k.limits = l.limits ∧ k.state.requests = l.state.requests := by
  cases step <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem spare_after_charge (price : Nat) (lim : k.limits = l.limits)
    (req : k.state.requests = l.state.requests)
    (paid : l.state.aggregate.val ≤ k.state.aggregate.val) : spare price k ≤ spare price l := by
  have same : remaining k = remaining l := by simp only [remaining,lim,req]
  unfold spare
  rw [lim,same]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left price (Nat.sub_le_sub_left paid _)) _) _

private theorem reserve (before : Discovery.Reserve price l g (x :: todo))
    (cap : Capacity h (spare price l)) (lim : k.limits = l.limits)
    (req : k.state.requests = l.state.requests)
    (paid : l.state.aggregate.val ≤ k.state.aggregate.val) :
    Discovery.Reserve price k h todo ∧ rank k todo < rank l (x :: todo) := by
  have same : remaining k = remaining l := by simp only [remaining,lim,req]
  have le := spare_after_charge price lim req paid
  have stack := before.stack
  refine ⟨⟨cap.less le,by rw [List.length_cons] at stack; omega⟩,?_⟩
  simp [rank,same]

theorem reuse (prior : Files rs l.capacity l.profile base l.state g units)
    (stack : Stack l.work todo) (before : Discovery.Reserve price l g (x :: todo))
    (atUnit : Recorded l.state u s) (root : s.root = some id) (complete : s.completed = true)
    (literal : FromLiteral rs g r.literal.node s)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (earlier : ∃ e ∈ l.state.splices.val, e.unit = u)
    (room : l.state.splices.val.length < Usize.max) (parent : ParentRoom l.state r.context.owner)
    (limit : l.limits.aggregate.val < Usize.max) (n : reports.Reports) :
    ∃ k h out, cache.Loader.hit l g n r u = .ok (k,h,out) ∧ Reuse l g n r u s id k h out ∧
      Files rs l.capacity l.profile base k.state h units ∧ Stack k.work todo ∧
      Discovery.Reserve price k h todo ∧ rank k todo < rank l (x :: todo) := by
  have payment := charge l n r s.weight true limit
  have read := lookup atUnit
  split at payment
  · rename_i fits
    obtain ⟨bill,sum⟩ := payment
    obtain ⟨b,h,write,receipt,change⟩ := SourceImage.splice (a := charged l s.weight)
      r true atUnit.1 atUnit.2 root (splice_site literal which) room
    have billed : Files rs l.capacity l.profile base (charged l s.weight).state g units :=
      prior.move rfl (.refl _) rfl (fun _ m => m)
    have valid := billed.splice atUnit root literal which (iff_of_true rfl earlier)
      (fun _ => complete) receipt change
    obtain ⟨splices,rfl,log⟩ := receipt
    let mid := {charged l s.weight with state := {(charged l s.weight).state with splices}}
    have space : ParentRoom mid.state r.context.owner := by
      rcases parent with top|⟨p,seen,bound⟩
      · exact .inl top
      exact .inr ⟨p,seen,bound⟩
    obtain ⟨k,link,add⟩ := append_direct space u
    obtain ⟨work,amount,lim,req⟩ := retains add
    have total : k.state.aggregate.val = l.state.aggregate.val + s.weight.val := by
      rw [amount]
      exact sum
    refine ⟨k,h,n,?_,.paid fits total ⟨splices,rfl,log⟩ change add,valid.direct add,
      work.symm ▸ stack,reserve before (before.graph.splice change) lim req (by omega)⟩
    simp only [cache.Loader.hit,read,bind_ok,bill,uncurry_apply_pair,ite_true,write]
    rw [link,bind_ok]
  rename_i high
  obtain ⟨out,bill,report⟩ := payment
  refine ⟨_,_,_,?_,.over high report,prior.missing,stack,
    reserve before before.graph rfl rfl (Nat.le_refl _)⟩
  simp only [cache.Loader.hit,read,bind_ok,bill,uncurry_apply_pair,Bool.false_eq_true,ite_false]

end RustM4.SourceImage.Imported

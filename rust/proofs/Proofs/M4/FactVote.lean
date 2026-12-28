import Proofs.M4.Calculated

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {a : Assignment} {s : Reading} {d : Domain} {o : Outlook}
variable {mask : List Nat} {read : Votes.Decoding} {seen : Rows}
variable {env : scope.Scopes} {sys : signature.System} {g : graph.Graph} {r : Votes.Rule}

/-- The chosen data is the snapshot from before support was tested.
The state returning from that search can belong to a different trial. -/
theorem fact_vote (c : Computes o d env sys) (aligned : agrees h o d read)
    (start : o.ready g s) (closed : Complete a.values.val)
    (length : a.values.val.length = h.keys.length) (computed : o.computed a s)
    (valid : validClass h.keys mask) (fit : belongs h.keys a mask)
    (agreesWith : h.goal (positions h.keys mask))
    (ok : Votes.Count read r seen) (less : r.grounded.val < 2)
    (has : (h.model.keys.any fun k => cells h mask k == .meaningless) = false) (m : budget.Meter) :
    ∃ snapshot vote g' s' m' r',
      signature.rounds.Reading.snapshot s (alloc.vec.Vec.deref d.keys) = .ok snapshot ∧
      signature.search.Domain.support d g env sys s m a = .ok (vote,g',s',m') ∧
      signature.search.Rule.record r vote snapshot = .ok r' ∧
      (m'.failure = none → o.ready g' s' ∧ Votes.Count read r' (seen ++ [h.row mask])) := by
  have diff : h.keys.Nodup := by rw [aligned.1];exact c.distinct
  obtain ⟨vec,snap,decoded⟩ := (facts diff aligned computed valid fit).2 has
  obtain ⟨keys,_,meaning,total,check,_⟩ := aligned
  have consistent : o.meaning = meanings h.model h.fuel d.links.val := by rw [←keys];exact meaning
  obtain ⟨v,u,x,clock,call,result⟩ := grounded_reference c check start closed
    (by rwa [←keys]) (prior := mask) (by rwa [←keys]) (by rwa [←keys]) consistent
    (by rw [←keys]; exact total) m
  obtain ⟨r',record,count⟩ := Votes.record ok less decoded v
  refine ⟨vec,v,u,x,clock,r',snap,call,record,fun good => ?_⟩
  obtain ⟨ready,answer⟩ := result good
  rw [←keys] at answer
  rw [confirm diff total valid agreesWith,ite_eq_right (by simp [has]),←answer]
  exact ⟨ready,count⟩

end RustM4.Support

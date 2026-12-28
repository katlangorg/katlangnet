import Proofs.M4.WorkSlots
import Proofs.M4.Priority
import Proofs.M4.ChildOrder
import Relations.M4.OutsideClauses
import Relations.M4.Loading

namespace RustM4.Loading.ScanProof

open Aeneas.Std katlang_kernel modules.discover

variable {g : graph.Graph} {root : graph.Instance} {keyName : graph.Name}

def Valid (g : graph.Graph) (root : graph.Instance) : Task → Prop
  | .Body i c => c.branch = none → Outside g root (.body i)
  | .Row n c | .Children n c _ => c.branch = none → Outside g root (.term n)

structure Good (g : graph.Graph) (root : graph.Instance) (keyName : graph.Name) (s : Scan) : Prop where
  directive : s.directive = keyName
  sites : Deferred s.sites.val = true
  work : HoldsCells (Valid g root) s.work

theorem Good.add {s : Scan} {p : walk.Pending Task} {x}
    (h : Good g root keyName s) (next : Valid g root x)
    (push : walk.Pending.push s.work x = .ok p) : Good g root keyName {s with work := p} :=
  ⟨h.directive,h.sites,h.work.push next push⟩

theorem nested {c d term p} (h : modules.discover.Context.nested c term p = .ok d) :
    d.branch = c.branch := by
  unfold modules.discover.Context.nested at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  simp [modules.discover.Context.with,modules.discover.Context.below,lift] at h
  subst d
  rfl

theorem not_directive {n : graph.Node} {args} (outside : Outside g root (.term n))
    (rule : OnlyInClauses g root keyName)
    (found : modules.directive g keyName n = .ok (some args)) : False := by
  unfold modules.directive at found
  obtain ⟨e,get,found⟩ := returned found
  cases t : e.term <;> rw [t] at found
  case Call f xs =>
    obtain ⟨callee,read,found⟩ := returned found
    have ne := rule.absent n e f xs callee outside ((Admit.expr_iff ..).mp get) t
      ((Admit.expr_iff ..).mp read)
    cases z : callee.term <;> rw [z] at found
    case Read word =>
      by_cases same : word = keyName
      · exact ne (by rw [z,same])
      simp [same] at found
    all_goals simp at found
  all_goals simp at found

end RustM4.Loading.ScanProof

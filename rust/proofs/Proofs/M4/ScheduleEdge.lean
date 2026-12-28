import Proofs.M4.Bridge
import Proofs.M4.InspectionTable

namespace RustM4.Structural

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {w : Walk} {e : Arc} {f : preflight.Frame}
variable {extra : Usize}

def moved (f : preflight.Frame) : preflight.Frame :=
  {f with next := core.num.Usize.saturating_add f.next 1#usize}

def down (q : Profile) (f : preflight.Frame) (extra : Usize) (e : Arc) : preflight.Path :=
  ⟨core.num.Usize.saturating_add f.path.prior extra,
    match q with | .Source => anchored e.site f.path.nearest | _ => f.path.nearest⟩

theorem schedule_edge (out : Outgoing g w.profile f (some e))
    (charge : preflight.transition g f.part e.part w.profile = .ok extra)
    {xs} (tasks : Stack w.work xs) (cap : xs.length + 2 ≤ Usize.max) :
    ∃ work, preflight.Walk.next w g f = .ok {w with work} ∧
      Stack work (.Visit e.part (down w.profile f extra e) :: .Return (moved f) extra :: xs) := by
  obtain ⟨u,put,under⟩ := Stack.push tasks (.Return (moved f) extra) (by omega)
  obtain ⟨v,push,top⟩ := Stack.push under (.Visit e.part (down w.profile f extra e)) (by simp;omega)
  unfold moved at put
  unfold down at push
  refine ⟨v,?_,top⟩
  unfold Outgoing at out
  rw [preflight.Walk.next,out,bind_ok]
  simp only [lift,bind_ok,charge]
  rcases w with ⟨_,_,_,_,_,profile,_⟩
  cases site : e.site with
  | none =>
    cases profile <;> simp [site,anchored] at push <;> simp [put,push]
  | some loc =>
    cases profile <;> by_cases root : loc.unit.val = 0 <;>
      simp [site,anchored,root] at push <;> simp [graph.Site.in_document,eqval,root,put,push]

end RustM4.Structural

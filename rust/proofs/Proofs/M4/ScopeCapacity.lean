import Proofs.M4.ScopeTally

/-! Freshness buys one slot, even if the underlying table has the
maximum representable length. These are counts of the occupied
sites and levels, independent of how often the work stack revisits
a shared expression or body. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {base math a : graph.Algorithm} {l outer : scope.Level} {e : scope.Entry}
  {ts jobs : Jobs}

theorem Census.site_room {n : graph.Node} {id : graph.Instance} (bound : Census g s)
    (openSite : s.sites.val[n.val]? = some none) (here : s.levels.val[id.val]? = some l) :
    l.occurrences.val.length < Usize.max := by
  have taken := at_most_total occurrences (List.mem_of_getElem? here)
  have spare := at_most_total absent (List.mem_of_getElem? openSite)
  change 1 ≤ _ at spare
  have := bound.visits
  have cap : g.nodes.val.length ≤ Usize.max := by simp
  change occurrences l < Usize.max
  omega

theorem Census.level_room {i j : graph.Instance} (bound : Census g s)
    (vacant : s.levels.val[i.val]? = some l) (free : l.ingress = none)
    (here : s.levels.val[j.val]? = some outer) :
    l.written.val = [] ∧ s.order.val.length < Usize.max ∧
    s.regions.val.length < Usize.max ∧ s.unused.val.length < Usize.max ∧
    outer.children.val.length < Usize.max := by
  have spare := at_most_total unassigned (List.mem_of_getElem? vacant)
  rw [show unassigned l = 1 by simp [unassigned,free]] at spare
  have rooms := bound.entered
  have cap : g.bodies.val.length ≤ Usize.max := by simp
  have order : s.order.val.length < Usize.max := by omega
  have size := at_most_total descendants (List.mem_of_getElem? here)
  rw [bound.edges] at size
  exact ⟨bound.empty l (List.mem_of_getElem? vacant) free,order,
    bound.deferred.trans_lt order,bound.unused.trans_lt order,size.trans_lt order⟩

theorem Census.visit {n : graph.Node} {r : scope.Occurrence} (bound : Census g s)
    (valid : n.val < g.nodes.val.length) (alive : hasParent s r.owner)
    (validNext : ∀ x, g.nodes.val[n.val]? = some x → ∃ next, continues g p n r x.term = some next)
    (room : ts.length < Usize.max) : Permitted g p s ts (.Visit n r) := by
  have served : n.val < s.sites.val.length := by rwa [bound.sites]
  have assigned := List.getElem?_eq_getElem served
  cases h : s.sites.val[n.val] with
  | none =>
    rw [h] at assigned
    obtain ⟨level,here,_⟩ := alive
    have read := List.getElem?_eq_getElem valid
    obtain ⟨_,next⟩ := validNext _ read
    exact .occurrence read assigned here next room (bound.site_room assigned here)
  | some old => exact .present r (by rwa [h] at assigned)

end RustM4.Ownership

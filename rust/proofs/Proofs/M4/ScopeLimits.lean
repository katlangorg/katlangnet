import Proofs.M4.ScopeAllocation

/-! Every prefix still has indexed entries, live ancestors and a
vacant slot for every new visit. The remaining allocation conditions
are necessary as well as sufficient for the original bound. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

theorem permitted_of_limits (links : Edges g) (count : Census g s)
    {x} (work : LocatedWork g p s (x::ts)) (room : Limits g s ts x) :
    Permitted g p s ts x := by
  have task := work.2 _ List.mem_cons_self
  cases x with
  | Enter => exact count.enter work.1 task room
  | Visit n r =>
    by_cases empty : s.sites.val[n.val]? = some none
    · exact count.visit task.1 task.2 (fun _ read => next_visit links read) (room empty)
    have low : n.val < s.sites.val.length := by rw [count.sites];exact task.1
    have read := List.getElem?_eq_getElem low
    cases slot : s.sites.val[n.val] <;> rw [slot] at read
    · exact (empty read).elim
    exact .present r read
  | Children n r i =>
    have inside : n.val < g.nodes.val.length := task.1
    have read := List.getElem?_eq_getElem inside
    obtain ⟨_,order,_⟩ := node_links links read
    exact .childrenAt r i read order (room.2 _ _ read order) room.1

theorem Initial.located {base math} {id : graph.Instance}
    (seed : Initial s g p base math) (data : Outer g p base math) (links : Edges g)
    (read : g.bodies.val[id.val]? = some a) : LocatedWork g p s (firstTask p id a) := by
  obtain ⟨_,_,_,_,_,_,_,_,levels⟩ := seed.levels
  have bound := (List.getElem?_eq_some_iff.mp data.bindings.1).choose
  have diff : p.math.val ≠ p.owner.val :=
    fun h => data.separate (UScalar.eq_of_val_eq h.symm)
  have alive : hasParent s p.owner := by
    rw [seen]
    simp [marker,levels,diff,bound]
  refine ⟨alive,?_⟩
  intro task mem
  cases List.mem_singleton.mp mem
  have fields := links.entries _ (List.mem_of_getElem? read)
  exact ⟨(List.getElem?_eq_some_iff.mp read).choose,fields.2.2.1,alive,trivial⟩

def FitsWork (g : graph.Graph) (p : prelude.Prelude) (i : graph.Instance)
    (a base math : graph.Algorithm) : Prop :=
  ∀ s, Initial s g p base math → ∀ t x ts,
    Prefix g p s (firstTask p i a) t (x::ts) → Limits g t ts x

theorem safe_iff {base math} {id : graph.Instance}
    (links : Edges g) (data : Outer g p base math) (read : g.bodies.val[id.val]? = some a) :
    SafeGraph g p id a base math ↔ FitsWork g p id a base math := by
  constructor
  · intro safe s start t x ts path
    exact (safe s start t x ts path).limits
  intro fits s start t x ts path
  exact permitted_of_limits links (path.census start.census)
    (path.located links (start.located data links read)) (fits s start t x ts path)

end RustM4.Ownership

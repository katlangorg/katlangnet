import Proofs.M4.ScopeStack
import Proofs.M4.ScopeLimits

/-! A single bound on the submitted graph pays for every work
stack along the traversal. Pattern expansion and the binder index
are accounted for separately. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {i : graph.Instance} {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

def StackSpace (g : graph.Graph) : Prop :=
  1 + g.nodes.val.length + total (bodyCost g) g.bodies.val ≤ Usize.max

def CaptureRoom (g : graph.Graph) (s : scope.Scopes) (e : scope.Entry) : Prop :=
  ∃ ps, NamesAt g e.signature ps ∧ ps.length < Usize.max ∧
    s.captures.entries.val.length + ps.length ≤ Usize.max

theorem Funded.room (work : Funded g p s ts) (paid : Paid g p s) (room : StackSpace g) :
    outstanding ts ≤ Usize.max := by
  have bound := paid.total_cost (bodyCost g)
  unfold StackSpace at room
  unfold Funded pendingCost at work
  omega

theorem Funded.prepare (work : Funded g p s (.Enter e :: ts)) (paid : Paid g p s)
    (room : StackSpace g) (links : Edges g) (placed : Distributed g)
    (read : g.bodies.val[e.body.val]? = some a)
    (here : s.levels.val[e.body.val]? = some l) (free : l.ingress = none)
    (slots : CaptureRoom g s e) : Allocation g s ts e a := by
  have seen := List.mem_of_getElem? read
  have fields := links.entries _ seen
  have bound := paid.next_cost (bodyCost g) read here free
  unfold StackSpace at room
  unfold Funded pendingCost at work
  rw [outstanding] at work
  have fee : ts.length + bodyCost g a ≤ Usize.max := by omega
  unfold bodyCost at fee
  refine ⟨placed.capacity paid read here free,slots,?_,?_⟩
  · have out := List.getElem?_eq_getElem fields.2.1
    refine ⟨_,_,⟨_,out,rfl⟩,holder_sizes links seen,?_⟩
    rw [rowCount,show rowWidth g a.output = _ from
      (containsRows.length (g := g) (k := a.output) ⟨_,out,rfl⟩).symm] at fee
    unfold total at fee
    omega
  split
  · omega
  have opened := List.getElem?_eq_getElem fields.1
  refine ⟨_,⟨_,opened,rfl⟩,?_⟩
  intro rows write
  have length : rowWidth g a.opens = _ :=
    (containsRows.length (g := g) (k := a.opens) ⟨_,opened,rfl⟩).symm
  rw [length] at fee
  rw [write.count read]
  omega

theorem limits_at {base math x} (start : Initial s g p base math) (data : Outer g p base math) (links : Edges g)
    (placed : Distributed g) (room : StackSpace g)
    (children_fit : ∀ q ∈ g.nodes.val, ∃ xs, children g q.term = some xs ∧ xs.length ≤ Usize.max)
    (path : Prefix g p s (firstTask p i a) t (x::ts))
    (captures : ∀ e : scope.Entry, x = .Enter e →
      ∀ l, t.levels.val[e.body.val]? = some l → l.ingress = none → CaptureRoom g t e) :
    Limits g t ts x := by
  have work := path.funded start.funded
  have paid := path.paid (start.paid data)
  have length := work.room paid room
  cases x with
  | Enter =>
    intro _ _ read here free
    exact work.prepare paid room links placed read here free (captures _ rfl _ here free)
  | Visit =>
    rw [outstanding] at length
    exact fun _ => length
  | Children =>
    rw [outstanding] at length
    refine ⟨length,?_⟩
    intro q xs read child
    obtain ⟨_,order,fit⟩ := children_fit q (List.mem_of_getElem? read)
    cases Option.some.inj (order.symm.trans child)
    exact fit

theorem allocation_bound {base math} (data : Outer g p base math) (links : Edges g)
    (placed : Distributed g) (room : StackSpace g)
    (children_fit : ∀ q ∈ g.nodes.val, ∃ xs, children g q.term = some xs ∧ xs.length ≤ Usize.max)
    (captures : ∀ s, Initial s g p base math → ∀ t e ts,
      Prefix g p s (firstTask p i a) t (.Enter e :: ts) →
      ∀ l, t.levels.val[e.body.val]? = some l → l.ingress = none → CaptureRoom g t e) :
    FitsWork g p i a base math := by
  intro s start t x ts path
  apply limits_at start data links placed room children_fit path
  rintro e rfl
  exact captures s start t e ts path

end RustM4.Ownership

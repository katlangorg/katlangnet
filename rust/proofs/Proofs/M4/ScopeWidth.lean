import Proofs.M4.ScopePayment

/-! Any fresh body's next property vector fits, even if the
name directory currently holds every earlier declaration. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

theorem subcost {xs ys : List Nat} (sp : xs.Subperm ys) (f : Nat → Nat) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  obtain ⟨_,perm,part⟩ := sp
  rw [←(perm.map f).sum_eq]
  clear perm
  induction part with
  | slnil => exact le_rfl
  | cons | cons_cons => simp only [List.map_cons,List.sum_cons] at *; omega

def feeAt (g : graph.Graph) (cost : graph.Algorithm → Nat) (i : Nat) :=
  ((g.bodies.val[i]?).map cost).getD 0

theorem Paid.total_cost (prior : Paid g p s) (cost : graph.Algorithm → Nat) :
    total (feeAt g cost) (charged s p) ≤ total cost g.bodies.val := by
  have within : (charged s p).Subperm (List.range g.bodies.val.length) :=
    prior.once.subperm fun {_} mem => List.mem_range.mpr (prior.bound _ mem)
  apply (subcost within (feeAt g cost)).trans
  apply Nat.le_of_eq
  unfold total
  congr 1
  apply List.ext_getElem
  · simp
  intro j inRange _
  have low : j < g.bodies.val.length := by simpa using inRange
  simp [feeAt,List.getElem?_eq_getElem low]

theorem Paid.next_cost (prior : Paid g p s) (cost : graph.Algorithm → Nat)
    {i : graph.Instance} (read : g.bodies.val[i.val]? = some a)
    (level : s.levels.val[i.val]? = some l) (free : l.ingress = none) :
    total (feeAt g cost) (charged s p) + cost a ≤ total cost g.bodies.val := by
  have unique := List.nodup_cons.mpr ⟨prior.fresh level free,prior.once⟩
  have within : (i.val :: charged s p).Subperm (List.range g.bodies.val.length) := by
    apply unique.subperm
    intro k hit
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hit with rfl|before
    · exact (List.getElem?_eq_some_iff.mp read).choose
    exact prior.bound k before
  have all : (List.range g.bodies.val.length).map (feeAt g cost) =
      g.bodies.val.map cost := by
    apply List.ext_getElem
    · simp
    intro j inRange _
    have low : j < g.bodies.val.length := by simpa using inRange
    simp [feeAt,List.getElem?_eq_getElem low]
  have fit := subcost within (feeAt g cost)
  rw [all,List.map_cons,List.sum_cons,Nat.add_comm,show feeAt g cost i.val = cost a by
    simp [feeAt,read]] at fit
  exact fit

theorem Distributed.capacity (placed : Distributed g) (prior : Paid g p s)
    {i : graph.Instance} (read : g.bodies.val[i.val]? = some a)
    (level : s.levels.val[i.val]? = some l) (free : l.ingress = none) :
    s.properties.entries.val.length + a.properties.val.length ≤ Usize.max := by
  have fit := prior.next_cost propertyCount read level free
  rw [show total propertyCount g.bodies.val = g.members.val.length from placed] at fit
  exact (Nat.add_le_add_right prior.width _).trans (fit.trans (by simp))

end RustM4.Ownership

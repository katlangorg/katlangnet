import Proofs.M4.MarkAlias

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {xs : List Part} {s : Order}
    {i : graph.Instance} {k : graph.Parent}

theorem body_entry (table : Table g d) (t : Tally g d xs s)
    (one : (xs ++ [(.Body i : Part)]).Nodup) (inside : xs ++ [.Body i] ⊆ d.nodes)
    (room : xs.length+s.after.val.length < Usize.max) :
    ∃ a r, graph.Graph.body g i = .ok a ∧ a.pending = false ∧
      admission.order.Order.record s g i true = .ok r ∧
      Tally g d (xs ++ [.Body i]) r ∧ r.after = s.after ∧ r.shared = s.shared := by
  have read := table.read (.Body i) (inside (by simp))
  generalize edges : d.children (.Body i) = cs at read
  cases read with
  | @body _ a ms found props _ =>
    have key : written g (.Body i) = identity true a i := by
      simp only [written,found,identity,Option.bind_eq_bind,Option.bind_some]
      cases a.kind <;> rfl
    obtain ⟨o,call,h,same,shared⟩ := stamp t (by omega) found key
    obtain ⟨r,done,ok,kept,rest⟩ := h.finish table one inside rfl found props (.inr edges) (by rwa [same])
    exact ⟨a,r,(body_iff ..).mpr found,table.direct _ (List.mem_of_getElem? found),
      call.trans done,ok,kept.trans same,rest.trans shared⟩

theorem level_entry (table : Table g d) (t : Tally g d xs s)
    (one : (xs ++ [(.Level k : Part)]).Nodup) (inside : xs ++ [.Level k] ⊆ d.nodes)
    (room : xs.length+s.after.val.length < Usize.max) :
    ∃ l r, graph.Graph.level g k = .ok l ∧
      admission.order.Order.record s g l.view false = .ok r ∧
      Tally g d (xs ++ [.Level k]) r ∧ r.after = s.after ∧ r.shared = s.shared := by
  have read := table.read (.Level k) (inside (by simp))
  generalize edges : d.children (.Level k) = cs at read
  cases read with
  | @level _ l a ms lookup found props _ =>
    have key : written g (.Level k) = identity false a l.view := rfl
    have addr : stored g (.Level k) = some l.view := by simp [stored,lookup]
    obtain ⟨o,call,h,same,shared⟩ := stamp t (by omega) found key
    obtain ⟨x,seen,kind⟩ := table.views _ _ lookup
    rw [found] at seen
    cases seen
    obtain ⟨r,done,ok,kept,rest⟩ := h.finish table one inside addr found props (.inl kind) (by rwa [same])
    exact ⟨l,r,by simp [graph.Graph.level,fetch,lookup],call.trans done,ok,kept.trans same,rest.trans shared⟩

end RustM4.Admit.Walk

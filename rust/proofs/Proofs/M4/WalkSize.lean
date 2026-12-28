import Relations.M4.ShortWalk
import Proofs.Unicode

/-! Relate the graph measure to the iterative work stack. A call may
reuse its visit record. The expanded size pays for the longer path in
that case too, without an assumption about the memo table. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

variable {g : graph.Graph} {xs : List PendingPart} {n t : Nat} {p : Part}

theorem Travel.weaken (h : Travel g xs n) (le : n ≤ t) : Travel g xs t := by
  induction h generalizing t with
  | done => exact .done
  | enter simple _ _ skip visit =>
    cases t with
    | zero => omega
    | succ t => exact .enter simple (skip (by omega)) (visit (by omega))
  | last kids endAt _ ih =>
    cases t with
    | zero => omega
    | succ t => exact .last kids endAt (ih (by omega))
  | child simple kids edge next _ ih =>
    cases t with
    | zero => omega
    | succ t => exact .child simple kids edge next (ih (by omega))

private def Pays (g : graph.Graph) (p : Part) (n : Nat) : Prop :=
  ∀ {xs t}, Travel g xs t → n+t ≤ Usize.max → Travel g (.enter p::xs) (n+t)

private theorem more {es : List Arc} {weight : Arc → Nat}
    (plain : simple p) (kids : Children g true p es)
    (each : ∀ e ∈ es, Pays g e.part (weight e)) (rest : Travel g xs t)
    {j : Usize} {ys : List Arc} (tail : es.drop j.val = ys)
    (bounds : j.val + ys.length ≤ Usize.max)
    (room : 1 + ys.length + (ys.map weight).sum + t ≤ Usize.max) :
    Travel g (.more p j::xs) (1 + ys.length + (ys.map weight).sum + t) := by
  induction ys generalizing j with
  | nil =>
    have endAt := List.drop_eq_nil_iff.mp tail
    simpa [Nat.add_comm] using Travel.last (j := j) kids (List.getElem?_eq_none endAt) rest
  | cons e ys ih =>
    have lt : j.val < es.length := by
      by_contra! h
      rw [List.drop_eq_nil_of_le h] at tail
      cases tail
    rw [List.drop_eq_getElem_cons lt] at tail
    obtain ⟨eq,next⟩ := List.cons.inj tail
    have read : es[j.val]? = some e := by rw [List.getElem?_eq_getElem lt,eq]
    simp only [List.length_cons,List.map_cons,List.sum_cons] at room bounds ⊢
    let k := core.num.Usize.saturating_add j 1#usize
    have step : k.val = j.val + 1 := by
      simpa using RustM3.add_val j 1#usize (by simp; omega)
    have suffix := ih (j := k) (by rwa [step]) (by omega) (by omega)
    have visit := each e (List.mem_of_getElem? read) suffix (by omega)
    have out := Travel.child plain kids read step visit
    rw [show 1 + (ys.length + 1) + (weight e + (ys.map weight).sum) + t =
      weight e + (1 + ys.length + (ys.map weight).sum + t) + 1 by omega]
    exact out

private theorem pays (count : Counted g p n) : Pays g p n := by
  induction count with
  | @node p es weight plain kids _ ih =>
    intro xs t rest cap
    have visit := more (j := 0#usize) (ys := es) plain kids ih rest (by simp)
      (by simp; omega) (by omega)
    have skip := rest.weaken (show t ≤ 1 + es.length + (es.map weight).sum + t by omega)
    have result := Travel.enter plain skip visit
    rw [show 2 + es.length + (es.map weight).sum + t =
      1 + es.length + (es.map weight).sum + t + 1 by omega]
    exact result

theorem Counted.travel (count : Counted g p n) (cap : n ≤ Usize.max) :
    Travel g [.enter p] n :=
  pays count (t := 0) .done cap

end RustM4.HostRules

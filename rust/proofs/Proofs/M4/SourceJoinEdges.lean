import Proofs.M4.BodyEdges
import Proofs.M4.Weights

/-! Child reads of a completed declaration scan. A terminal read past
the properties gives an actual word-sized bound for the payload.
This is available even when no global diagram was constructed. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Structural RustM2

def Finished (g : graph.Graph) (xs : List Part) (p : Part) :=
  ∃ stop : Usize, preflight.edges.child g p stop true = .ok none ∧
    ∀ k : Usize, k.val < stop.val →
      ∃ e, preflight.edges.child g p k true = .ok (some e) ∧
        ((∀ i, e.part ≠ .Body i) → e.part ∈ xs)

namespace Finished

variable {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {stop k : Usize} {xs : List Part}

private theorem word (k : Usize) : k.val ≤ Usize.max := by
  simp only [Usize.max,Usize.numBits]
  exact Nat.le_sub_one_of_lt k.hBounds

private theorem terminal (read : g.bodies.val[i.val]? = some a)
    (last : preflight.edges.child g (.Body i) stop true = .ok none) :
    preflight.edges.members g i stop = .ok none := by
  change preflight.edges.body g i stop true = _ at last
  rw [preflight.edges.body,(Admit.body_iff _ _ _).mpr read,bind_ok] at last
  cases h : a.parent <;> rw [h] at last
  · exact last
  simp only [ite_true] at last
  obtain ⟨⟨_,_⟩,_,last⟩ := returned last
  obtain ⟨_,_,last⟩ := returned last
  simp only [lift,bind_ok] at last
  split at last
  · simp [preflight.edges.one] at last
  exact last

private theorem length (read : g.bodies.val[i.val]? = some a)
    (last : preflight.edges.members g i stop = .ok none) :
    a.properties.val.length + (payload a).length + 1 ≤ stop.val := by
  rw [preflight.edges.members,(Admit.body_iff _ _ _).mpr read,bind_ok] at last
  split at last
  · simp [preflight.edges.one] at last
  next nz =>
    have step := Ownership.step_one nz
    simp only [lift,bind_ok] at last
    obtain ⟨o,seen,last⟩ := returned last
    cases o with
    | some m =>
      obtain ⟨_,_,last⟩ := returned last
      obtain ⟨_,_,last⟩ := returned last
      split at last <;> simp at last
    | none =>
      have endAt : a.properties.val[(core.num.Usize.saturating_sub stop 1#usize).val]? =
          none := by simpa only [fetch,deref_val,Result.ok.injEq] using seen
      have count := List.getElem?_eq_none_iff.mp endAt
      simp only [payload_edges read,Result.ok.injEq,
        List.getElem?_eq_none_iff,RustM3.sub_val] at last
      simp at last
      simp [RustM3.sub_val] at count step
      omega

private theorem before (read : g.bodies.val[i.val]? = some a)
    (range : k.val < Usize.max) (needed : k.val = 0 ∨
      a.kind ≠ .Family ∧ k.val < a.properties.val.length + (payload a).length + 1)
    {e} (call : preflight.edges.child g (.Body i) k true = .ok (some e)) :
    preflight.edges.members g i k = .ok (some e) := by
  change preflight.edges.body g i k true = _ at call
  rw [preflight.edges.body,(Admit.body_iff _ _ _).mpr read,bind_ok] at call
  cases h : a.parent <;> rw [h] at call
  · exact call
  simp only [ite_true] at call
  obtain ⟨⟨kind,family⟩,tag,call⟩ := returned call
  obtain ⟨count,cost,call⟩ := returned call
  simp only [lift,bind_ok] at call
  split at call
  next eq =>
    have index := congrArg (fun x : Usize => x.val) eq
    simp only [saturated] at index
    simp at index
    rcases needed with first | ⟨other,lt⟩
    · omega
    have size : count.val = (payload a).length := by
      cases defn : a.kind <;> simp [defn] at tag other <;>
        obtain ⟨rfl,rfl⟩ := tag <;> simp at cost <;> subst count <;> simp [payload,defn]
    omega
  exact call

theorem opens (done : Finished g xs (.Body i)) (read : g.bodies.val[i.val]? = some a) :
    preflight.Part.Rows a.opens false ∈ xs := by
  obtain ⟨stop,last,prior⟩ := done
  have room := length read (terminal read last)
  have short : (0#usize).val < stop.val := by simp; omega
  obtain ⟨e,call,kept⟩ := prior _ short
  have get := before read (short.trans_le (word stop)) (.inl rfl) call
  rw [preflight.edges.members,(Admit.body_iff _ _ _).mpr read,bind_ok] at get
  simp [preflight.edges.one] at get
  subst e
  exact kept fun _ => nofun

theorem field (done : Finished g xs (.Body i)) (read : g.bodies.val[i.val]? = some a)
    (ordinary : a.kind ≠ .Family) {e : Arc} (hit : e ∈ payload a)
    (visible : ∀ j, e.part ≠ .Body j) : e.part ∈ xs := by
  obtain ⟨stop,last,prior⟩ := done
  have room := length read (terminal read last)
  obtain ⟨n,lt,atN⟩ := List.getElem_of_mem hit
  obtain ⟨k,idx⟩ : ∃ k : Usize, k.val = a.properties.val.length + n + 1 := by
    have bound : a.properties.val.length + n + 1 < stop.val := by omega
    exact ⟨Usize.ofNatCore (a.properties.val.length + n + 1) (bound.trans stop.hBounds),rfl⟩
  have short : k.val < stop.val := by omega
  obtain ⟨x,call,kept⟩ := prior k short
  have get := before read (short.trans_le (word stop)) (.inr ⟨ordinary,by omega⟩) call
  have nz : k ≠ 0#usize := by intro h; simp [h] at idx
  rw [preflight.edges.members,(Admit.body_iff _ _ _).mpr read,bind_ok,ite_eq_right nz] at get
  have hitN := List.getElem?_eq_getElem lt
  rw [atN] at hitN
  simp [lift,fetch,RustM3.sub_val,idx,payload_edges read,hitN] at get
  subst x
  exact kept visible

end Finished
end RustM4.Clauses

import Proofs.M4.ProjectionPlaces
import Proofs.M4.ProjectionEntries

/-! Read a literal, a parameter occurrence or a nullary call at its
actual site. Only a source reference used as a parameter enters the
capture index. A spread opens one argument before this comparison. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

variable {a : Analysis} {n : graph.Node} {m : graph.Member}

set_option maxHeartbeats 800000 in
theorem Reads.expression (h : Reads a) (atM : m.val < a.program.members.val.length)
    (atN : n.val < a.program.nodes.val.length) (w : syntax.Expression) (argument : Bool) :
    ∃ r, projection.expression a m n w argument = .ok r := by
  obtain ⟨e,read,address⟩ := node h.table atN
  rw [projection.expression,read,bind_ok]
  cases extent : e.extent with
  | none => exact ⟨_,rfl⟩
  | some site =>
    obtain ⟨b,comp⟩ := compare_site (some site) w.span
    simp only [comp,bind_ok]
    cases b with
    | false => exact ⟨_,rfl⟩
    | true =>
      simp only [↓reduceIte]
      cases w.term with
      | Literal v =>
        obtain ⟨r,test⟩ := constant e.term v
        simp only [test,bind_ok]
        cases r <;> exact ⟨_,rfl⟩
      | Reference _ =>
        cases argument with
        | true => exact ⟨_,rfl⟩
        | false =>
          obtain ⟨p,get,valid⟩ := property h.table atM
          simp only [Bool.false_eq_true,↓reduceIte,get,bind_ok]
          cases term : e.term with
          | Parameter key =>
            obtain ⟨o,source,held⟩ := h.origin read (by rw [term];trivial)
            simp only [source,bind_ok]
            cases o with
            | none => exact ⟨_,rfl⟩
            | some i =>
              obtain ⟨atI,r,ref⟩ := held i rfl
              simp only [ref,bind_ok]
              cases r.resolution with
              | Parameter selected =>
                obtain ⟨orig,expr,_⟩ := node h.table atI
                simp only [expr,bind_ok]
                cases orig.term with
                | Read original =>
                  obtain ⟨found,completed⟩ := captures h.layout h.index valid key
                  simp only [completed,bind_ok]
                  split
                  · exact ⟨_,rfl⟩
                  split
                  · exact ⟨_,rfl⟩
                  cases found <;> exact ⟨_,rfl⟩
                | _ => exact ⟨_,rfl⟩
              | _ => exact ⟨_,rfl⟩
          | _ => exact ⟨_,rfl⟩
      | Nullary _ =>
        cases argument with
        | false => exact ⟨_,rfl⟩
        | true =>
          simp only [↓reduceIte]
          cases term : e.term with
          | Call target args =>
            rw [term] at address
            obtain ⟨x,y⟩ := call_links address
            obtain ⟨yes,member⟩ := h.member x atM
            obtain ⟨v,bundle,_⟩ := rows h.table y
            simp only [member,bundle,core.slice.Slice.is_empty,bind_ok]
            cases yes <;> simp only [Bool.false_eq_true,↓reduceIte]
            · exact ⟨_,rfl⟩
            split <;> exact ⟨_,rfl⟩
          | _ => exact ⟨_,rfl⟩

end RustM4.DeliveryProof

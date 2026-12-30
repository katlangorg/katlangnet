import Proofs.M4.ProjectionSupply

/-! Follow the application check in order, from the owner and
its stored rows to the actual arguments of a matched call.
No premise rules out a refusal. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

variable {a : Analysis} {m : graph.Member} {row : graph.Node}

set_option maxHeartbeats 1600000 in
theorem Reads.application (h : Reads a) (atM : m.val < a.program.members.val.length)
    (atRow : row.val < a.program.nodes.val.length) (w : syntax.Application) :
    ∃ r, projection.application a m row w = .ok r := by
  obtain ⟨decl,member,owner⟩ := property h.table atM
  obtain ⟨proc,get,valid,_⟩ := body h.table owner
  obtain ⟨same,matchName⟩ := compare_site decl.site w.name
  obtain ⟨opens,bundle,_⟩ := rows h.table valid.1
  obtain ⟨o,single,good⟩ := one h.table valid.2.1
  simp only [projection.application,member,get,bind_ok,matchName]
  cases decl.site with
  | none => exact ⟨_,rfl⟩
  | some site =>
    cases same with
    | false => exact ⟨_,rfl⟩
    | true =>
      simp only [↓reduceIte]
      cases proc.kind with
      | Written =>
        simp only [bind_ok,↓reduceIte,bundle,single,alloc.vec.Vec.is_empty,core.slice.Slice.is_empty]
        split
        · exact ⟨_,rfl⟩
        split
        · exact ⟨_,rfl⟩
        split
        case isFalse => exact ⟨_,rfl⟩
        split
        case isFalse => exact ⟨_,rfl⟩
        split
        · exact ⟨_,rfl⟩
        split
        · exact ⟨_,rfl⟩
        cases o with
        | none => exact ⟨_,rfl⟩
        | some item =>
          obtain ⟨root,read,address⟩ := node h.table atRow
          simp only [read,bind_ok]
          cases term : root.term with
          | Call callee args =>
            rw [term] at address
            obtain ⟨x,y⟩ := call_links address
            obtain ⟨atSite,siteTest⟩ := compare_site root.site w.site
            obtain ⟨yes,test⟩ := h.member x atM
            simp only [siteTest,test,bind_ok]
            cases root.site with
            | none => exact ⟨_,rfl⟩
            | some _ =>
              cases atSite with
              | false => exact ⟨_,rfl⟩
              | true =>
                cases yes with
                | false => exact ⟨_,rfl⟩
                | true =>
                  obtain ⟨ps,params⟩ := parameters h.table owner (alloc.vec.Vec.deref w.parameters)
                  obtain ⟨e,expr⟩ := h.expression atM (good item rfl) w.body false
                  obtain ⟨v,supply⟩ := h.supply atM y (alloc.vec.Vec.deref w.arguments)
                  simp only [↓reduceIte,params,expr,supply,bind_ok]
                  cases ps <;> cases e <;> cases v <;> exact ⟨_,rfl⟩
          | _ => exact ⟨_,rfl⟩
      | _ => exact ⟨.Err .Syntax,by simp⟩

end RustM4.DeliveryProof

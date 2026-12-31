import Proofs.M4.SourceCopyPayload
import Proofs.M4.Priority

/-! Edits install copies of stored bodies. Lookup may extend the name
table, and redirection changes a property record, but neither resizes
the lists for which a written comparison needs space. -/

namespace RustM4.Clauses.CopyPayload

open Aeneas.Std katlang_kernel RustM2

variable {g h : graph.Graph} {a : Analysis} {root : graph.Instance}

private theorem lookup {s owner answer}
    (call : admission.joining.lookup a g owner s = .ok (answer,h)) :
    ∃ names, h = {g with names := names} := by
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨_,rfl⟩

private theorem current (g : graph.Graph) (n) : CopyPayload g {g with names := n} :=
  ⟨rfl,rfl,rfl,rfl,fun x hit => ⟨x,hit,rfl,rfl⟩⟩

theorem install {edit ok}
    (call : admission.joining.install a g root edit = .ok (ok,h)) : CopyPayload g h := by
  unfold admission.joining.install at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact current g g.names
  | some arm =>
    cases flag : arm.pending <;> simp only [flag,Bool.false_eq_true,↓reduceIte] at call
    case false => cases Result.ok_injective call; exact current g g.names
    obtain ⟨⟨fromId,u⟩,first,call⟩ := returned call
    obtain ⟨names,rfl⟩ := lookup first
    cases fromId with
    | none => cases Result.ok_injective call; exact current g _
    | some fromId =>
      obtain ⟨⟨toId,u⟩,second,call⟩ := returned call
      obtain ⟨names',rfl⟩ := lookup second
      cases toId with
      | none => cases Result.ok_injective call; exact current g _
      | some toId =>
        obtain ⟨prop,_,call⟩ := returned call
        obtain ⟨block,read,call⟩ := returned call
        have origin : block ∈ g.bodies.val :=
          List.mem_of_getElem? ((Admit.body_iff ..).mp read)
        rw [copied,bind_ok] at call
        cases out : edit.output_from <;> rw [out] at call
        case' some =>
          obtain ⟨⟨src,y⟩,found,call⟩ := returned call
          obtain ⟨_,rfl⟩ := lookup found
          cases src
          case none => cases Result.ok_injective call; exact current g _
          obtain ⟨_,_,call⟩ := returned call
          obtain ⟨_,_,call⟩ := returned call
          obtain ⟨_,_,call⟩ := returned call
          split at call
          all_goals try (cases Result.ok_injective call; exact current g _)
          obtain ⟨_,_,call⟩ := returned call
          split at call
          all_goals try (cases Result.ok_injective call; exact current g _)
        all_goals
          cases ops : edit.opens_from <;> rw [ops] at call
          case' some =>
            obtain ⟨⟨src,y⟩,found,call⟩ := returned call
            obtain ⟨_,rfl⟩ := lookup found
            cases src
            case none => cases Result.ok_injective call; exact current g _
            obtain ⟨_,_,call⟩ := returned call
            obtain ⟨_,_,call⟩ := returned call
        all_goals
          cases flag : edit.fresh <;>
            simp only [flag,Bool.false_eq_true,↓reduceIte,graph.Graph.fresh,lift,
              bind_ok,uncurry_apply_pair] at call
          all_goals
            obtain ⟨v,push,call⟩ := returned call
            obtain ⟨⟨target,_⟩,_,call⟩ := returned call
            cases target <;> cases Result.ok_injective call <;>
              refine ⟨rfl,rfl,rfl,rfl,?_⟩
            all_goals
              intro b hit
              change b ∈ v.val at hit
              rw [Access.Root.appended push] at hit
              rcases List.mem_append.mp hit with old | new
              · exact ⟨b,old,rfl,rfl⟩
              cases List.mem_singleton.mp new
              exact ⟨block,origin,rfl,rfl⟩

end RustM4.Clauses.CopyPayload

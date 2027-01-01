import Proofs.M4.SourceEnteringLoaded
import Proofs.M4.SourceInitialFallback

/-! The fallback of a dot is a name or one Grace around a name. The parser
stores it that way, and lowering moves both entries together. A splice
replaces a call, so it meets neither of them, and a tag changes only a
body. So every loaded program keeps this shape. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Clauses
open SourceAdmission.SourceBranches SourceImage

variable {g h : graph.Graph}

/-- A splice can replace a call only. No fallback and no operand of its
marker is one, so both stay where they are. -/
theorem fallbacks_splice {node : graph.Node} {holder id word}
    (old : ReadFallbacks g) (call : Literal g node word)
    (edit : Replacement g h node holder id) : ReadFallbacks h := by
  cases holder with
  | some =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact old
  | none =>
    obtain ⟨_,nodes,_,rfl,set⟩ := edit
    obtain ⟨f,_,args,_,_,_,_,_,_,_,_,_,was,_⟩ := call
    have keep : ∀ (i : Nat) z, g.nodes.val[i]? = some z → (∀ f args, z.term ≠ .Call f args) →
        nodes.val[i]? = some z := by
      intro i z at_ other
      by_cases same : node.val = i
      · subst same
        cases Option.some.inj (at_.symm.trans was)
        exact (other _ _ rfl).elim
      rw [set,List.getElem?_set_ne same]
      exact at_
    intro z mem n key s a f dot
    change z ∈ nodes.val at mem
    rw [set] at mem
    rcases List.mem_or_eq_of_mem_set mem with before | rfl
    · obtain ⟨v,read,shape⟩ := old z before n key s a f dot
      rcases shape with ⟨q,bare⟩ | ⟨j,left,right,w,q,wrap,inner,bare⟩
      · exact ⟨v,keep _ _ read (by simp [bare]),.inl ⟨q,bare⟩⟩
      exact ⟨v,keep _ _ read (by simp [wrap]),
        .inr ⟨j,left,right,w,q,wrap,keep _ _ inner (by simp [bare]),bare⟩⟩
    cases dot

theorem fallbacks_lasting : Lasting ReadFallbacks where
  started read stage :=
    Fallbacks.initial read (SourceScheduledResolution.open_names _ _ _ _ read).1 stage
  renamed _ old := old
  marked old edit := by
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact old
  spliced := fallbacks_splice
  lowered read old _ index fit call :=
    Fallbacks.lowered (SourceScheduledResolution.open_names _ _ _ _ read).1 index fit old call
  slotted old slot := by
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨_,_,slot⟩ := returned slot
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective slot)
    exact old

theorem source_request_fallbacks : ∀ t cap profile ops policy inputs d l,
    CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
      parser.parse t cap profile = .ok d →
        acquire t d profile ops policy inputs = .ok l → ReadFallbacks l.program :=
  fun _ _ _ _ _ _ _ _ fit legal read call => fallbacks_lasting.loaded fit legal read call

end RustM4.Configured.SourceEntering

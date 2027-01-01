import Proofs.M4.SourceSettlingSettled

/-! The detection adds flat lists only, one at most for each inferred input.
All inferred inputs together stay far below the room that the loaded lists
leave. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (ended detected_of blank_map)

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter} {g h : graph.Graph} {t : overlay.Map}

/-- A longer table of lists keeps every flat form. -/
theorem expansion_kept (more : g.patterns.val <+: h.patterns.val) {ps ys : List graph.Pattern}
    (flat : Patterns.Expansion g ps ys) : Patterns.Expansion h ps ys := by
  induction flat with
  | empty => exact .empty
  | @node p _ _ _ _ link _ _ one two =>
    refine .node ?_ one two
    cases at_ : Patterns.child p with
    | none => rw [at_] at link; exact link
    | some i =>
      rw [at_] at link
      obtain ⟨v,read,rfl⟩ := link
      exact ⟨v,(List.prefix_iff_getElem?.mp more _
        (List.getElem?_eq_some_iff.mp read).choose).trans
          ((List.getElem?_eq_getElem _).symm.trans read),rfl⟩

private theorem plain : ∀ ps : List graph.Pattern, (∀ p ∈ ps, ∃ b, p.kind = .Bind b) →
    Patterns.Expansion g ps ps
  | [], _ => .empty
  | p::ps, all => by
    obtain ⟨b,kind⟩ := all p (List.mem_cons_self ..)
    exact .node (below := []) (by simp [Patterns.child,kind,Patterns.Contents]) .empty
      (plain ps fun q hit => all q (List.mem_cons_of_mem _ hit))

/-- The parameter lists of a detected program have short flat forms, and all lists together
stay below one bound. -/
theorem source_detected_lists (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    (∀ v ∈ g.patterns.val, ∃ ys, Patterns.Expansion g v.val ys ∧ ys.length ≤ 134217728) ∧
    (g.patterns.val.map fun v => v.val.length).sum ≤ 150994944 := by
  have settled := state.toSettled
  obtain ⟨old,count,wide⟩ := settled_lists settled
  have facts := detected_of narrow few state clean
  have last := ended narrow few settled clean
  obtain ⟨_,x,extend,detect,_⟩ := state
  obtain ⟨_,start⟩ := settled.start
  obtain ⟨_,news,table,less⟩ := detection_fits (settled_ready narrow few settled clean)
    (blank_map settled.input start) extend (detect clean)
  have added : (news.map fun v => v.val.length).sum ≤ 8388608 := by
    refine less.trans ?_
    have each : ∀ i ∈ s.order.val, inferred f i ≤
        (2 * SourceScheduledSettlement.span a.scopes i : Nat) := by
      intro i _
      unfold inferred
      cases read : f.summaries.val[i.val]? with
      | none => exact Nat.zero_le _
      | some x => exact last.wide i x read
    have bound := List.sum_le_sum each
    have all := last.all
    unfold SourceReachedSettlement.total at all
    rw [last.order] at bound ⊢
    rw [List.sum_map_mul_left] at bound
    omega
  refine ⟨fun v mem => ?_,by rw [table,List.map_append,List.sum_append]; omega⟩
  rw [table,List.mem_append] at mem
  rcases mem with was|new
  · obtain ⟨ys,flat,short⟩ := old v was
    exact ⟨ys,expansion_kept facts.patterns flat,short⟩
  have size := List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun v : alloc.vec.Vec graph.Pattern => v.val.length) new)
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp new
  have here : g.patterns.val[a.program.patterns.val.length+j]? = some v := by
    rw [table,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact read
  exact ⟨v.val,plain _ (facts.flat _ v (Nat.le_add_right _ _) here),by omega⟩

end RustM4.Configured.SourceSettling

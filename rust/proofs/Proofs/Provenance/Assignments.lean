import Proofs.Provenance.Declarations

/-! The target cover goes from the first marker or name to the last name. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t u : Token} {loc id : Span} {b : Term} {f : Syntax.Form}
  {a : Syntax.Arm} {ps : List Pat} {items : Items}

theorem PageOk.targetItem (h : PageOk s) :
    Traced s (PatAt s) (Grammar.targetItem s) := by
  unfold Grammar.targetItem
  apply Traced.seq h.peek
  intro m marker
  apply Traced.seq (starsAt _)
  intro k _
  apply Traced.seq h.consume
  intro t nameAt
  have full := AtEdges.join marker nameAt
  have mode : ModeAt s (if k = 1 ∧ adjacent m t then .collect m.span else .fixed) := by
    split
    · exact marker
    trivial
  apply Traced.optionally (k = 1 ∧ adjacent m t = false) (problem full _ _)
  apply Traced.optionally (k > 1) (problem full _ _)
  apply Traced.seq (bindingAt nameAt)
  intro _ _
  apply Traced.seq h.peek
  intro u _
  dsimp only
  split
  · apply Traced.seq h.peek
    intro first seen
    apply Traced.seq (starsAt _)
    intro _ _
    apply Traced.seq h.prior
    intro last final
    apply Traced.seq (problem (AtEdges.join seen final) _ _)
    exact fun _ _ => .pure (.bind nameAt mode)
  exact .pure (.bind nameAt mode)

theorem PageOk.targets (h : PageOk s) :
    Traced s (All (PatAt s)) (Grammar.targets s) := by
  unfold Grammar.targets
  apply Traced.seq h.targetItem
  intro x ok
  apply Traced.seq h.peek
  intro t _
  split
  · exact .pure (single ok)
  apply Traced.seq h.consume
  exact fun _ _ => .need trivial fun _ a => .pure (All.cons ok a)

theorem coverAt (h : All (PatAt s) ps) (ok : targetCover ps = some loc) : AtEdges s loc := by
  cases ps with
  | nil => simp [targetCover] at ok
  | cons a xs =>
    have first := h.head
    have last := h _ (List.getLast_mem (by simp))
    unfold targetCover at ok
    rw [List.getLast?_eq_some_getLast (by simp)] at ok
    generalize (a::xs).getLast _ = b at last ok
    cases first <;> try contradiction
    cases last <;> try contradiction
    rename_i id k nameAt mode z l endAt _
    cases k <;> simp at ok <;> subst loc <;>
      first | exact AtEdges.join nameAt endAt | exact AtEdges.join mode endAt

theorem clashesAt (s : Source) (items : Items) {xs : List Span} (ok : All (AtEdges s) xs) :
    All (Ordinary s) (clashes s items xs) := by
  intro x mem
  obtain ⟨⟨id,i⟩,atIdx,get⟩ := List.mem_filterMap.mp mem
  have hit : id ∈ xs := by
    have := List.mem_map_of_mem (f := Prod.fst) atIdx
    simpa using this
  dsimp only at get
  split at get
  · cases get; exact ⟨(ok _ hit).present,rfl⟩
  contradiction

end

/-! Corrected assignments retain original token coverage, including the warning over the target list. -/

section

variable {s : Source} {loc id : Span} {ps : List Pat} {items : Items} {p q : Point}

theorem firstCollector {mark : Span} (ok : All (PatAt s) ps)
    (pick : ps.find? matchesCollect = some (.bind id (.collect mark))) :
    AtEdges s (across mark id) := by
  cases ok _ (List.mem_of_find?_eq_some pick) with
  | bind nameAt kind => exact AtEdges.join kind nameAt

set_option maxHeartbeats 1500000 in
theorem PageOk.assignment (h : PageOk s) (state : ItemsAt s items) (place : Place) :
    Traced s (ItemsAt s) (assignmentRule s place items) := by
  unfold assignmentRule
  apply Traced.seq (reading s)
  intro p _
  apply Traced.need
  · trivial
  intro ps ok
  dsimp only [join]
  cases eq : targetCover ps with
  | none => exact .exclude
  | some loc =>
    have nameAt := coverAt ok eq
    apply Traced.optionally (place matches .parenthesis) (problem nameAt _ _)
    apply Traced.seq (h.expect _)
    intro _ _
    apply Traced.seq (reading s)
    intro earlier _
    apply Traced.need
    · trivial
    intro rows valid
    dsimp only [join]
    split
    case' isTrue =>
      split
      case' h_1 =>
        rename_i id mark pick
        apply Traced.seq (problem (firstCollector ok pick) _ _)
        intro _ _
      case h_2 => exact .exclude
    all_goals
      have good := repairAt ps ok false false
      apply Traced.seq (reading s)
      intro q _
      apply Traced.seq (noteList (clashesAt s items (namesAt good)))
      intro _ _
      apply Traced.seq (P := fun _ => True)
      · exact reviseLog (fun _ log => log)
      intro _ _
      have decl (n k : Nat) : DeclAt s (.assignment n k (repair false false ps) (.mk [] [] rows false)) :=
        .assignment good (.mk (nil _) (nil _) valid)
      repeat' first
        | exact Traced.pure (state.declare (decl _ _))
        | apply Traced.seq (emit nameAt _ _)
        | (intro)
        | split

end

end RustM3.Provenance

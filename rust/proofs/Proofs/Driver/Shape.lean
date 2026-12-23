import Proofs.Driver.Equality

/-! Recover the structural comparison from the source-order sequence. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {a : Point}

variable {ps qs : List Pat} {x : Pat}

variable {s : Source} {ns ms : List Word} {left right : List Shape}

theorem smallerChildren (x : Pat) : sizeOf (members x) ≤ sizeOf x := by
  cases x <;> simp [members] <;> omega

/-- Child counts tell us exactly where to return to the parent in
the flat spelling. The decoder only assumes equality of the observations. -/
theorem similarFlat {ps qs : List Pat} {left right : List Shape} (same : (flattened ps).map (shape s ns) ++ left =
      (flattened qs).map (shape s ms) ++ right)
    (end' : ps.length = qs.length ∨ left = [] ∧ right = []) :
    Similar s ns ms ps qs ∧ left = right := by
  cases hp : ps with
  | nil =>
    rw [hp] at same end'
    cases qs with
    | nil => exact ⟨.nil,by simpa [flattened] using same⟩
    | cons b ys => simp [flattened] at end' same;grind
  | cons a xs =>
    rw [hp] at same end'
    cases qs with
    | nil => simp [flattened] at end' same;grind
    | cons b ys =>
      simp only [flattened,List.map_cons,List.map_append,List.cons_append,List.append_assoc,
        List.cons.injEq,nestedMembers] at same
      obtain ⟨head,tail⟩ := same
      obtain ⟨inner,rest⟩ := similarFlat tail (.inl (childrenCount head))
      obtain ⟨others,eq⟩ := similarFlat rest (by simpa using end')
      rw [asShape,asShape b] at head
      exact ⟨.cons (remark head _).1 inner others,eq⟩
termination_by sizeOf ps
decreasing_by
  all_goals have := smallerChildren a
  all_goals simp [hp]
  omega

theorem sameFlattened :
    (flattened ps).map (shape s ns) = (flattened qs).map (shape s ms) ↔ Similar s ns ms ps qs := by
  refine ⟨fun h => ?_,Similar.flat⟩
  exact (similarFlat (ps := ps) (qs := qs) (s := s) (ns := ns) (ms := ms) (left := []) (right := []) (by simpa using h) (.inr ⟨rfl,rfl⟩)).1

end

/-! Row membership and recursion on child lists suffice to recover structural comparison. -/

section

variable {ps qs : List Pat} {x : Pat}

variable {s : Source} {ns ms : List Word} {y : Pat} {left right : List (List Pat)}
  {a1 a2 b1 b2 : Nat}

theorem emptyMembers (x : Pat) (leaf : structural x = false) : members x = [] := by
  cases x <;> first | rfl | contradiction

theorem readLevels {ps qs : List Pat} {left right : List (List Pat)} {a1 a2 b1 b2 : Nat} (row : rowShape s ns a1 ps = rowShape s ms a2 qs)
    (tail : tableShape s ns b1 (restLevels ps ++ left) =
      tableShape s ms b2 (restLevels qs ++ right)) :
    Similar s ns ms ps qs ∧ tableShape s ns (b1+(restLevels ps).length) left =
      tableShape s ms (b2+(restLevels qs).length) right := by
  cases hp : ps with
  | nil =>
    rw [hp] at row tail
    cases qs with
    | nil => exact ⟨.nil,by simpa [restLevels] using tail⟩
    | cons => simp [rowShape] at row
  | cons x xs =>
    rw [hp] at row tail
    cases qs with
    | nil => simp [rowShape] at row
    | cons y ys =>
      rw [rowShape,rowShape,List.cons.injEq] at row
      obtain ⟨same,kind⟩ := remark row.1 0
      rw [restLevels,restLevels,List.append_assoc,List.append_assoc,memberLevels,
        memberLevels,kind] at tail
      rw [restLevels,restLevels,List.length_append,List.length_append,memberLevels,
        memberLevels,kind]
      by_cases children : structural y = true
      · simp only [children,ite_true,List.cons_append,tableShape,List.cons.injEq] at tail
        obtain ⟨inner,other⟩ := readLevels tail.1 tail.2
        obtain ⟨rest,eq⟩ := readLevels row.2 other
        refine ⟨.cons same inner rest,?_⟩
        simp only [children,ite_true,List.length_cons]
        rw [show b1+((restLevels (members x)).length+1+(restLevels xs).length) =
              b1+1+(restLevels (members x)).length+(restLevels xs).length by omega,
            show b2+((restLevels (members y)).length+1+(restLevels ys).length) =
              b2+1+(restLevels (members y)).length+(restLevels ys).length by omega]
        exact eq
      have leaf := Bool.eq_false_iff.mpr children
      simp only [leaf,Bool.false_eq_true,ite_false,List.nil_append] at tail
      obtain ⟨rest,eq⟩ := readLevels row.2 tail
      have inner : Similar s ns ms (members x) (members y) := by
        rw [emptyMembers x (kind.trans leaf),emptyMembers y leaf];exact .nil
      refine ⟨.cons same inner rest,?_⟩
      simp only [leaf,Bool.false_eq_true,ite_false,List.length_nil,Nat.zero_add]
      exact eq
termination_by sizeOf ps
decreasing_by
  all_goals have := smallerChildren x
  all_goals simp [hp]
  omega

theorem sameTable :
    tableShape s ns 0 (ps::restLevels ps) = tableShape s ms 0 (qs::restLevels qs) ↔
      Similar s ns ms ps qs := by
  refine ⟨fun h => ?_,Similar.table⟩
  rw [tableShape,tableShape,List.cons.injEq] at h
  exact (readLevels (left := []) (right := []) (b1 := 1) (b2 := 1)
    h.1 (by simpa using h.2)).1

end

/-! Source-order first positions and level-order name classes induce the same comparisons. -/

section

variable {a : Point} {z : Reader}

variable {ps qs : List Pat} {x : Pat} {i : Nat}

variable {s : Source} {ns ms us vs : List Word}

def reindex (colors : List Nat) : Shape → Shape
  | .binder i collect => .binder (colors.idxOf i) collect
  | other => other

theorem reindexed (s : Source) (ps : List Pat) (allIn : immediateNames s ps ⊆ ns)
    (allowed : us ⊆ ns) :
    ps.map (shape s us) =
      (ps.map (shape s ns)).map (reindex (us.map ns.idxOf)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x mem
  cases x with
  | bind loc k =>
    have present : s.spelling loc ∈ ns := allIn (earlierWord mem (by rfl))
    simp [reindex,shape,indexChange allowed present]
  | _ => rfl

theorem Similar.rename (h : Similar s ns ms ps qs)
    (left : Grammar.allNames s ps ⊆ ns) (right : Grammar.allNames s qs ⊆ ms)
    (a : us ⊆ ns) (b : vs ⊆ ms) (common : us.map ns.idxOf = vs.map ms.idxOf) :
    Similar s us vs ps qs := by
  apply sameFlattened.mp
  rw [reindexed s _ left a,reindexed s _ right b,common,h.flat]

def controls (s : Source) (ps : List Pat) :=
  immediateNames s (ps :: restLevels ps).flatten

theorem namesPerm (s : Source) (ps : List Pat) :
    (controls s ps).Perm (Grammar.allNames s ps) := by
  unfold controls Grammar.allNames
  rw [wordsOf,wordsOf]
  exact (orderVisit ps).filterMap _

def classes (s : Source) (ps : List Pat) := classOf s (ps :: restLevels ps).flatten

theorem membership (s : Source) (ps : List Pat) (word : Word) :
    word ∈ classes s ps ↔ word ∈ Grammar.allNames s ps :=
  (inAlphabet _ _).trans (namesPerm s ps).mem_iff

theorem renumber :
    Similar s (classes s ps) (classes s qs) ps qs ↔ Similar s (Grammar.allNames s ps) (Grammar.allNames s qs) ps qs := by
  have a : Grammar.allNames s ps ⊆ classes s ps := fun _ h => (membership _ _ _).mpr h
  have b : Grammar.allNames s qs ⊆ classes s qs := fun _ h => (membership _ _ _).mpr h
  have c : classes s ps ⊆ Grammar.allNames s ps := fun _ h => (membership _ _ _).mp h
  have d : classes s qs ⊆ Grammar.allNames s qs := fun _ h => (membership _ _ _).mp h
  constructor
  · intro h
    exact h.rename a b a b (sameColors h.flat)
  intro h
  apply h.rename (fun _ z => z) (fun _ z => z) c d
  have ca : controls s ps ⊆ Grammar.allNames s ps := fun _ hx => (namesPerm _ _).mem_iff.mp hx
  have cb : controls s qs ⊆ Grammar.allNames s qs := fun _ hx => (namesPerm _ _).mem_iff.mp hx
  have same : (controls s ps).map (Grammar.allNames s ps).idxOf = (controls s qs).map (Grammar.allNames s qs).idxOf :=
    sameColors h.levels
  exact (classColor ca).trans (by rw [same,←classColor cb];rfl)

end

end RustM3.Driver

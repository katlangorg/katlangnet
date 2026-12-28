import Proofs.M4.BodySize

namespace RustM4.Structural

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {id : graph.Instance} {a : graph.Algorithm}
variable {ms : List Arc}

theorem append_parent (xs : List Arc) (i : Usize) (p : graph.Parent) :
    (if i.val = xs.length then preflight.edges.one (.Level p) else .ok (xs[i.val]?)) =
      .ok ((xs ++ [bare (.Level p)])[i.val]?) := by
  by_cases lt : i.val < xs.length
  · simp [Nat.ne_of_lt lt,List.getElem?_append_left lt]
  rw [List.getElem?_append_right (by omega)]
  by_cases eq : i.val = xs.length
  · simp [eq,preflight.edges.one,bare]
  rw [ite_eq_right eq,List.getElem?_eq_none (by omega : xs.length ≤ i.val),
    List.getElem?_eq_none (by simp;omega)]

theorem body_edges (get : g.bodies.val[id.val]? = some a)
    (look : List.Forall₂ (memberEdge g) a.properties.val ms)
    (room : (contents a ms).length ≤ Usize.max) (i : Usize) (last : Bool) :
    preflight.edges.body g id i last = .ok ((bodyEdges a ms last)[i.val]?) := by
  have inside := member_edges get look
  rw [preflight.edges.body,(Admit.body_iff _ _ _).mpr get,bind_ok]
  cases wire : a.parent with
  | none => cases last <;> simp [inside,bodyEdges,parents,wire]
  | some p =>
    cases last
    · by_cases zero : i = 0#usize
      · simp [bodyEdges,parents,wire,zero,preflight.edges.one,bare]
      have pos := Ownership.step_one zero
      simp only [Bool.false_eq_true,ite_false,ite_eq_right zero,lift,bind_ok,inside]
      rw [bodyEdges,parents,wire]
      simp only [Bool.false_eq_true,ite_false,Option.toList_some,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append]
      conv_rhs => rw [pos,List.getElem?_cons_succ]
    have result := append_parent (contents a ms) i p
    have member := inside i
    cases kind : a.kind
    case Family =>
      have enough : a.arms.val.length * 2 ≤ Usize.max := by
        simp [contents,payload,kind,arm_length] at room
        omega
      obtain ⟨c,mul,eq⟩ := doubled (alloc.vec.Vec.len a.arms) (by simpa using enough)
      have endAt := last_number (c := c) look.length_eq room (by simpa [payload,kind,arm_length] using eq)
      simpa [bodyEdges,parents,wire,mul,lift,member,eqval,endAt] using result
    case Alias =>
      have endAt := last_number (c := 1#usize) look.length_eq room (by simp [payload,kind])
      simpa [bodyEdges,parents,wire,lift,member,eqval,endAt] using result
    all_goals
      have endAt := last_number (c := 2#usize) look.length_eq room (by simp [payload,kind])
      simpa [bodyEdges,parents,wire,lift,member,eqval,endAt] using result

theorem level_members (get : g.bodies.val[id.val]? = some a)
    (look : List.Forall₂ (memberEdge g) a.properties.val ms) (i : Usize) :
    (if i ≤ alloc.vec.Vec.len a.properties then preflight.edges.members g id i else .ok none) =
      .ok ((levelContents a ms)[i.val]?) := by
  have size : (levelContents a ms).length = a.properties.val.length + 1 := by
    simp [levelContents,look.length_eq]
  rw [member_edges get look]
  split
  next le =>
    have early : i.val < (levelContents a ms).length := by
      rw [size]
      simp [UScalar.le_equiv] at le
      omega
    rw [show contents a ms = levelContents a ms ++ payload a from rfl,
      List.getElem?_append_left early]
  next gt =>
    simp [UScalar.le_equiv] at gt
    rw [List.getElem?_eq_none (by rw [size];omega)]

theorem level_edges (get : g.bodies.val[id.val]? = some a)
    (look : List.Forall₂ (memberEdge g) a.properties.val ms)
    (room : (levelContents a ms).length ≤ Usize.max) (i : Usize) (last : Bool) :
    preflight.edges.level g id i last = .ok ((levelEdges a ms last)[i.val]?) := by
  have endAt : (core.num.Usize.saturating_add (alloc.vec.Vec.len a.properties) 1#usize).val =
      (levelContents a ms).length := by
    simp only [levelContents,List.length_cons] at room ⊢
    rw [RustM3.add_val _ _ (by simp [look.length_eq,room])]
    simp [look.length_eq]
  rw [preflight.edges.level,(Admit.body_iff _ _ _).mpr get,bind_ok]
  cases wire : a.parent with
  | none => cases last <;> simpa [levelEdges,parents,wire] using level_members get look i
  | some p =>
    cases last
    · by_cases zero : i = 0#usize
      · simp [levelEdges,parents,wire,zero,preflight.edges.one,bare]
      have pos := Ownership.step_one zero
      simp only [Bool.false_eq_true,ite_false,ite_eq_right zero,lift,bind_ok]
      rw [levelEdges,parents,wire]
      simp only [Bool.false_eq_true,ite_false,Option.toList_some,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append]
      conv_rhs => rw [pos,List.getElem?_cons_succ]
      exact level_members get look _
    have result := append_parent (levelContents a ms) i p
    have read := level_members get look i
    simp only [ite_true,lift,bind_ok,read]
    simpa [levelEdges,parents,wire,eqval,endAt] using result

end RustM4.Structural

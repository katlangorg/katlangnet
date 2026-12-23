import Proofs.Driver.RepeatedBindings

/-! A common structural relation between the two traversals of a written pattern tree. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {ps qs : List Pat} {x : Pat} {i j : Nat}

variable {s : Source} {ns ms : List Word} {y : Pat}

def members : Pat → List Pat
  | .seq ps _ | .list ps _ => ps
  | _ => []

/-- A structural comparison. Siblings remain siblings and list and
sequence markers are distinguished. Source spans are not compared. -/
inductive Similar (s : Source) (ns ms : List Word) : List Pat → List Pat → Prop where
  | nil : Similar s ns ms [] []
  | cons {x y xs ys} : marker s ns 0 x = marker s ms 0 y →
    Similar s ns ms (members x) (members y) → Similar s ns ms xs ys →
    Similar s ns ms (x::xs) (y::ys)

theorem Similar.length (h : Similar s ns ms ps qs) : ps.length = qs.length := by
  induction h <;> simp [*]

theorem nestedMembers (x : Pat) : descendants x = flattened (members x) := by
  cases x <;> rfl

theorem memberLevels (x : Pat) :
    sublevels x = if structural x then members x :: restLevels (members x) else [] := by
  cases x <;> rfl

theorem asShape (x : Pat) (s : Source) (ns : List Word) :
    shape s ns x = marker s ns (members x).length x := by cases x <;> rfl

theorem remark (h : marker s ns i x = marker s ms j y) (n : Nat) :
    marker s ns n x = marker s ms n y ∧ structural x = structural y := by
  cases x <;> cases y <;> simp [marker,shape] at h <;> simp [marker,shape,structural,h]

theorem childrenCount (h : shape s ns x = shape s ms y) :
    (members x).length = (members y).length := by
  cases x <;> cases y <;> simp [shape] at h <;> simp [members, h]

theorem Similar.flat (h : Similar s ns ms ps qs) :
    (flattened ps).map (shape s ns) = (flattened qs).map (shape s ms) := by
  induction h with
  | nil => rfl
  | @cons x y xs ys same inner _ ih rest =>
    simp only [flattened, nestedMembers,List.map_cons,List.map_append,ih,rest]
    rw [asShape,asShape y,inner.length,(remark same _).1]

end

/-! Similar patterns have identical child positions throughout the table. -/

section

variable {ps qs : List Pat} {x : Pat} {i : Nat}

variable {s : Source} {ns ms : List Word} {y : Pat} {left right : List (List Pat)}

theorem Similar.levelSizes (h : Similar s ns ms ps qs) :
    (restLevels ps).length = (restLevels qs).length := by
  induction h with
  | nil => rfl
  | @cons x y xs ys same inner _ ih rest =>
    rw [restLevels,restLevels,List.length_append,List.length_append,memberLevels,
      memberLevels,(remark same 0).2,rest]
    split <;> simp [ih]

theorem Similar.row (h : Similar s ns ms ps qs) (i : Nat) :
    rowShape s ns i ps = rowShape s ms i qs := by
  induction h generalizing i with
  | nil => rfl
  | @cons x y xs ys same inner _ ih rest =>
    have sizes : (sublevels x).length = (sublevels y).length := by
      rw [memberLevels,memberLevels,(remark same 0).2]
      split <;> simp [inner.levelSizes]
    rw [rowShape,rowShape,(remark same i).1,sizes,rest]

theorem tableAppend (s : Source) (ns : List Word) (i : Nat) (left right : List (List Pat)) :
    tableShape s ns i (left++right) =
      tableShape s ns i left ++ tableShape s ns (i+left.length) right := by
  induction left generalizing i with
  | nil => simp [tableShape]
  | cons x xs ih =>
    rw [List.cons_append,tableShape,tableShape,ih,List.cons_append,List.length_cons]
    rw [show i+1+xs.length = i+(xs.length+1) by omega]

theorem Similar.childTable (h : Similar s ns ms ps qs) (i : Nat) :
    tableShape s ns i (restLevels ps) = tableShape s ms i (restLevels qs) := by
  induction h generalizing i with
  | nil => rfl
  | @cons x y xs ys same inner _ ih rest =>
    rw [restLevels,restLevels,tableAppend,tableAppend,memberLevels,memberLevels,(remark same 0).2]
    split
    · simp only [tableShape,inner.row,ih,List.length_cons,inner.levelSizes,rest]
    simp only [tableShape,List.length_nil,rest]

theorem Similar.table (h : Similar s ns ms ps qs) :
    tableShape s ns 0 (ps::restLevels ps) = tableShape s ms 0 (qs::restLevels qs) := by
  rw [tableShape,tableShape,h.row,h.childTable]

end

/-! Position equality on either traversal determines the ordered list of binder indices. -/

section

variable {ps qs : List Pat} {x : Pat} {i : Nat}

variable {s : Source} {ns ms : List Word} {y : Pat}

theorem Similar.level (h : Similar s ns ms ps qs) :
    ps.map (shape s ns) = qs.map (shape s ms) := by
  induction h with
  | nil => rfl
  | @cons x y xs ys same inner _ _ ih =>
    rw [List.map_cons,List.map_cons,asShape,asShape y,inner.length,(remark same _).1,ih]

theorem Similar.visit (h : Similar s ns ms ps qs) :
    (restLevels ps).flatten.map (shape s ns) = (restLevels qs).flatten.map (shape s ms) := by
  induction h with
  | nil => rfl
  | @cons x y xs ys same inner _ ih rest =>
    simp only [restLevels,memberLevels,(remark same 0).2,List.flatten_append,List.map_append,rest]
    split
    · simp only [List.flatten_cons,List.map_append,inner.level,ih]
    rfl

theorem Similar.levels (h : Similar s ns ms ps qs) :
    (ps::restLevels ps).flatten.map (shape s ns) = (qs::restLevels qs).flatten.map (shape s ms) := by
  rw [List.flatten_cons,List.flatten_cons,List.map_append,List.map_append,h.level,h.visit]

def color : Shape → Option Nat
  | .binder i _ => some i
  | _ => none

theorem colorList (s : Source) (names : List Word) (ps : List Pat) :
    (ps.map (shape s names)).filterMap color = (immediateNames s ps).map names.idxOf := by
  unfold immediateNames
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons,List.filterMap_cons,shape,color,patternName,ih]

theorem sameColors (h : ps.map (shape s ns) = qs.map (shape s ms)) :
    (immediateNames s ps).map ns.idxOf = (immediateNames s qs).map ms.idxOf := by
  rw [←colorList,←colorList,h]

end

/-! A change of the index of a spelling preserves exactly its equality class. -/

section

variable {a : Point} {z : Reader}

variable {x : Pat} {i : Nat}

variable {ns ms : List Word} {word z : Word}

theorem distinctIndex (a : word ∈ ns) (b : z ∈ ns) (eq : ns.idxOf word = ns.idxOf z) :
    word = z := by
  have ha := List.idxOf_lt_length_of_mem a
  have hb := List.idxOf_lt_length_of_mem b
  have read : ns[ns.idxOf word]? = ns[ns.idxOf z]? := by rw [eq]
  rw [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,List.getElem_idxOf ha,List.getElem_idxOf hb] at read
  exact Option.some.inj read

theorem memberColor (allIn : ms ⊆ ns) (a : word ∈ ns) :
    ns.idxOf word ∈ ms.map ns.idxOf ↔ word ∈ ms := by
  refine ⟨?_,List.mem_map_of_mem⟩
  intro hit
  obtain ⟨z,mem,same⟩ := List.mem_map.mp hit
  rwa [distinctIndex (allIn mem) a same] at mem

theorem indexChange (allIn : ms ⊆ ns) (a : word ∈ ns) :
    (ms.map ns.idxOf).idxOf (ns.idxOf word) = ms.idxOf word := by
  induction ms with
  | nil => rfl
  | cons z zs ih =>
    by_cases same : z = word
    · subst z;simp
    have ne : ns.idxOf z ≠ ns.idxOf word :=
      fun h => same (distinctIndex (allIn (by simp)) a h)
    simp [same,ne,ih (fun _ m => allIn (List.mem_cons_of_mem _ m))]

def insertColor (colors : List Nat) (i : Nat) :=
  if i ∈ colors then colors else colors ++ [i]

theorem mapClass (allIn : ms ⊆ ns) (zs : List Word) (allowed : zs ⊆ ns) :
    (ms.foldl introduce zs).map ns.idxOf =
      (ms.map ns.idxOf).foldl insertColor (zs.map ns.idxOf) := by
  induction ms generalizing zs with
  | nil => rfl
  | cons x xs ih =>
    have head : x ∈ ns := allIn (by simp)
    have rest : xs ⊆ ns := fun _ h => allIn (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih rest]
    · simp only [insertColor,memberColor allowed head]
      by_cases mem : x ∈ zs <;> simp [introduce,mem]
    intro a seen
    simp [introduce] at seen
    split at seen <;> grind

theorem classColor (allIn : ms ⊆ ns) :
    (alphabet ms).map ns.idxOf = (ms.map ns.idxOf).foldl insertColor [] :=
  mapClass allIn [] (by simp)

end

end RustM3.Driver

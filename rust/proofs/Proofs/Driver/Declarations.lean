import Proofs.Driver.Symbols

/-! The scope table includes each property introduced by a written assignment. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {a : Point}

variable {ps : List Pat}

variable {s : Source} {more : List Group} {ds : List Syntax.Declaration}

def published (s : Source) : Syntax.Declaration → List Word
  | .single other .. => [s.spelling other]
  | .assignment _ _ ps _ => immediateNames s ps
  | .clauses _ a _ => [s.spelling (Grammar.armHead a).nameSpan]

def properties (s : Source) (ds : List Syntax.Declaration) := ds.flatMap (published s)

theorem declaresName (s : Source) (ds : List Syntax.Declaration) (id : source.Span) :
    declared s ds id = decide (s.spelling id ∈ properties s ds) := by
  apply Bool.eq_iff_iff.mpr
  rw [declared,List.any_eq_true,decide_eq_true_iff,properties,List.mem_flatMap]
  apply exists_congr
  intro d
  cases d <;> simp [published]

theorem moreProperties (s : Source) (ds : List Syntax.Declaration) (d : Syntax.Declaration) :
    properties s (ds++[d]) = properties s ds ++ published s d := by simp [properties]

theorem propertyLimit (s : Source) (ds : List Syntax.Declaration) :
    (properties s ds).length ≤ declaredUnits ds := by
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d more ih =>
    have small : (published s d).length ≤ declUnits d := by
      cases d with
      | clauses _ a rest =>
        simp only [declUnits,List.map_cons,List.sum_cons,armCost,published,List.length_singleton]
        omega
      | single => simp [published,declUnits];omega
      | assignment _ _ ps _ =>
        have := List.length_filterMap_le patternName ps
        simp only [published,immediateNames,List.length_map,declUnits];omega
    unfold properties declaredUnits at *
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add small ih

end

/-! A registered group is selected by precisely the same name as a grammar lookup. -/

section

variable {w : SourceFile} {a : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {gs : List Group} {ids : List raw.Group} {names : ByName}
  {b : Syntax.Arm}

def nameOf (s : Source) (g : Group) := s.spelling g.id

def namesOf (s : Source) (gs : List Group) := gs.map (nameOf s)

structure Lineup (s : Source) (ids : List raw.Group) (gs : List Group) (names : ByName) : Prop where
  indices : ids.Nodup
  words : (namesOf s gs).Nodup
  paired : List.Forall₂ (fun id g => names (nameOf s g) = some id) ids gs
  noExtra : ∀ w, names w ≠ none → w ∈ namesOf s gs

theorem noLineup (s : Source) : Lineup s [] [] (fun _ => none) :=
  ⟨.nil,.nil,.nil,by simp⟩

theorem pairedRight {α β} {rel : α → β → Prop} {xs ys} {b : β}
    (pairs : List.Forall₂ rel xs ys) (here : b ∈ ys) : ∃ a ∈ xs, rel a b := by
  induction pairs with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp here with rfl|mem
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨x,yes,val⟩ := ih mem
    exact ⟨x,List.mem_cons_of_mem _ yes,val⟩

theorem Lineup.located (h : Lineup s ids gs names) (g : Group) (mem : g ∈ gs) :
    ∃ i ∈ ids, names (nameOf s g) = some i :=
  pairedRight h.paired mem

theorem Lineup.present (h : Lineup s ids gs names) (id : source.Span) :
    (names (s.spelling id)).isSome = gs.any (sameGroup s id) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · intro yes
    obtain ⟨g,mem,eq⟩ := List.mem_map.mp (h.noExtra _ (Option.isSome_iff_ne_none.mp yes))
    exact ⟨g,mem,decide_eq_true eq.symm⟩
  rintro ⟨g,mem,test⟩
  obtain ⟨i,_,hit⟩ := h.located g mem
  have eq : s.spelling id = nameOf s g := of_decide_eq_true test
  rw [eq,hit];rfl

theorem Lineup.found (h : Lineup s ids gs names) {id : source.Span}
    (hit : gs.find? (sameGroup s id) = some g) :
    ∃ i ∈ ids, names (s.spelling id) = some i := by
  have test := List.find?_some hit
  have eq : s.spelling id = nameOf s g := of_decide_eq_true test
  rw [eq];exact h.located g (List.mem_of_find?_eq_some hit)

theorem Lineup.absent (h : Lineup s ids gs names) {id : source.Span}
    (miss : gs.find? (sameGroup s id) = none) :
    names (s.spelling id) = none := by
  by_contra present
  obtain ⟨g,mem,eq⟩ := List.mem_map.mp (h.noExtra _ present)
  have no := List.find?_eq_none.mp miss g mem
  have yes : sameGroup s id g = true := decide_eq_true eq.symm
  simp [yes] at no

end

/-! Allocating a new group preserves all earlier positions. -/

section

variable {w : SourceFile} {r : Mask} {a : Point}

variable {x : Pat} {i j : Nat}

variable {s : Source} {g : Group} {gs : List Group} {idx : Usize} {ids : List raw.Group}
  {names : ByName} {y : Parser}

theorem transformPairs {α β} {rel next : α → β → Prop} {xs ys} (pairs : List.Forall₂ rel xs ys)
    (fn : ∀ x ∈ xs, ∀ y ∈ ys, rel x y → next x y) : List.Forall₂ next xs ys := by
  induction pairs with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (fn _ List.mem_cons_self _ List.mem_cons_self h)
      (ih fun _ l _ r => fn _ (List.mem_cons_of_mem _ l) _ (List.mem_cons_of_mem _ r))

theorem appendNew {α} {xs : List α} {x : α} (h : xs.Nodup) (fresh : x ∉ xs) :
    (xs++[x]).Nodup := by
  rw [List.nodup_append]
  exact ⟨h,by simp,by simp;intro a ha e;exact fresh (e ▸ ha)⟩

theorem Lineup.append (h : Lineup s ids gs names)
    (fresh : idx ∉ ids) (key : names (nameOf s g) = none) :
    Lineup s (ids++[idx]) (gs++[g]) (placed names (nameOf s g) idx) := by
  have separate : nameOf s g ∉ namesOf s gs := by
    intro mem
    obtain ⟨x,yes,val⟩ := List.mem_map.mp mem
    obtain ⟨j,_,get⟩ := h.located x yes
    rw [val,key] at get
    contradiction
  have merged : namesOf s (gs++[g]) = namesOf s gs ++ [nameOf s g] := by simp [namesOf]
  refine ⟨appendNew h.indices fresh,by rw [merged];exact appendNew h.words separate,?_,?_⟩
  · apply Depth.concatenate _ (.cons (by simp [placed]) .nil)
    apply transformPairs h.paired
    intro i _ x yes hit
    have ne : nameOf s x ≠ nameOf s g :=
      fun same => separate (List.mem_map.mpr ⟨x,yes,same⟩)
    simp [placed,ne,hit]
  intro w known
  rw [merged,List.mem_append,List.mem_singleton]
  by_cases same : w = nameOf s g
  · exact .inr same
  exact .inl (h.noExtra _ (by simpa [placed,same] using known))

end

/-! An existing family grows at its original place with precisely one new branch. -/

section

variable {s : Source} {g : Group} {gs : List Group} {ids : List raw.Group} {names : ByName}
  {b : Syntax.Arm}

def extendArm (s : Source) (b : Syntax.Arm) (g : Group) :=
  if sameGroup s (Grammar.armHead b).nameSpan g then {g with rest := g.rest ++ [b]} else g

theorem sameNameOf (s : Source) (b : Syntax.Arm) (g : Group) :
    nameOf s (extendArm s b g) = nameOf s g := by unfold extendArm;split <;> rfl

theorem Lineup.keep (h : Lineup s ids gs names) (b : Syntax.Arm) :
    Lineup s ids (gs.map (extendArm s b)) names := by
  have eq : namesOf s (gs.map (extendArm s b)) = namesOf s gs := by
    simp [namesOf,List.map_map,Function.comp_def,sameNameOf]
  refine ⟨h.indices,by rw [eq];exact h.words,?_,by rw [eq];exact h.noExtra⟩
  have aligned := h.paired
  clear h eq
  induction aligned with
  | nil => exact .nil
  | cons hit _ ih =>
    rw [List.map_cons]
    exact .cons (by rwa [sameNameOf]) ih

theorem familyCons (g : Group) (gs : List Group) :
    familyUnits (g::gs) = groupUnits g + familyUnits gs := by simp [familyUnits]

theorem constantElsewhere (s : Source) (b : Syntax.Arm)
    (miss : s.spelling (Grammar.armHead b).nameSpan ∉ namesOf s gs) :
    gs.map (extendArm s b) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [namesOf,List.map_cons,List.mem_cons,not_or] at miss
    rw [List.map_cons,ih miss.2,extendArm,ite_eq_right (by
      intro yes;exact miss.1 (of_decide_eq_true yes))]

theorem extendedUnits (s : Source) (b : Syntax.Arm)
    (once : (namesOf s gs).Nodup)
    (yes : s.spelling (Grammar.armHead b).nameSpan ∈ namesOf s gs) :
    familyUnits (gs.map (extendArm s b)) = familyUnits gs + armUnits b := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    simp only [namesOf,List.map_cons,List.nodup_cons,List.mem_cons] at once yes
    rw [List.map_cons,familyCons,familyCons,extendArm]
    split
    next found =>
      have key : s.spelling (Grammar.armHead b).nameSpan = nameOf s g := of_decide_eq_true found
      rw [groupLarger,constantElsewhere s b (by rw [key];exact once.1)]
      omega
    next miss =>
      have ne : s.spelling (Grammar.armHead b).nameSpan ≠ nameOf s g :=
        fun e => miss (decide_eq_true e)
      rw [ih once.2 (yes.resolve_left ne)];omega

end

end RustM3.Driver

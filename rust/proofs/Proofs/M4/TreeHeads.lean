import Relations.M4.HostTree
import Proofs.M4.HeadForest

/-! The rules of a stored parameter list are the rules of the canonical
pattern list that it stands for. The stored forest is read place by
place, so a shared group counts as often as it is written. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel HeadRules
open KatLang (ParameterPattern)

variable {g : graph.Graph} {word : graph.Name → String} {o : Bool}
  {ps : List graph.Pattern} {xs : List Item} {qs : List ParameterPattern}

/-- Two names are the same exactly if their texts are. -/
theorem word_eq (names : Words.Identifies g.names) {a b : graph.Name} (x : Worded g word a)
    (y : Worded g word b) : word a = word b ↔ a = b := by
  constructor
  · intro same
    exact (names a b _ _ x y).mpr (by rw [same])
  · rintro rfl
    rfl

theorem some_any {α β : Type} (f : α → Option β) (l : List α) :
    (l.findSome? f).isSome = l.any fun a => (f a).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h,ih]

theorem find_any {α : Type} (f : α → Bool) (l : List α) : (l.find? f).isSome = l.any f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h,ih]

theorem open_plain {p : graph.Pattern} (alone : Patterns.child p = none)
    (u : Unfold g o (p::ps) xs) : ∃ rest, xs = ⟨o,p,[]⟩::rest ∧ Unfold g o ps rest := by
  cases u with
  | cons here below rest =>
    rw [alone] at here
    cases here
    cases below
    exact ⟨_,rfl,rest⟩

theorem open_group {p : graph.Pattern} {j : graph.Patterns} {v : alloc.vec.Vec graph.Pattern}
    (child : Patterns.child p = some j) (get : g.patterns.val[j.val]? = some v)
    (u : Unfold g o (p::ps) xs) : ∃ below rest, xs = ⟨o,p,v.val⟩::(below ++ rest) ∧
      Unfold g false v.val below ∧ Unfold g o ps rest := by
  cases u with
  | cons here below rest =>
    rw [child] at here
    obtain ⟨v',get',rfl⟩ := here
    rw [get] at get'
    cases get'
    exact ⟨_,_,rfl,below,rest⟩

/-- A capture refers to a call. -/
def points (x : Item) : Bool := (capture x.pattern).any fun b => refers b.mode

theorem outer_false (u : Unfold g false ps xs) : ∀ x ∈ xs, x.outer = false := by
  generalize eq : false = o at u
  induction u with
  | nil => simp
  | cons _ _ _ inner rest =>
    subst eq
    intro x mem
    simp only [List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|mem|mem
    · rfl
    · exact inner rfl x mem
    · exact rest rfl x mem

theorem outer_own (u : Unfold g true ps xs) : ∀ x ∈ xs, x.outer = true → x.pattern ∈ ps := by
  generalize eq : true = o at u
  induction u with
  | nil => simp
  | cons _ below _ _ rest =>
    subst eq
    intro x mem on
    simp only [List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|mem|mem
    · exact List.mem_cons_self
    · rw [outer_false below x mem] at on
      cases on
    · exact List.mem_cons_of_mem _ (rest rfl x mem on)

theorem own_item (u : Unfold g o ps xs) : ∀ p ∈ ps, ∃ x ∈ xs, x.pattern = p := by
  induction u with
  | nil => simp
  | cons _ _ _ _ rest =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨x,there,eq⟩ := rest p mem
      exact ⟨x,by simp [there],eq⟩

/-- The captures of the forest, read as the canonical model reads them. -/
structure Reading (g : graph.Graph) (word : graph.Name → String) (xs : List Item)
    (qs : List ParameterPattern) : Prop where
  literal : xs.any (fun x => literal x.pattern) = false
  lone : xs.any lone = ParameterPattern.anyHasSingletonSequenceGroup qs
  levels : ((xs.map (·.level)).findSome? pair).isSome =
    ParameterPattern.anyHasMultipleCollectingLevel qs
  collecting : ParameterPattern.anyCollectingNames qs =
    ((captures xs).filter fun b => collects b.mode).map fun b => word b.name
  count : ∀ s, ParameterPattern.anyNameOccurrences s qs =
    ((captures xs).filter fun b => word b.name == s).length
  pointed : xs.any points = ParameterPattern.anyHasMetaCapture qs
  worded : ∀ b ∈ captures xs, Worded g word b.name

theorem pair_some (ps : List graph.Pattern) : (pair ps).isSome =
    decide (1 < ((ps.filterMap capture).filter fun b => collects b.mode).length) := by
  unfold pair
  split
  · next eq => simp [eq]
  · next no =>
    generalize (ps.filterMap capture).filter (fun b => collects b.mode) = bs at no
    match bs, no with
    | [], _ => rfl
    | [_], _ => rfl
    | a::b::rest, no => exact (no a b rest rfl).elim

theorem level_count (h : Parameters g word ps qs) :
    ParameterPattern.collectingCaptureCountAtCurrentLevel qs =
      ((ps.filterMap capture).filter fun b => collects b.mode).length := by
  induction h with
  | nil => rfl
  | @capture p b _ _ kind _ _ _ ih =>
    have here : capture p = some b := by simp [capture,kind]
    rw [ParameterPattern.collectingCaptureCountAtCurrentLevel,ih,List.filterMap_cons,here]
    cases how : b.mode <;> simp [mode,collects,how,Nat.add_comm]
  | @sequence p _ _ _ _ _ kind _ _ _ _ ih | @list p _ _ _ _ _ kind _ _ _ _ ih
  | @unpacking p _ _ _ _ _ kind _ _ _ _ ih =>
    have here : capture p = none := by simp [capture,kind]
    rw [ParameterPattern.collectingCaptureCountAtCurrentLevel,ih,List.filterMap_cons,here]

theorem single_eq (h : Parameters g word ps qs) :
    single ps = ParameterPattern.isSingletonSequenceItems qs := by
  cases h with
  | nil => rfl
  | @capture p b _ _ kind _ _ rest =>
    have here : capture p = some b := by simp [capture,kind]
    cases rest with
    | nil =>
      cases how : b.mode <;>
        simp [single,gathers,here,collects,how,mode,ParameterPattern.isSingletonSequenceItems]
    | _ => simp [single,ParameterPattern.isSingletonSequenceItems]
  | @sequence p _ _ _ _ _ kind _ _ rest | @list p _ _ _ _ _ kind _ _ rest
  | @unpacking p _ _ _ _ _ kind _ _ rest =>
    have here : capture p = none := by simp [capture,kind]
    cases rest with
    | nil => simp [single,gathers,here,ParameterPattern.isSingletonSequenceItems]
    | _ => simp [single,ParameterPattern.isSingletonSequenceItems]

theorem captures_cons (x : Item) (xs : List Item) :
    captures (x::xs) = (capture x.pattern).toList ++ captures xs := by
  cases h : capture x.pattern <;> simp [captures,h]

theorem reading (h : Parameters g word ps qs) : ∀ {o xs}, Unfold g o ps xs → Reading g word xs qs := by
  induction h with
  | nil =>
    intro o xs u
    cases u
    exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl,rfl,by simp [captures]⟩
  | @capture p b _ ys kind hole named _ ih =>
    intro o xs u
    obtain ⟨rest,rfl,more⟩ := open_plain (by simp [Patterns.child,kind]) u
    have r := ih more
    have here : capture p = some b := by simp [capture,kind]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [List.any_cons,r.literal]
      simp [literal,kind]
    · rw [List.any_cons,r.lone]
      simp [lone,HeadRules.sequence,kind,ParameterPattern.anyHasSingletonSequenceGroup,
        ParameterPattern.hasSingletonSequenceGroup]
    · have empty : pair [] = none := rfl
      simp [empty,r.levels,ParameterPattern.anyHasMultipleCollectingLevel,
        ParameterPattern.hasMultipleCollectingLevel]
    · rw [captures_cons,here,ParameterPattern.anyCollectingNames,r.collecting]
      cases how : b.mode <;> simp [ParameterPattern.collectingNames,mode,collects,how]
    · intro s
      rw [captures_cons,here,ParameterPattern.anyNameOccurrences,r.count]
      by_cases eq : word b.name = s <;> simp [ParameterPattern.nameOccurrences,eq,Nat.add_comm]
    · rw [List.any_cons,r.pointed,ParameterPattern.anyHasMetaCapture]
      cases how : b.mode <;> simp [points,here,refers,mode,how]
    · intro c mem
      rw [captures_cons,here] at mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact named
      · exact r.worded c mem
  | @sequence p j v bs _ ys kind get inner _ jh ih =>
    intro o xs u
    obtain ⟨below,rest,rfl,down,more⟩ := open_group (by simp [Patterns.child,kind]) get u
    have r := ih more
    have b := jh down
    have here : capture p = none := by simp [capture,kind]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [List.any_cons,List.any_append,r.literal,b.literal]
      simp [literal,kind]
    · rw [List.any_cons,List.any_append,r.lone,b.lone,
        ParameterPattern.anyHasSingletonSequenceGroup,ParameterPattern.hasSingletonSequenceGroup,
        ←single_eq inner]
      simp [lone,HeadRules.sequence,kind,Bool.or_assoc]
    · have one := pair_some v.val
      rw [←level_count inner] at one
      rw [ParameterPattern.anyHasMultipleCollectingLevel,ParameterPattern.hasMultipleCollectingLevel,
        ←r.levels,←b.levels,←one]
      simp only [some_any,List.map_cons,List.map_append,List.any_cons,List.any_append,Bool.or_assoc]
    · rw [captures_cons,here,captures_append,ParameterPattern.anyCollectingNames,
        ParameterPattern.collectingNames,r.collecting,b.collecting]
      simp
    · intro s
      rw [captures_cons,here,captures_append,ParameterPattern.anyNameOccurrences,
        ParameterPattern.nameOccurrences,r.count,b.count]
      simp
    · rw [List.any_cons,List.any_append,r.pointed,b.pointed,ParameterPattern.anyHasMetaCapture,
        ParameterPattern.hasNestedMeta]
      · simp [points,here]
      · intro q eq
        cases eq
    · intro c mem
      rw [captures_cons,here,captures_append] at mem
      rcases List.mem_append.mp mem with mem|mem
      · cases mem
      · rcases List.mem_append.mp mem with mem|mem
        · exact b.worded c mem
        · exact r.worded c mem
  | @list p j v bs _ ys kind get inner _ jh ih =>
    intro o xs u
    obtain ⟨below,rest,rfl,down,more⟩ := open_group (by simp [Patterns.child,kind]) get u
    have r := ih more
    have b := jh down
    have here : capture p = none := by simp [capture,kind]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [List.any_cons,List.any_append,r.literal,b.literal]
      simp [literal,kind]
    · rw [List.any_cons,List.any_append,r.lone,b.lone,
        ParameterPattern.anyHasSingletonSequenceGroup,ParameterPattern.hasSingletonSequenceGroup]
      simp [lone,HeadRules.sequence,kind]
    · have one := pair_some v.val
      rw [←level_count inner] at one
      rw [ParameterPattern.anyHasMultipleCollectingLevel,ParameterPattern.hasMultipleCollectingLevel,
        ←r.levels,←b.levels,←one]
      simp only [some_any,List.map_cons,List.map_append,List.any_cons,List.any_append,Bool.or_assoc]
    · rw [captures_cons,here,captures_append,ParameterPattern.anyCollectingNames,
        ParameterPattern.collectingNames,r.collecting,b.collecting]
      simp
    · intro s
      rw [captures_cons,here,captures_append,ParameterPattern.anyNameOccurrences,
        ParameterPattern.nameOccurrences,r.count,b.count]
      simp
    · rw [List.any_cons,List.any_append,r.pointed,b.pointed,ParameterPattern.anyHasMetaCapture,
        ParameterPattern.hasNestedMeta]
      · simp [points,here]
      · intro q eq
        cases eq
    · intro c mem
      rw [captures_cons,here,captures_append] at mem
      rcases List.mem_append.mp mem with mem|mem
      · cases mem
      · rcases List.mem_append.mp mem with mem|mem
        · exact b.worded c mem
        · exact r.worded c mem
  | @unpacking p j v bs _ ys kind get inner _ jh ih =>
    intro o xs u
    obtain ⟨below,rest,rfl,down,more⟩ := open_group (by simp [Patterns.child,kind]) get u
    have r := ih more
    have b := jh down
    have here : capture p = none := by simp [capture,kind]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [List.any_cons,List.any_append,r.literal,b.literal]
      simp [literal,kind]
    · rw [List.any_cons,List.any_append,r.lone,b.lone,
        ParameterPattern.anyHasSingletonSequenceGroup,ParameterPattern.hasSingletonSequenceGroup]
      simp [lone,HeadRules.sequence,kind]
    · have one := pair_some v.val
      rw [←level_count inner] at one
      rw [ParameterPattern.anyHasMultipleCollectingLevel,ParameterPattern.hasMultipleCollectingLevel,
        ←r.levels,←b.levels,←one]
      simp only [some_any,List.map_cons,List.map_append,List.any_cons,List.any_append,Bool.or_assoc]
    · rw [captures_cons,here,captures_append,ParameterPattern.anyCollectingNames,
        ParameterPattern.collectingNames,r.collecting,b.collecting]
      simp
    · intro s
      rw [captures_cons,here,captures_append,ParameterPattern.anyNameOccurrences,
        ParameterPattern.nameOccurrences,r.count,b.count]
      simp
    · rw [List.any_cons,List.any_append,r.pointed,b.pointed,ParameterPattern.anyHasMetaCapture,
        ParameterPattern.hasNestedMeta]
      · simp [points,here]
      · intro q eq
        cases eq
    · intro c mem
      rw [captures_cons,here,captures_append] at mem
      rcases List.mem_append.mp mem with mem|mem
      · cases mem
      · rcases List.mem_append.mp mem with mem|mem
        · exact b.worded c mem
        · exact r.worded c mem

theorem crowded_eq (h : Parameters g word ps qs) (r : Reading g word xs qs) :
    (crowded ps xs).isSome = ParameterPattern.hasMultipleCollectingCapturesAtAnyLevel qs := by
  have one := pair_some ps
  rw [←level_count h] at one
  rw [crowded,Option.isSome_map,ParameterPattern.hasMultipleCollectingCapturesAtAnyLevel,←r.levels,
    ←one]
  simp only [some_any,List.any_cons]

/-- How often a name is written. -/
theorem Reading.times (r : Reading g word xs qs) (names : Words.Identifies g.names)
    {n : graph.Name} (named : Worded g word n) :
    ParameterPattern.anyNameOccurrences (word n) qs =
      ((captures xs).filter fun b => decide (b.name = n)).length := by
  rw [r.count]
  congr 1
  apply List.filter_congr
  intro b mem
  rw [beq_eq_decide]
  exact decide_eq_decide.mpr (word_eq names (r.worded b mem) named)

theorem clash_eq (r : Reading g word xs qs) (names : Words.Identifies g.names) :
    (clash collects [] (captures xs)).isSome =
      ParameterPattern.hasRepeatedCaptureNameIncludingCollecting qs := by
  rw [Bool.eq_iff_iff,HeadRules.repeats,ParameterPattern.hasRepeatedCaptureNameIncludingCollecting,
    List.any_eq_true]
  constructor
  · rintro ⟨n,many,b,mem,rfl,on⟩
    have named := r.worded b mem
    refine ⟨word b.name,?_,?_⟩
    · rw [r.collecting]
      exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨mem,on⟩,rfl⟩
    · rw [r.times names named]
      exact decide_eq_true many
  · rintro ⟨s,mem,many⟩
    rw [r.collecting] at mem
    obtain ⟨b,there,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inside,on⟩ := List.mem_filter.mp there
    have many := of_decide_eq_true many
    rw [r.times names (r.worded b inside)] at many
    exact ⟨b.name,many,b,inside,rfl,on⟩

theorem nested_eq (h : Parameters g word ps qs) : ∀ {xs}, Unfold g true ps xs →
    (xs.any fun x => !x.outer && points x) = qs.any ParameterPattern.hasNestedMeta := by
  have below {ps : List graph.Pattern} {xs : List Item} (u : Unfold g false ps xs) :
      (xs.any fun x => !x.outer && points x) = xs.any points := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨x,mem,on⟩
      exact ⟨x,mem,by simp only [Bool.and_eq_true] at on; exact on.2⟩
    · rintro ⟨x,mem,on⟩
      exact ⟨x,mem,by simp [outer_false u x mem,on]⟩
  induction h with
  | nil =>
    intro xs u
    cases u
    rfl
  | @capture p b _ _ kind _ _ _ ih =>
    intro xs u
    obtain ⟨rest,rfl,more⟩ := open_plain (by simp [Patterns.child,kind]) u
    rw [List.any_cons,ih more]
    simp [ParameterPattern.hasNestedMeta]
  | @sequence p j v bs _ ys kind get inner _ jh ih | @list p j v bs _ ys kind get inner _ jh ih
  | @unpacking p j v bs _ ys kind get inner _ jh ih =>
    intro xs u
    obtain ⟨low,rest,rfl,down,more⟩ := open_group (by simp [Patterns.child,kind]) get u
    rw [List.any_cons,List.any_append,ih more,below down,(reading inner down).pointed]
    simp [ParameterPattern.hasNestedMeta]

theorem top_eq (h : Parameters g word ps qs) : ParameterPattern.topLevelMetaNames qs =
    ((ps.filterMap capture).filter fun b => refers b.mode).map fun b => word b.name := by
  unfold ParameterPattern.topLevelMetaNames
  induction h with
  | nil => rfl
  | @capture p b _ _ kind _ _ _ ih =>
    have here : capture p = some b := by simp [capture,kind]
    rw [List.filterMap_cons,ih,List.filterMap_cons,here]
    cases how : b.mode <;> simp [mode,refers,how]
  | @sequence p _ _ _ _ _ kind _ _ _ _ ih | @list p _ _ _ _ _ kind _ _ _ _ ih
  | @unpacking p _ _ _ _ _ kind _ _ _ _ ih =>
    have here : capture p = none := by simp [capture,kind]
    rw [List.filterMap_cons,ih,List.filterMap_cons,here]

theorem violation_any (qs : List ParameterPattern) : (ParameterPattern.metaViolation? qs).isSome =
    (qs.any ParameterPattern.hasNestedMeta || (ParameterPattern.topLevelMetaNames qs).any fun s =>
      decide (2 ≤ ParameterPattern.anyNameOccurrences s qs)) := by
  rw [←find_any,←find_any,ParameterPattern.metaViolation?]
  cases qs.find? ParameterPattern.hasNestedMeta <;> simp

/-- The placement rule for `meta`. -/
theorem misplaced_eq (h : Parameters g word ps qs) (u : Unfold g true ps xs)
    (names : Words.Identifies g.names) :
    misplaced xs = (ParameterPattern.metaViolation? qs).isSome := by
  have r := reading h u
  have own : misplaced xs = ((xs.any fun x => !x.outer && points x) ||
    (clash refers [] (captures xs)).isSome) := rfl
  rw [own,violation_any,nested_eq h u]
  cases deep : qs.any ParameterPattern.hasNestedMeta with
  | true => simp
  | false =>
    rw [←nested_eq h u,List.any_eq_false] at deep
    rw [Bool.false_or,Bool.false_or,Bool.eq_iff_iff,HeadRules.repeats,List.any_eq_true,top_eq h]
    constructor
    · rintro ⟨n,many,b,mem,rfl,on⟩
      obtain ⟨x,there,eq⟩ := List.mem_filterMap.mp mem
      have «at» : x.outer = true := by
        have := deep x there
        simpa [points,eq,on] using this
      refine ⟨word b.name,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨?_,on⟩,rfl⟩,?_⟩
      · exact List.mem_filterMap.mpr ⟨_,outer_own u x there «at»,eq⟩
      · rw [r.times names (r.worded b mem)]
        exact decide_eq_true many
    · rintro ⟨s,mem,many⟩
      obtain ⟨b,there,rfl⟩ := List.mem_map.mp mem
      obtain ⟨inside,on⟩ := List.mem_filter.mp there
      obtain ⟨p,known,eq⟩ := List.mem_filterMap.mp inside
      obtain ⟨x,present,rfl⟩ := own_item u p known
      have mem : b ∈ captures xs := List.mem_filterMap.mpr ⟨x,present,eq⟩
      have many := of_decide_eq_true many
      rw [r.times names (r.worded b mem)] at many
      exact ⟨b.name,many,b,mem,rfl,on⟩

theorem same_length (h : Parameters g word ps qs) : ps.length = qs.length := by
  induction h with
  | nil => rfl
  | capture _ _ _ _ ih | sequence _ _ _ _ _ ih | list _ _ _ _ _ ih | unpacking _ _ _ _ _ ih =>
    simp [ih]

end RustM4.HostTree

import Proofs.M4.TreeHeads

/-! The rules of a stored clause head are the rules of the canonical head.
A single plain argument stands for itself there, any other list for the
argument list of the call. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel HeadRules
open KatLang (Pattern)
open RustM3.Clauses (head)

variable {g : graph.Graph} {word : graph.Name → String} {o : Bool}
  {ps : List graph.Pattern} {xs : List Item} {qs : List Pattern}

/-- The captures of a clause head, read as the canonical model reads them. -/
structure Scan (g : graph.Graph) (word : graph.Name → String) (xs : List Item)
    (qs : List Pattern) : Prop where
  packed : xs.any (fun x => packed x.pattern) = false
  pointed : xs.any points = false
  lone : xs.any lone = Pattern.anyHasSingletonSequenceGroup qs
  levels : ((xs.map (·.level)).findSome? pair).isSome = Pattern.anyHasMultipleCollectingLevel qs
  collecting : Pattern.anyCollectingNames qs =
    ((captures xs).filter fun b => collects b.mode).map fun b => word b.name
  bound : qs.flatMap Pattern.boundNames = (captures xs).map fun b => word b.name
  worded : ∀ b ∈ captures xs, Worded g word b.name

theorem flat_kind {p : graph.Pattern} (kind : (∃ n, p.kind = .Number n) ∨ (∃ n, p.kind = .Text n) ∨
    ∃ b, p.kind = .Boolean b) : capture p = none ∧ Patterns.child p = none ∧ packed p = false ∧
      HeadRules.sequence p = false := by
  rcases kind with ⟨n,kind⟩|⟨n,kind⟩|⟨n,kind⟩ <;>
    simp [capture,Patterns.child,packed,HeadRules.sequence,kind]

theorem argument_count (h : Arguments g word ps qs) :
    Pattern.collectingCountAtCurrentLevel qs =
      ((ps.filterMap capture).filter fun b => collects b.mode).length := by
  unfold Pattern.collectingCountAtCurrentLevel
  induction h with
  | nil => rfl
  | @bind p b c _ _ kind _ how _ _ ih =>
    have here : capture p = some b := by simp [capture,kind]
    rw [List.filterMap_cons,here]
    cases c <;> simp [List.filter_cons,Pattern.isCollecting,collects,how,ih]
  | integer kind _ _ ih =>
    rw [List.filterMap_cons,(flat_kind (.inl ⟨_,kind⟩)).1]
    simpa [Pattern.isCollecting] using ih
  | string kind _ _ ih =>
    rw [List.filterMap_cons,(flat_kind (.inr (.inl ⟨_,kind⟩))).1]
    simpa [Pattern.isCollecting] using ih
  | bool kind _ ih =>
    rw [List.filterMap_cons,(flat_kind (.inr (.inr ⟨_,kind⟩))).1]
    simpa [Pattern.isCollecting] using ih
  | @sequence p _ _ _ _ _ kind _ _ _ _ ih | @list p _ _ _ _ _ kind _ _ _ _ ih =>
    have here : capture p = none := by simp [capture,kind]
    rw [List.filterMap_cons,here]
    simpa [Pattern.isCollecting] using ih

theorem argument_single (h : Arguments g word ps qs) :
    single ps = Pattern.isSingletonSequenceItems qs := by
  have flat {p : graph.Pattern} {xs q ys} (none' : capture p = none)
      (free : Pattern.isCollecting q = false) (rest : Arguments g word xs ys) :
      single (p::xs) = Pattern.isSingletonSequenceItems (q::ys) := by
    cases rest with
    | nil => simp [single,gathers,none',Pattern.isSingletonSequenceItems,free]
    | _ => simp [single,Pattern.isSingletonSequenceItems]
  cases h with
  | nil => rfl
  | @bind p b c _ _ kind _ how _ rest =>
    have here : capture p = some b := by simp [capture,kind]
    cases rest with
    | nil =>
      cases c <;> simp [single,gathers,here,collects,how,Pattern.isSingletonSequenceItems,
        Pattern.isCollecting]
    | _ => simp [single,Pattern.isSingletonSequenceItems]
  | integer kind _ rest => exact flat (flat_kind (.inl ⟨_,kind⟩)).1 rfl rest
  | string kind _ rest => exact flat (flat_kind (.inr (.inl ⟨_,kind⟩))).1 rfl rest
  | bool kind rest => exact flat (flat_kind (.inr (.inr ⟨_,kind⟩))).1 rfl rest
  | sequence kind _ _ rest => exact flat (by simp [capture,kind]) rfl rest
  | list kind _ _ rest => exact flat (by simp [capture,kind]) rfl rest

theorem argument_length (h : Arguments g word ps qs) : ps.length = qs.length := by
  induction h with
  | nil => rfl
  | bind _ _ _ _ _ ih | integer _ _ _ ih | string _ _ _ ih | bool _ _ ih | sequence _ _ _ _ _ ih
  | list _ _ _ _ _ ih => simp [ih]

theorem scan_plain {p : graph.Pattern} {q : Pattern} {rest : List Item} {ys : List Pattern}
    (r : Scan g word rest ys) (none' : capture p = none) (pack : packed p = false)
    (seq : HeadRules.sequence p = false) (one : Pattern.hasSingletonSequenceGroup q = false)
    (two : Pattern.hasMultipleCollectingLevel q = false) (three : Pattern.collectingNames q = [])
    (four : Pattern.boundNames q = []) : Scan g word (⟨o,p,[]⟩::rest) (q::ys) := by
  have empty : pair [] = none := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [List.any_cons,r.packed,pack]
    rfl
  · rw [List.any_cons,r.pointed]
    simp [points,none']
  · rw [List.any_cons,r.lone,Pattern.anyHasSingletonSequenceGroup,one]
    simp [lone,seq]
  · rw [Pattern.anyHasMultipleCollectingLevel,two,←r.levels]
    simp [empty]
  · rw [captures_cons,none',Pattern.anyCollectingNames,three,r.collecting]
    rfl
  · rw [captures_cons,none',List.flatMap_cons,four,r.bound]
    rfl
  · intro b mem
    rw [captures_cons,none'] at mem
    exact r.worded b mem

theorem scan_group {p : graph.Pattern} {q : Pattern} {v : List graph.Pattern} {bs ys : List Pattern}
    {below rest : List Item} (inner : Arguments g word v bs) (b : Scan g word below bs)
    (r : Scan g word rest ys) (none' : capture p = none) (pack : packed p = false)
    (one : (lone ⟨o,p,v⟩ || Pattern.anyHasSingletonSequenceGroup bs) =
      Pattern.hasSingletonSequenceGroup q)
    (two : Pattern.hasMultipleCollectingLevel q = (decide
      (1 < Pattern.collectingCountAtCurrentLevel bs) || Pattern.anyHasMultipleCollectingLevel bs))
    (three : Pattern.collectingNames q = Pattern.anyCollectingNames bs)
    (four : Pattern.boundNames q = bs.flatMap Pattern.boundNames) :
    Scan g word (⟨o,p,v⟩::(below ++ rest)) (q::ys) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [List.any_cons,List.any_append,r.packed,b.packed,pack]
    rfl
  · rw [List.any_cons,List.any_append,r.pointed,b.pointed]
    simp [points,none']
  · rw [List.any_cons,List.any_append,r.lone,b.lone,Pattern.anyHasSingletonSequenceGroup,←one,
      Bool.or_assoc]
  · have here := pair_some v
    rw [←argument_count inner] at here
    rw [Pattern.anyHasMultipleCollectingLevel,two,←r.levels,←b.levels,←here]
    simp only [some_any,List.map_cons,List.map_append,List.any_cons,List.any_append,Bool.or_assoc]
  · rw [captures_cons,none',captures_append,Pattern.anyCollectingNames,three,r.collecting,
      b.collecting]
    simp
  · rw [captures_cons,none',captures_append,List.flatMap_cons,four,r.bound,b.bound]
    simp
  · intro c mem
    rw [captures_cons,none',captures_append] at mem
    rcases List.mem_append.mp mem with mem|mem
    · cases mem
    · rcases List.mem_append.mp mem with mem|mem
      · exact b.worded c mem
      · exact r.worded c mem

theorem scanning (h : Arguments g word ps qs) :
    ∀ {o xs}, Unfold g o ps xs → Scan g word xs qs := by
  induction h with
  | nil =>
    intro o xs u
    cases u
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp [captures]⟩
  | @bind p b c _ ys kind hole how named _ ih =>
    intro o xs u
    obtain ⟨rest,rfl,more⟩ := open_plain (by simp [Patterns.child,kind]) u
    have r := ih more
    have here : capture p = some b := by simp [capture,kind]
    have empty : pair [] = none := rfl
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [List.any_cons,r.packed]
      simp [packed,kind]
    · rw [List.any_cons,r.pointed]
      cases c <;> simp [points,here,refers,how]
    · rw [List.any_cons,r.lone,Pattern.anyHasSingletonSequenceGroup]
      simp [lone,HeadRules.sequence,kind,Pattern.hasSingletonSequenceGroup]
    · rw [Pattern.anyHasMultipleCollectingLevel,←r.levels]
      simp [empty,Pattern.hasMultipleCollectingLevel]
    · rw [captures_cons,here,Pattern.anyCollectingNames,r.collecting]
      cases c <;> simp [Pattern.collectingNames,collects,how]
    · rw [captures_cons,here,List.flatMap_cons,r.bound]
      simp [Pattern.boundNames]
    · intro d mem
      rw [captures_cons,here] at mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact named
      · exact r.worded d mem
  | integer kind _ _ ih =>
    intro o xs u
    obtain ⟨none',flat,pack,seq⟩ := flat_kind (.inl ⟨_,kind⟩)
    obtain ⟨rest,rfl,more⟩ := open_plain flat u
    exact scan_plain (ih more) none' pack seq (by simp [Pattern.hasSingletonSequenceGroup])
      (by simp [Pattern.hasMultipleCollectingLevel]) (by simp [Pattern.collectingNames])
      (by simp [Pattern.boundNames])
  | string kind _ _ ih =>
    intro o xs u
    obtain ⟨none',flat,pack,seq⟩ := flat_kind (.inr (.inl ⟨_,kind⟩))
    obtain ⟨rest,rfl,more⟩ := open_plain flat u
    exact scan_plain (ih more) none' pack seq (by simp [Pattern.hasSingletonSequenceGroup])
      (by simp [Pattern.hasMultipleCollectingLevel]) (by simp [Pattern.collectingNames])
      (by simp [Pattern.boundNames])
  | bool kind _ ih =>
    intro o xs u
    obtain ⟨none',flat,pack,seq⟩ := flat_kind (.inr (.inr ⟨_,kind⟩))
    obtain ⟨rest,rfl,more⟩ := open_plain flat u
    exact scan_plain (ih more) none' pack seq (by simp [Pattern.hasSingletonSequenceGroup])
      (by simp [Pattern.hasMultipleCollectingLevel]) (by simp [Pattern.collectingNames])
      (by simp [Pattern.boundNames])
  | @sequence p j v bs _ ys kind get inner _ jh ih =>
    intro o xs u
    obtain ⟨below,rest,rfl,down,more⟩ := open_group (by simp [Patterns.child,kind]) get u
    refine scan_group inner (jh down) (ih more) (by simp [capture,kind]) (by simp [packed,kind]) ?_
      (by rw [Pattern.hasMultipleCollectingLevel]) (by rw [Pattern.collectingNames])
      (by rw [Pattern.boundNames])
    rw [Pattern.hasSingletonSequenceGroup,←argument_single inner]
    simp [lone,HeadRules.sequence,kind]
  | @list p j v bs _ ys kind get inner _ jh ih =>
    intro o xs u
    obtain ⟨below,rest,rfl,down,more⟩ := open_group (by simp [Patterns.child,kind]) get u
    refine scan_group inner (jh down) (ih more) (by simp [capture,kind]) (by simp [packed,kind]) ?_
      (by rw [Pattern.hasMultipleCollectingLevel]) (by rw [Pattern.collectingNames])
      (by rw [Pattern.boundNames])
    rw [Pattern.hasSingletonSequenceGroup]
    simp [lone,HeadRules.sequence,kind]

theorem head_arity (qs : List Pattern) : (head qs).topLevelArity = qs.length := by
  unfold head
  split <;> rfl

theorem head_lone (qs : List Pattern) :
    (head qs).headHasSingletonSequenceGroup = Pattern.anyHasSingletonSequenceGroup qs := by
  unfold head
  split <;> simp [Pattern.headHasSingletonSequenceGroup,Pattern.anyHasSingletonSequenceGroup,
    Pattern.hasSingletonSequenceGroup]

theorem head_levels (qs : List Pattern) : (head qs).hasMultipleCollectingLevel =
    (decide (1 < Pattern.collectingCountAtCurrentLevel qs) ||
      Pattern.anyHasMultipleCollectingLevel qs) := by
  unfold head
  split
  · next x c =>
    cases c <;> simp [Pattern.hasMultipleCollectingLevel,Pattern.collectingCountAtCurrentLevel,
      Pattern.anyHasMultipleCollectingLevel,Pattern.isCollecting,List.filter_cons]
  · simp [Pattern.hasMultipleCollectingLevel,Pattern.collectingCountAtCurrentLevel,
      Pattern.anyHasMultipleCollectingLevel,Pattern.isCollecting]
  · simp [Pattern.hasMultipleCollectingLevel,Pattern.collectingCountAtCurrentLevel,
      Pattern.anyHasMultipleCollectingLevel,Pattern.isCollecting]
  · simp [Pattern.hasMultipleCollectingLevel,Pattern.collectingCountAtCurrentLevel,
      Pattern.anyHasMultipleCollectingLevel,Pattern.isCollecting]
  · rw [Pattern.hasMultipleCollectingLevel]

theorem head_direct (qs : List Pattern) :
    (head qs).headHasDirectCollector = qs.any Pattern.isCollecting := by
  unfold head
  split <;> simp [Pattern.headHasDirectCollector,Pattern.isCollecting]

theorem head_repeated (qs : List Pattern) : (head qs).hasRepeatedNameIncludingCollecting =
    (Pattern.anyCollectingNames qs).any fun s =>
      decide (2 ≤ ((qs.flatMap Pattern.boundNames).filter (· == s)).length) := by
  unfold head
  split
  · next x c =>
    cases c <;> simp [Pattern.hasRepeatedNameIncludingCollecting,Pattern.collectingNames,
      Pattern.anyCollectingNames,Pattern.boundNames]
  · simp [Pattern.hasRepeatedNameIncludingCollecting,Pattern.collectingNames,
      Pattern.anyCollectingNames]
  · simp [Pattern.hasRepeatedNameIncludingCollecting,Pattern.collectingNames,
      Pattern.anyCollectingNames]
  · simp [Pattern.hasRepeatedNameIncludingCollecting,Pattern.collectingNames,
      Pattern.anyCollectingNames]
  · rw [Pattern.hasRepeatedNameIncludingCollecting,Pattern.collectingNames,Pattern.boundNames]

/-- The four rules of a clause head and its arity. -/
structure Matches (ps : List graph.Pattern) (xs : List Item) (q : Pattern) : Prop where
  packed : xs.any (fun x => packed x.pattern) = false
  refers : (xs.any fun x => (capture x.pattern).any fun b => refers b.mode) = false
  lone : xs.any lone = q.headHasSingletonSequenceGroup
  crowded : (crowded ps xs).isSome = q.hasMultipleCollectingLevel
  direct : (xs.any fun x => x.outer && gathers x.pattern) = q.headHasDirectCollector
  clash : (clash collects [] (captures xs)).isSome = q.hasRepeatedNameIncludingCollecting
  arity : ps.length = q.topLevelArity

theorem own_outer (u : Unfold g o ps xs) :
    ∀ p ∈ ps, ∃ x ∈ xs, x.outer = o ∧ x.pattern = p := by
  induction u with
  | nil => simp
  | cons _ _ _ _ rest =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
    · obtain ⟨x,there,on,eq⟩ := rest p mem
      exact ⟨x,by simp [there],on,eq⟩

theorem outer_any (u : Unfold g true ps xs) (f : graph.Pattern → Bool) :
    (xs.any fun x => x.outer && f x.pattern) = ps.any f := by
  rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨x,mem,on⟩
    rw [Bool.and_eq_true] at on
    exact ⟨_,outer_own u x mem on.1,on.2⟩
  · rintro ⟨p,mem,on⟩
    obtain ⟨x,there,top,rfl⟩ := own_outer u p mem
    exact ⟨x,there,by rw [top,on]; rfl⟩

theorem argument_direct (h : Arguments g word ps qs) : ps.any gathers = qs.any Pattern.isCollecting := by
  induction h with
  | nil => rfl
  | @bind p b c _ _ kind _ how _ _ ih =>
    rw [List.any_cons,List.any_cons,ih]
    cases c <;> simp [gathers,capture,kind,collects,how,Pattern.isCollecting]
  | integer kind _ _ ih | string kind _ _ ih | bool kind _ ih | sequence kind _ _ _ _ ih
  | list kind _ _ _ _ ih =>
    rw [List.any_cons,List.any_cons,ih]
    simp [gathers,capture,kind,Pattern.isCollecting]

/-- Names are equal exactly if their texts are, so both ways of counting
an occurrence agree. -/
theorem times_eq (names : Words.Identifies g.names) {bs : List graph.Capture}
    (worded : ∀ b ∈ bs, Worded g word b.name) {n : graph.Name} (named : Worded g word n) :
    ((bs.map fun b => word b.name).filter (· == word n)).length =
      (bs.filter fun b => decide (b.name = n)).length := by
  rw [List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro b mem
  simp only [Function.comp_apply]
  rw [beq_eq_decide]
  exact decide_eq_decide.mpr (word_eq names (worded b mem) named)

theorem matching (h : Arguments g word ps qs) (u : Unfold g true ps xs)
    (names : Words.Identifies g.names) : Matches ps xs (head qs) := by
  have r := scanning h u
  refine ⟨r.packed,r.pointed,?_,?_,?_,?_,?_⟩
  · rw [head_lone,r.lone]
  · have one := pair_some ps
    rw [←argument_count h] at one
    rw [crowded,Option.isSome_map,head_levels,←r.levels,←one]
    simp only [some_any,List.any_cons]
  · rw [outer_any u gathers,head_direct,argument_direct h]
  · rw [head_repeated,Bool.eq_iff_iff,HeadRules.repeats,List.any_eq_true,r.collecting,r.bound]
    constructor
    · rintro ⟨n,many,b,mem,rfl,on⟩
      refine ⟨word b.name,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨mem,on⟩,rfl⟩,?_⟩
      rw [times_eq names r.worded (r.worded b mem)]
      exact decide_eq_true many
    · rintro ⟨s,mem,many⟩
      obtain ⟨b,there,rfl⟩ := List.mem_map.mp mem
      obtain ⟨inside,on⟩ := List.mem_filter.mp there
      have many := of_decide_eq_true many
      rw [times_eq names r.worded (r.worded b inside)] at many
      exact ⟨b.name,many,b,inside,rfl,on⟩
  · rw [head_arity,argument_length h]

end RustM4.HostTree

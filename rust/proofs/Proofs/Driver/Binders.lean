import Proofs.Driver.Repairs

/-! A repeated marked binder conflicts even when a different occurrence was recorded first. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {a : Point} {v : Reader}

variable {ps : List Pat} {x : Pat}

variable {s : Source} {start direct nested : Bool} {h : Head} {b : raw.Binding}
  {c : catalog.Catalog} {v' : Vec raw.Binder} {key : catalog.Key} {outer fresh : Bool}
  {prev : raw.Binder}

def param (b : raw.Binding) := Syntax.Pattern.bind b.name (binding b.binder)

def storedType (h : Head) (b : raw.Binding) (outer fresh : Bool)
    (prev : raw.Binder) (c : catalog.Catalog) (v : Vec raw.Binder) (key : catalog.Key) : Head :=
  let now := param b
  let old := Syntax.Pattern.bind b.name (binding prev)
  let facts : Facts :=
    ⟨h.facts.ordinary,h.facts.direct_collector || (outer && matchesCollect now),
     h.facts.meta || metaBinder now,h.facts.catch_all && (fresh && fixed now),
     earliest h.facts.first_binding b.name⟩
  {h with
    facts,shape := key,names := c,first := v,
    repeated_collector := h.repeated_collector || (!fresh && (matchesCollect now || matchesCollect old)),
    bad_meta := h.bad_meta || (!fresh && (metaBinder now || metaBinder old)) ||
      (metaBinder now && !outer)}

theorem basicFact (a : Examined s start direct nested ps h)
    (record : RecordOf s (ps++[param b]) c v')
    (unseen : fresh = true ↔ s.spelling b.name ∉ immediateNames s ps)
    (again : fresh = false → firstTyped s ps (s.spelling b.name) prev) :
    Examined s start (direct || (outer && matchesCollect (param b)))
      (nested || (!outer && metaBinder (param b))) (ps++[param b])
      (storedType h b outer fresh prev c v' key) := by
  let word := s.spelling b.name
  have eq : writtenAs s (param b) = some word := rfl
  have rule (test : Pat → Bool) (atName : ∀ x y k, test (.bind x k) = test (.bind y k)) :
      Clash s (ps++[param b]) test ↔ Clash s ps test ∨
        (fresh = false ∧ (test (param b) = true ∨ test (.bind b.name (binding prev)) = true)) := by
    cases fresh with
    | true => simpa using (clashFresh (test := test) eq (unseen.mp rfl))
    | false =>
      obtain ⟨loc,mem,same⟩ := again rfl
      have prior : writtenAs s (.bind loc (binding prev)) = some word := congrArg some same
      rw [clashAgain eq mem prior,atName loc b.name (binding prev)]
      simp
  constructor
  · exact record
  · simpa only [storedType,List.filterMap_append,List.filterMap_cons,param,patternName,List.filterMap_nil]
      using a.first.add b.name
  · simp [storedType,a.simple,param,general]
  · simp [storedType,a.immediate]
  · simp [storedType,a.hasMeta]
  · rw [oneMore s ps eq]
    have same : (immediateNames s ps ++ [word]).Nodup ↔
        (immediateNames s ps).Nodup ∧ word ∉ immediateNames s ps := by
      simp [List.nodup_append];grind
    apply Bool.eq_iff_iff.mpr
    simp only [storedType,a.covers,List.all_append,List.all_cons,List.all_nil,Bool.and_eq_true,
      decide_eq_true_iff,unseen,same,word]
    tauto
  · rw [rule _ (by intro x y k;cases k <;> rfl)]
    simp only [storedType,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',a.repeated]
  rw [rule _ (by intro x y k;cases k <;> rfl)]
  simp only [storedType,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',a.rejected]
  tauto

end

/-! Earlier name positions are preserved under extension by later patterns. -/

section

variable {ps qs : List Pat} {x : Pat}

variable {s : Source} {ns : List Word} {word : Word} {b : raw.Binding}

theorem firstIndex (ns : List Word) (x : Word) :
    (introduce ns x).idxOf x = ns.idxOf x := by
  by_cases yes : x ∈ ns
  · simp [introduce,yes]
  rw [introduce,ite_eq_right yes,List.idxOf_append,ite_eq_right yes,
    List.idxOf_eq_length yes,List.idxOf_cons_self,Nat.zero_add]

theorem keepIndex (old : word ∈ ns) (more : List Word) :
    (more.foldl introduce ns).idxOf word = ns.idxOf word := by
  induction more generalizing ns with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    · unfold introduce
      split
      · rfl
      rw [List.idxOf_append,ite_eq_left old]
    unfold introduce
    split
    · exact old
    exact List.mem_append_left _ old

theorem registerIndex (s : Source) (ps qs : List Pat) (b : raw.Binding) :
    (classOf s (ps ++ param b::qs)).idxOf (s.spelling b.name) =
      (classOf s ps).idxOf (s.spelling b.name) := by
  let word := s.spelling b.name
  have written : writtenAs s (param b) = some word := rfl
  have seen : word ∈ introduce (classOf s ps) word := by
    unfold introduce;split <;> simp [*]
  have entered := keepIndex seen (immediateNames s qs)
  rw [firstIndex] at entered
  simp only [classOf,alphabet,wordsOf,List.filterMap_append,List.filterMap_cons,written,
    List.foldl_append,List.foldl_cons] at entered ⊢
  exact entered

end

/-! The name catalog and the first-occurrence marker table advance together. -/

section

variable {w : SourceFile} {a : Point} {v : Reader}

variable {ps : List Pat}

variable {s : Source} {h : Head} {b : raw.Binding} {c : catalog.Catalog} {fresh : Bool}
  {prev : raw.Binder} {id : Usize}

inductive Remember (h : Head) (b : raw.Binding) (id : Usize) :
    Bool → raw.Binder → Vec raw.Binder → Prop where
  | added {v : Vec raw.Binder} : alloc.vec.Vec.push h.first b.binder = .ok v → Remember h b id true b.binder v
  | known {old} : h.first.val[id.val]? = some old → Remember h b id false old h.first

theorem enroll (a : RecordOf w.s ps h.names h.first)
    (valid : guardAt w 0 w.text.val.length (param b)) (room : ps.length < Usize.max) :
    let word := w.s.spelling b.name
    ∃ k id fresh c prev v,
      catalog.Key.name w.text b.name = .ok k ∧
      catalog.Catalog.intern h.names k = .ok ((id,fresh),c) ∧
      Remember h b id fresh prev v ∧
      id.val = (classOf w.s ps).idxOf word ∧
      RecordOf w.s (ps++[param b]) c v ∧
      (fresh = true ↔ word ∉ immediateNames w.s ps) ∧
      (fresh = false → firstTyped w.s ps word prev) := by
  let word := w.s.spelling b.name
  have eq : writtenAs w.s (param b) = some word := rfl
  obtain ⟨k,id,c,get,put,index,seen⟩ :=
    a.1.register w (s := b.name) valid.1.2.1 valid.1.2.2 ((wordsBound w.s ps).trans_lt room)
  have change' : classOf w.s (ps++[param b]) = introduce (classOf w.s ps) word := by
    unfold classOf;rw [oneMore _ _ eq,alphabet_extra]
  by_cases mem : word ∈ immediateNames w.s ps
  · have exists' : word ∈ classOf w.s ps := (inAlphabet _ _).mpr mem
    obtain ⟨old,site,prior⟩ := a.lookup mem
    refine ⟨k,id,false,c,old,h.first,get,?_,.known ?_,index,⟨?_,?_⟩,?_,fun _ => prior⟩
    · simpa [word,show w.s.spelling b.name ∈ classOf w.s ps from exists'] using put
    · rw [index];exact site
    · rw [change'];exact seen
    · rw [change',introduce,ite_eq_left exists']
      exact keepTypes a (param b)
    simp [show w.s.spelling b.name ∈ immediateNames w.s ps from mem]
  have no : word ∉ classOf w.s ps := fun hx => mem ((inAlphabet _ _).mp hx)
  obtain ⟨v,push,append⟩ := RustM2.push h.first b.binder (a.limit.trans_lt room)
  refine ⟨k,id,true,c,b.binder,v,get,?_,.added push,index,⟨?_,?_⟩,?_,by simp⟩
  · simpa [show w.s.spelling b.name ∉ classOf w.s ps from no] using put
  · rw [change'];exact seen
  · rw [append,change',introduce,ite_eq_right no]
    exact Fragment.snocPair (keepTypes a _) ⟨b.name,by simp [param],rfl⟩
  exact iff_of_true rfl mem

end

/-! Connect the collecting, meta and fixed cases to the extracted insert and update instructions. -/

section

variable {w : SourceFile}

variable {h : Head} {b : raw.Binding} {c : catalog.Catalog} {v' : Vec raw.Binder}
  {key : catalog.Key} {outer fresh : Bool} {prev : raw.Binder} {id : Usize} {u1 u2 : Vec Usize}

def bindTag (b : raw.Binding) := if matchesCollect (param b) then 1#usize else 0#usize

set_option maxHeartbeats 2600000 in
theorem binderRun (get : catalog.Key.name w.text b.name = .ok key)
    (put : catalog.Catalog.intern h.names key = .ok ((id,fresh),c))
    (prior : Remember h b id fresh prev v')
    (tag : alloc.vec.Vec.push h.shape.symbols (bindTag b) = .ok u1)
    (index : alloc.vec.Vec.push u1 id = .ok u2) (outer : Bool) :
    Head.bind h w.text b outer = .ok (storedType h b outer fresh prev c v'
      {h.shape with symbols := u2}) := by
  obtain ⟨loc,form⟩ := b
  rw [Head.bind]
  cases prior with
  | added push =>
    cases outer <;> cases form <;> simp [bindTag,matchesCollect,param,Storage.binding] at tag
    all_goals
      cases previous : h.facts.first_binding with
      | none =>
        simp [get,put,push,tag,index,storedType,param,Storage.binding,fixed,matchesCollect,metaBinder,previous,earliest]
      | some site =>
        by_cases before : loc.start < site.start <;>
          simp [before,get,put,push,tag,index,storedType,param,Storage.binding,fixed,matchesCollect,metaBinder,previous,earliest]
  | known recorded =>
    cases form <;> simp [bindTag,matchesCollect,param,Storage.binding] at tag
    all_goals
      cases prev <;> cases previous : h.facts.first_binding
      all_goals try rename_i site; by_cases before : loc.start < site.start
      all_goals
        simp [readAt,storedType,param,Storage.binding,fixed,matchesCollect,metaBinder,earliest, *]
    all_goals cases outer <;> simp

end

end RustM3.Driver

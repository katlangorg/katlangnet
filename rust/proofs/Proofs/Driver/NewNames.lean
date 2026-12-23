import Proofs.Driver.Progress
import Proofs.Names.Index

/-! Ordinal spelling preserves membership and the unique index of each interned name. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {w : SourceFile} {r : Mask}

variable {x : Pat} {i : Nat}

open catalog Names

abbrev Word := List U16

def rankWord (word : Word) : Rank := [word.length :: Names.digits word,[]]

theorem sameWord {x y : Word} (h : rankWord x = rankWord y) : x = y := by
  simp only [rankWord,List.cons.injEq] at h
  exact digits_inj h.1.2

theorem spellKey (w : SourceFile) {s : source.Span}
    (ordered : s.start.val ≤ s.end.val) (cap : s.end.val ≤ w.text.val.length) :
    ∃ k, Key.name w.text s = .ok k ∧ Names.rank k = rankWord (w.s.spelling s) := by
  let k : Key := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  have huge := platform
  have len := w.start.bound
  obtain ⟨r,get,coeff,units⟩ := writeText (k := k) ordered cap (by
    simp [k,unitsAt];omega)
  refine ⟨r,?_,?_⟩
  · simpa [Key.name,Key.new,k] using get
  simp [spellingAt,rankWord,Names.rank,coeff,units,k,Names.digits]

variable {c : Catalog} {ns : List Word} {word : Word} {k : Key}

structure Named (c : Catalog) (ns : List Word) : Prop where
  indexed : Names.Indexed c
  stored : c.keys.val.map Names.rank = ns.map rankWord
  unique : ns.Nodup

theorem namedEmpty : Named Names.blank [] :=
  ⟨Names.empty,by simp [Names.blank],by simp⟩

theorem Named.size (h : Named c ns) : c.keys.val.length = ns.length := by
  simpa using congrArg List.length h.stored

theorem Named.present (h : Named c ns) (eq : Names.rank k = rankWord word) :
    k ∈ c.keys.val ↔ word ∈ ns := by
  constructor
  · intro mem
    have := List.mem_map_of_mem (f := Names.rank) mem
    rw [h.stored,eq] at this
    obtain ⟨x,yes,e⟩ := List.mem_map.mp this
    rwa [sameWord e] at yes
  intro mem
  have := List.mem_map_of_mem (f := rankWord) mem
  rw [←h.stored,←eq] at this
  obtain ⟨x,yes,e⟩ := List.mem_map.mp this
  rwa [identical e] at yes

theorem Named.position (h : Named c ns) (eq : Names.rank k = rankWord word)
    (get : c.keys.val[i]? = some k) : i = ns.idxOf word := by
  have step : (c.keys.val.map Names.rank)[i]? = some (rankWord word) := by
    rw [List.getElem?_map,get,Option.map_some,eq]
  rw [h.stored,List.getElem?_map] at step
  obtain ⟨x,read,same⟩ := Option.map_eq_some_iff.mp step
  obtain ⟨lt,at'⟩ := List.getElem?_eq_some_iff.mp read
  rw [← sameWord same,←at',h.unique.idxOf_getElem]

end

/-! An existing name is reused. A distinct spelling appends exactly one class. -/

section

variable {w : SourceFile} {a : Point}

variable {i : Nat}

open catalog Names

variable {c : Catalog} {ns : List Word} {word : Word} {k : Key}

def introduce (ns : List Word) (word : Word) : List Word :=
  if word ∈ ns then ns else ns ++ [word]

theorem introduction (h : Named c ns) (eq : Names.rank k = rankWord word)
    (room : ns.length < Usize.max) :
    ∃ i d, Catalog.intern c k = .ok ((i,decide (word ∉ ns)),d) ∧
      i.val = ns.idxOf word ∧ Named d (introduce ns word) := by
  obtain ⟨i,fresh,d,entered,ok,read,law⟩ := Names.intern h.indexed k (by rwa [h.size])
  cases fresh with
  | false =>
    change d = c at law
    subst d
    have old := (h.present eq).mp (List.mem_of_getElem? read)
    exact ⟨i,c,by simpa [old] using entered,h.position eq read,by simpa [introduce,old]⟩
  | true =>
    change k ∉ c.keys.val ∧ i.val = c.keys.val.length ∧ d.keys.val = c.keys.val ++ [k] at law
    have new : word ∉ ns := fun mem => law.1 ((h.present eq).mpr mem)
    refine ⟨i,d,by simpa [new] using entered,?_,ok,?_,?_⟩
    · rw [law.2.1,h.size,List.idxOf_eq_length new]
    · simp [law.2.2,h.stored,eq,introduce,new]
    rw [introduce,ite_eq_right new,List.nodup_append]
    exact ⟨h.unique,by simp,by simp;intro a ha e;exact new (e ▸ ha)⟩

theorem Named.register (h : Named c ns) (w : SourceFile) {s : source.Span}
    (ordered : s.start.val ≤ s.end.val) (cap : s.end.val ≤ w.text.val.length)
    (room : ns.length < Usize.max) :
    let spelling := w.s.spelling s
    ∃ k i d, Key.name w.text s = .ok k ∧ Catalog.intern c k = .ok ((i,decide (spelling ∉ ns)),d) ∧
      i.val = ns.idxOf spelling ∧ Named d (introduce ns spelling) := by
  obtain ⟨k,get,eq⟩ := spellKey w ordered cap
  obtain ⟨i,d,result⟩ := introduction h eq room
  exact ⟨k,i,d,get,result⟩

end

end RustM3.Driver

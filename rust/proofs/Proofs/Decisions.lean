import Relations.Contract
import Proofs.Blocking
import Proofs.Unique
import Proofs.Messages

/-! Composition rules. Instantiation requires the two whole-language
proofs. Neither direction is obtained by running an example. -/
namespace RustM3

open Aeneas.Std katlang_kernel

theorem clear_iff {d ds cap} (h : Retains d ds cap) :
    d.errors.val = 0 ↔ ds.any errorBit = false := by
  have b := blocking d h
  simp [diagnostics.Notices.blocked] at b
  rw [← b]
  simp [RustM2.eqval]

theorem Storage.History.clear_iff {d ds rs cap} (h : Storage.History d ds rs cap) :
    d.diagnostics.errors.val = 0 ↔ (ds.any errorBit || rs.any Storage.isError) = false := by
  obtain ⟨actual,observed,retained⟩ := h
  rw [RustM3.clear_iff retained,List.any_append,Storage.remembers observed]

theorem accepts_iff {g : Language}
    (total : Total g) (complete : Complete g) : Acceptance g := by
  intro t cap profile
  constructor
  · rintro ⟨ts,ns,ds,o,lex,grammar,root,good⟩
    obtain ⟨d,h,_,_,visible,_,_,reports⟩ := complete _ _ _ _ _ _ lex grammar cap
    exact ⟨d,h,(Storage.present visible).symm.trans root,reports.clear_iff.mpr good⟩
  · rintro ⟨doc,parse,root,good⟩
    obtain ⟨d,h,ds,o,lex,grammar,visible,_,_,reports⟩ := total t cap profile
    have eq := h.symm.trans parse
    simp at eq
    subst doc
    exact ⟨_,_,_,_,lex,grammar,(Storage.present visible).trans root,reports.clear_iff.mp good⟩

theorem rejection {g : Language}
    (total : Total g)
    (rootLaw : ∀ t ts ns ds profile o, Lex.Document t ts ns ds → g t ts ns profile o →
      (ds.any errorBit || o.reports.any Storage.isError) = false → o.root.isSome = true) : Rejection g := by
  intro t cap profile bad
  obtain ⟨doc,parse,spec⟩ := total t cap profile
  refine ⟨doc,parse,spec,Nat.pos_of_ne_zero (fun eq => ?_)⟩
  obtain ⟨ds,o,lex,grammar,_,_,_,reports⟩ := spec
  have good := reports.clear_iff.mp eq
  exact bad ⟨_,_,_,_,lex,grammar,rootLaw _ _ _ _ _ _ lex grammar good,good⟩

/-- All source slices including ones larger than the maximum are in
scope. These have a terminal result even at a budget of zero. -/
theorem source_limit (t : Units) (cap : Usize) (profile : reader.Profile)
    (large : 2097152 < t.val.length) :
    ∃ d, parser.parse t cap profile = .ok d ∧ d.root = none ∧ d.tokens.val = [] ∧
      d.numbers.val = [] ∧ d.height = none ∧ d.first_reserved = none ∧
      Retains d.diagnostics [⟨.SourceLength (Slice.len t),none,.Error⟩] (min cap.val 1000) ∧
      d.diagnostics.errors.val = 1 := by
  obtain ⟨l,ds,get,lex,sink,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,Nat.not_le_of_lt large] at lex
  obtain ⟨empty,numbers,rfl⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty,numbers,sink,sink.errors,errorBit]

end RustM3

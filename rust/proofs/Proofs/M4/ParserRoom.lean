import Proofs.M4.Acquired
import Relations.M4.Completion

/-! Storage at the raw parser boundary. Source length is checked before
the parser allocates its root. The empty core graph already owns one
bundle and one pattern vector. None of the following uses success of
lowering as evidence about the parser's output. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 Lowering

theorem empty_with_cost {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) (blank : d.tokens.val = []) :
    allocationCount d = 0 ∧ d.root = none ∧ (∃ g, graph.Graph.empty = .ok g ∧ Budget 0#usize g t d ∧
      CoreView.SeparateUses (baseOf 0#usize g) d.tree d.root) := by
  obtain ⟨l,_,tokenized,lex',_,_⟩ := Lex.tokenize t cap
  have tokens : l.items.val = [] := by
    obtain ⟨_,again,spec⟩ := source_parser t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨ds,o,lex,_⟩ := spec
    exact (Grammar.onePartition lex' lex).1.trans blank
  rw [parser.parse,tokenized,bind_ok] at read
  simp [raw.Tree.new,alloc.vec.Vec.is_empty,tokens] at read
  subst d
  obtain ⟨g,fresh,_,_,_,_,zero,_,_⟩ := Lowering.start
  refine ⟨by simp [allocationCount,headCount,total],rfl,g,fresh,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · constructor <;> simp [headCount]
  · constructor <;> simp [baseOf,zero]
  · simp
  · simp [touched]
  · constructor <;> simp [headCount,total,zero]
  · constructor <;> simp

theorem empty {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) (blank : d.tokens.val = []) :
    d.root = none ∧ (∃ g, graph.Graph.empty = .ok g ∧ Budget 0#usize g t d ∧
      CoreView.SeparateUses (baseOf 0#usize g) d.tree d.root) :=
  (empty_with_cost read blank).2

/-- All profiles and capacities, including zero and the truncation
marker. No upper bound on the submitted slice is assumed. -/
theorem oversized (t : Units) (cap : Usize) (profile : reader.Profile)
    (large : 2097152 < t.val.length) :
    ∃ d g, parser.parse t cap profile = .ok d ∧ graph.Graph.empty = .ok g ∧
      Budget 0#usize g t d ∧ CoreView.SeparateUses (baseOf 0#usize g) d.tree d.root ∧
      d.diagnostics.errors.val = 1 ∧
      ∃ h, lower.append 0#usize t d g = .ok (baseOf 0#usize g,h) ∧
        CoreView.Linked (baseOf 0#usize g) t d h ∧ lower.root (baseOf 0#usize g) d = .ok none := by
  obtain ⟨d,get,root,tokens,_,_,_,_,errors⟩ := source_limit t cap profile large
  obtain ⟨_,g,fresh,budget,separate⟩ := empty get tokens
  obtain ⟨_,start,index,count,bodies,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans fresh)
  obtain ⟨h,run,_,_,linked,_⟩ := Lowering.append index count budget
  exact ⟨d,g,get,fresh,budget,separate,errors,h,run,linked,by rw [root_address bodies,root]⟩

/-- Exact reduction of the all-slices storage obligation to the faulting
and successful parses which actually enter the parser's work stack. -/
theorem reduction :
    Completion.ParserStorage ↔
      ∀ (t : Units) (cap : Usize) (profile : reader.Profile) (d : raw.Document),
        t.val.length ≤ 2097152 → parser.parse t cap profile = .ok d → d.tokens.val ≠ [] →
        ∃ g, graph.Graph.empty = .ok g ∧ Budget 0#usize g t d ∧
          (d.diagnostics.errors.val = 0 →
            CoreView.SeparateUses (baseOf 0#usize g) d.tree d.root) := by
  constructor
  · intro all t cap profile d _ actual _
    obtain ⟨_,g,run,ok⟩ := all t cap profile
    cases Result.ok_injective (run.symm.trans actual)
    exact ⟨g,ok⟩
  intro small t cap profile
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨d,run,_⟩ := source_parser t cap profile
    by_cases blank : d.tokens.val = []
    · obtain ⟨_,g,fresh,budget,separate⟩ := empty run blank
      exact ⟨d,g,run,fresh,budget,fun _ => separate⟩
    obtain ⟨g,ok⟩ := small t cap profile d le run blank
    exact ⟨d,g,run,ok⟩
  obtain ⟨d,g,run,fresh,budget,separate,_⟩ := oversized t cap profile (by omega)
  exact ⟨d,g,run,fresh,budget,fun _ => separate⟩

end RustM4.ParserRoom

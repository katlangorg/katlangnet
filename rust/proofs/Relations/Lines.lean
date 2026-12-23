import Relations.Layout

/-! Significant source words. Out-of-range lookahead sees the terminal
token, never a repeated final item. The terminal has an actual location. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer

structure Page where
  words : List Token
  eof : Token
  last : eof.kind = .EndOfFile
  prior : ∀ t ∈ words, t.kind ≠ .EndOfFile

def Page.full (p : Page) := p.words ++ [p.eof]

def Page.word (p : Page) (i : Nat) := p.words[i]?.getD p.eof

theorem Page.past (p : Page) {i : Nat} (h : p.words.length ≤ i) :
    p.word i = p.eof := by simp [Page.word,List.getElem?_eq_none h]

theorem Page.final (p : Page) (i : Nat) :
    (p.word i).kind = .EndOfFile ↔ p.words.length ≤ i := by
  by_cases le : p.words.length ≤ i
  · simp [p.past le,p.last,le]
  have lt := lt_of_not_ge le
  have ne := p.prior _ (List.getElem_mem lt)
  simp [Page.word,List.getElem?_eq_getElem lt,ne,le]

theorem Page.position (p : Page) (i : Nat) :
    p.full[min i p.words.length]? = some (p.word i) := by
  by_cases le : p.words.length ≤ i
  · simp [Page.full,p.past le,min_eq_right le]
  have lt := lt_of_not_ge le
  simp [Page.full,min_eq_left lt.le,List.getElem?_append_left lt,Page.word,List.getElem?_eq_getElem lt]

end RustM3.Layout

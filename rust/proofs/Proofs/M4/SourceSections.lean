import Proofs.M4.OperandReached
import Proofs.M4.ShellRecords
import Proofs.M4.ExtentComplete
import Proofs.M4.SourceWalk

/-! Edges in the original document use five different bases. A
translated address is below the end of its section even in a graph
that already contains earlier documents or later declarations. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering ParserRoom
open Configured.Absent (Indexed Indices)
open Host.Storage (TermAddress)

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {g h : graph.Graph}
  {i j : Usize} {cap : Usize} {profile : reader.Profile}

structure Sections (r : lower.Region) (t : Slice U16) (d : raw.Document)
    (g : graph.Graph) : Prop where
  data : Rebased r t d g
  shells : ∃ first, Bodies r first d.tree g

theorem spelling {n w} (word : Words.Spells g.names n w) : n.val < g.names.words.val.length := by
  by_contra outside
  rw [Words.Spells,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at word
  cases word

theorem translated {α β : Type} {us : List α} {vs : List β} {rel : α → β → Prop}
    {base : Usize} (paired : Section base us vs rel) (edge : Edge base i j)
    (source : i.val < us.length) : j.val < vs.length := by
  obtain ⟨_,get,_⟩ := paired _ _ (List.getElem?_eq_getElem source)
  rw [edge]
  exact (List.getElem?_eq_some_iff.mp get).choose

theorem Sections.operand (s : Sections r t d g) {x y}
    (edge : Edge r.nodes x y) (inside : Operands.Inside d.tree x) :
    y.val < g.nodes.val.length :=
  translated s.data.nodes edge inside

theorem Sections.row (s : Sections r t d g) (edge : Edge r.bundles i j)
    (inside : i.val < d.tree.bundles.val.length) : j.val < g.rows.val.length :=
  translated s.data.rows edge inside

theorem Sections.body (s : Sections r t d g) (edge : Edge r.bodies i j)
    (inside : i.val < d.tree.bodies.val.length) : j.val < g.bodies.val.length := by
  obtain ⟨_,all⟩ := s.shells
  obtain ⟨_,there,_⟩ := all _ _ (List.getElem?_eq_getElem inside)
  rw [edge]
  exact (List.getElem?_eq_some_iff.mp there).choose

theorem Sections.pattern (s : Sections r t d g) (edge : Edge r.patterns i j)
    (inside : i.val < d.tree.patterns.val.length) : j.val < g.patterns.val.length := by
  obtain ⟨_,_,id,there,_⟩ := s.data.heads _ _ (List.getElem?_eq_getElem inside)
  rw [edge,←id]
  exact (List.getElem?_eq_some_iff.mp there).choose

theorem Sections.term (s : Sections r t d g) {f z} (image : Image r t d g.names f z)
    (refs : Operands.Children d.tree f) (rows : Indexed d.tree f) (free : Shells.Form d.tree f) :
    TermAddress g g.bodies.val.length z := by
  cases image with
  | placeholder => exact .hole
  | grace edge => exact .grace (s.operand edge refs)
  | block edge => exact .ordinary (s.body edge (free _ rfl).1)
  | load word | resolve word | string word => exact .ordinary (spelling word)
  | number | boolean | empty => exact .ordinary trivial
  | list edge | capture edge => exact .ordinary (s.row edge rows)
  | unary edge | spread edge => exact .ordinary (s.operand edge refs)
  | binary l h => exact .ordinary ⟨s.operand l refs.1,s.operand h refs.2⟩
  | call n items => exact .ordinary ⟨s.operand n refs,s.row items rows.2⟩
  | project n items => exact .ordinary ⟨s.operand n refs,s.row items rows⟩
  | chain n links => exact .ordinary ⟨s.operand n refs,translated s.data.links links rows⟩
  | @dot _ _ args _ _ _ target _ receiver word route fallback =>
    refine .ordinary ⟨s.operand receiver refs.1,spelling word,s.operand fallback refs.2,?_⟩
    cases args <;> cases target <;> simp only [Optional] at route
    · simp
    simpa using s.row route rows

end RustM4.SourceImage

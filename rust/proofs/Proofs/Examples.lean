import Proofs.Encoding

/-! Constructive witnesses for the grammar and public execution theorems. -/

namespace RustM2

open KatLang katlang_kernel

namespace Examples

open Aeneas.Std Encoding

def Covered (source : String) : Prop :=
  ∃ p, Source source p ∧
    ∃ r, katlang_kernel.run (read source) = .ok (.Ok r) ∧ Locations.Safe (read source) r ∧
      match issueFor p with
      | some d => Refusal d r
      | none => Live (read source) p.worksheet r

private abbrev atText (source : String) (h : (units source).length ≤ 4096) :=
  Slice.from (units source) (h.trans (by have := room; omega))

private abbrev vec {α : Type} (xs : List α) (h : xs.length ≤ 4096) :=
  alloc.vec.Vec.from xs (h.trans (by have := room; omega))

private abbrev mark (i j : Nat) (a : i ≤ UScalar.cMax .Usize := by decide)
    (b : j ≤ UScalar.cMax .Usize := by decide) : Span :=
  ⟨UScalar.ofNat i a,UScalar.ofNat j b⟩

private abbrev glyph (i : Nat) (a : i ≤ UScalar.cMax .Usize := by decide)
    (b : i+1 ≤ UScalar.cMax .Usize := by decide) := mark i (i+1) a b

private theorem covers {source : String} {ps bs args : List Tok} {issue : Option Span}
    {params : List syntax.Parameter} {body : syntax.Expression} {actual : List syntax.Argument}
    (n l r eq lf c o z : Span)
    (head : Head ps params) (expr : Leaf false bs body) (arguments : Args z args actual issue)
    (small : (units source).length ≤ 4096) (hp : params.length ≤ 4096) (ha : actual.length ≤ 4096)
    (spells : Spells 0 (units source)
      ([⟨.Name,n⟩,⟨.Open,l⟩] ++ ps ++ [⟨.Close,r⟩,⟨.Equal,eq⟩] ++ bs ++
        [⟨.Line,lf⟩] ++ [⟨.Name,c⟩,⟨.Open,o⟩] ++ args ++ [⟨.Close,z⟩]))
    (closed : Closed (atText source small)
      ⟨n,vec params hp,body,c,extent c z,vec actual ha⟩ issue) : Covered source := by
  let parsed : Parsed :=
    ⟨.Application ⟨n,vec params hp,body,c,extent c z,vec actual ha⟩,issue⟩
  have inside : Input (atText source small) parsed := by
    refine ⟨?_,?_,closed⟩
    · simpa only [atText,Slice.from_val] using small
    simp only [atText,Slice.from_val]
    refine ⟨_,spells,?_⟩
    simpa only [lines,List.map_nil,List.nil_append,List.append_nil] using Rows.call (before := []) (after := []) (between := [])
      (n := n) (l := l) (r := r) (eq := eq) (lf := lf) (c := c) (o := o) (z := z)
      (vec params hp) body (vec actual ha) (by simpa only [vec,alloc.vec.Vec.from_val] using head)
      expr (by simpa only [vec,alloc.vec.Vec.from_val] using arguments)
  have full : Source source parsed := ⟨_,Slice.from_val _ _,inside⟩
  exact ⟨_,full,worksheet full⟩

private theorem wordHere {i : Nat} {u : U16} {us : List U16} {k} {b : Span} {ts}
    (first : letter u.val)
    (tail : ∀ v ∈ List.take (b.end.val - (i+1)) us, constituent v.val)
    (final' : ∀ v ∈ (List.drop (b.end.val - (i+1)) us).head?.toList, ¬ constituent v.val)
    (word : Word (u :: List.take (b.end.val - (i+1)) us) k)
    (start : b.start.val = i)
    (stop : b.end.val = i + (u :: List.take (b.end.val - (i+1)) us).length)
    (next : Spells b.end.val (List.drop (b.end.val - (i+1)) us) ts) :
    Spells i (u::us) (⟨k,b⟩::ts) := by
  have h := Spells.word first tail (fun v eq => final' v (by simp [eq])) word start stop next
  simpa only [List.cons_append,List.take_append_drop] using h

private abbrev mkName (i j : Nat) (a : i ≤ UScalar.cMax .Usize := by decide)
    (b : j ≤ UScalar.cMax .Usize := by decide) := Parameter.fixed (s := mark i j a b)

/-- Only certificate construction. The choices of token, extent, leaf,
head and spread are supplied by each proof below. -/
local macro "checkSpelling" : tactic => `(tactic|
  repeat first
    | exact Spells.nil _
    | refine Spells.space (by unfold horizontal; decide) ?_
    | refine Spells.symbol (by constructor) rfl rfl ?_
    | refine wordHere (by unfold letter; decide)
        (by unfold constituent letter; decide)
        (by unfold constituent letter; decide)
        (by first | exact .yes (by decide) | exact .no (by decide) | exact .id (by decide))
        rfl rfl ?_)

local macro "finishExample" : tactic => `(tactic|
  (· decide
   · decide
   · decide
   · checkSpelling
   · constructor
     · decide
     · decide
     · simp [vec,alloc.vec.Vec.from_val] <;> decide
     · decide
     · simp [names,vec,alloc.vec.Vec.from_val] <;> decide
     · first | exact .inr rfl | exact .inl (by decide)))

theorem identity : Covered "Id(a) = a\nId(true)" := by
  refine covers (mark 0 2) (glyph 2) (glyph 4) (glyph 6) (glyph 9) (mark 10 12) (glyph 12)
    (glyph 17) (.some (.one (mkName 3 4))) (.parameter (s := glyph 8))
    (.some (.one (.one (.boolean (b := true) (s := mark 13 17))))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem unused : Covered "K(a) = true\nK(K())" := by
  refine covers (glyph 0) (glyph 1) (glyph 3) (glyph 5) (glyph 11) (glyph 12) (glyph 13)
    (glyph 17) (.some (.one (mkName 2 3))) (.boolean (b := true) (s := mark 7 11))
    (.some (.one (.one (.call (n := glyph 14) (l := glyph 15) (r := glyph 16))))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem demanded : Covered "Id(a) = a\nId(Id())" := by
  refine covers (mark 0 2) (glyph 2) (glyph 4) (glyph 6) (glyph 9) (mark 10 12) (glyph 12)
    (glyph 17) (.some (.one (mkName 3 4))) (.parameter (s := glyph 8))
    (.some (.one (.one (.call (n := mark 13 15) (l := glyph 15) (r := glyph 16))))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem rejected : Covered "Id(a) = a\nId(Id(), false)" := by
  refine covers (mark 0 2) (glyph 2) (glyph 4) (glyph 6) (glyph 9) (mark 10 12) (glyph 12)
    (glyph 24) (.some (.one (mkName 3 4))) (.parameter (s := glyph 8))
    (.some (.more (comma := glyph 17)
      (.one (.call (n := mark 13 15) (l := glyph 15) (r := glyph 16)))
      (.one (.one (.boolean (b := false) (s := mark 19 24)))))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem formation : Covered "Id(a) = a\nId(false, Id()*)" := by
  refine covers (mark 0 2) (glyph 2) (glyph 4) (glyph 6) (glyph 9) (mark 10 12) (glyph 12)
    (glyph 25) (.some (.one (mkName 3 4))) (.parameter (s := glyph 8))
    (.some (.more (comma := glyph 18) (.one (.boolean (b := false) (s := mark 13 18)))
      (.one (.spread (star := glyph 24)
        (.call (n := mark 20 22) (l := glyph 22) (r := glyph 23)) rfl)))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem empty_value : Covered "F(a) = a\nF(())" := by
  refine covers (glyph 0) (glyph 1) (glyph 3) (glyph 5) (glyph 8) (glyph 9) (glyph 10)
    (glyph 13) (.some (.one (mkName 2 3))) (.parameter (s := glyph 7))
    (.some (.one (.one (.empty (l := glyph 11) (r := glyph 12))))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem empty_spread : Covered "F(a) = a\nF(()*)" := by
  refine covers (glyph 0) (glyph 1) (glyph 3) (glyph 5) (glyph 8) (glyph 9) (glyph 10)
    (glyph 14) (.some (.one (mkName 2 3))) (.parameter (s := glyph 7))
    (.some (.one (.spread (star := glyph 13)
      (.empty (l := glyph 11) (r := glyph 12)) rfl))) ?_ ?_ ?_ ?_ ?_
  finishExample

private abbrev middle :=
  Head.some (.more (comma := glyph 8) (mkName 7 8)
    (.more (comma := glyph 13) (.collect (star := glyph 10) (s := mark 11 13) rfl)
      (.one (mkName 15 16))))

theorem empty_middle : Covered "Middle(a, *xs, z) = xs\nMiddle(false, true)" := by
  refine covers (mark 0 6) (glyph 6) (glyph 16) (glyph 18) (glyph 22) (mark 23 29) (glyph 29)
    (glyph 41) middle (.parameter (s := mark 20 22))
    (.some (.more (comma := glyph 35) (.one (.boolean (b := false) (s := mark 30 35)))
      (.one (.one (.boolean (b := true) (s := mark 37 41)))))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem single_middle : Covered "Middle(a, *xs, z) = xs\nMiddle(true, false, true)" := by
  refine covers (mark 0 6) (glyph 6) (glyph 16) (glyph 18) (glyph 22) (mark 23 29) (glyph 29)
    (glyph 47) middle (.parameter (s := mark 20 22))
    (.some (.more (comma := glyph 34) (.one (.boolean (b := true) (s := mark 30 34)))
      (.more (comma := glyph 41) (.one (.boolean (b := false) (s := mark 36 41)))
        (.one (.one (.boolean (b := true) (s := mark 43 47))))))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem trailing : Covered "Id(a) = a\nId(true, )" := by
  refine covers (mark 0 2) (glyph 2) (glyph 4) (glyph 6) (glyph 9) (mark 10 12) (glyph 12)
    (glyph 19) (.some (.one (mkName 3 4))) (.parameter (s := glyph 8))
    (.trailing (comma := glyph 17)
      (.one (.one (.boolean (b := true) (s := mark 13 17))))) ?_ ?_ ?_ ?_ ?_
  finishExample

theorem several_collectors : Covered "F(*a,*b,*c)=c\nF()" := by
  refine covers (glyph 0) (glyph 1) (glyph 10) (glyph 11) (glyph 13) (glyph 14) (glyph 15)
    (glyph 16) (.some (.more (comma := glyph 4)
      (.collect (star := glyph 2) (s := glyph 3) rfl)
      (.more (comma := glyph 7) (.collect (star := glyph 5) (s := glyph 6) rfl)
        (.one (.collect (star := glyph 8) (s := glyph 9) rfl)))))
    (.parameter (s := glyph 12)) .nil ?_ ?_ ?_ ?_ ?_
  finishExample

theorem no_parameters : Covered "G()=()\nG()" := by
  refine covers (glyph 0) (glyph 1) (glyph 2) (glyph 3) (glyph 6) (glyph 7) (glyph 8)
    (glyph 9) .nil (.empty (l := glyph 4) (r := glyph 5)) .nil ?_ ?_ ?_ ?_ ?_
  finishExample

private abbrev suffixed := Head.some (.more (comma := glyph 4)
  (.collect (star := glyph 2) (s := glyph 3) rfl)
  (.more (comma := glyph 6) (mkName 5 6) (.one (mkName 7 8))))

private abbrev pair := Args.some (closer := glyph 24)
  (.more (comma := glyph 18) (.one (.boolean (b := true) (s := mark 14 18)))
    (.one (.one (.boolean (b := false) (s := mark 19 24)))))

theorem first_suffix : Covered "R(*m,s,t)=s\nR(true,false)" := by
  refine covers (glyph 0) (glyph 1) (glyph 8) (glyph 9) (glyph 11) (glyph 12) (glyph 13)
    (glyph 24) suffixed (.parameter (s := glyph 10)) pair ?_ ?_ ?_ ?_ ?_
  finishExample

theorem second_suffix : Covered "R(*m,s,t)=t\nR(true,false)" := by
  refine covers (glyph 0) (glyph 1) (glyph 8) (glyph 9) (glyph 11) (glyph 12) (glyph 13)
    (glyph 24) suffixed (.parameter (s := glyph 10)) pair ?_ ?_ ?_ ?_ ?_
  finishExample

theorem grouped_root : Covered "\u2003(())\r\n" := by
  let src := "\u2003(())\r\n"
  let p : Parsed := ⟨.Literal .Empty,none⟩
  have inside : Source src p := by
    refine ⟨atText src (by unfold src; decide),Slice.from_val _ _,?_,?_,trivial⟩
    · simp only [atText,Slice.from_val]
      unfold src
      decide
    simp only [atText,Slice.from_val]
    refine ⟨_,?_,Rows.literal (before := []) (after := [glyph 6])
      (.group (l := glyph 1) (r := glyph 4) (.empty (l := glyph 2) (r := glyph 3)))⟩
    unfold src
    checkSpelling
  exact ⟨_,inside,worksheet inside⟩

end Examples
end RustM2

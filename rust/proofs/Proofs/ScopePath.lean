import Relations.Occurrence
import Proofs.Provenance.Edges

/-! A group at any finite path through the syntax has the tag
determined from the entire collection of its arms. -/

namespace RustM3.Provenance

open Clauses Grammar

def ElementAt (s : Source) : Element → Prop
  | .scope b => ScopeAt s b
  | .declaration d => DeclAt s d
  | .arm a => ArmAt s a
  | .term x => TermAt s x
  | .form f => FormAt s f

variable {s : Source} {root : Syntax.Scope}

theorem ScopeAt.descend (h : ScopeAt s root) {x : Element} (path : Within root x) :
    ElementAt s x := by
  induction path with
  | rootHere => exact h
  | opening _ mem ih => cases ih with | mk os _ _ => exact os _ mem
  | row _ mem ih => cases ih with | mk _ _ es => exact es _ mem
  | member _ mem ih => cases ih with | mk _ ds _ => exact ds _ mem
  | property _ ih => cases ih with | single _ scope _ => exact scope
  | assignment _ ih => cases ih with | assignment _ scope => exact scope
  | branch _ mem ih =>
    cases ih with
    | clauses head rest _ _ => exact All.cons head rest _ mem
  | body _ ih => cases ih with | mk _ b => exact b
  | inspect _ ih => cases ih with | mk form _ => exact form
  | block _ ih => cases ih with | block b => exact b
  | grace _ ih => cases ih with | grace child => exact child
  | capture _ mem ih => cases ih with | capture xs => exact xs _ mem
  | list _ mem ih => cases ih with | list xs => exact xs _ mem
  | call _ mem ih => cases ih with | call f xs => exact All.cons f xs _ mem
  | dot _ mem ih =>
    cases ih with
    | dot r _ xs f => exact All.cons r (All.cons f xs) _ mem
  | project _ mem ih => cases ih with | project e xs => exact All.cons e xs _ mem
  | spread _ ih => cases ih with | spread e _ => exact e
  | unary _ ih => cases ih with | unary e => exact e
  | left _ ih => cases ih with | binary a _ => exact a
  | right _ ih => cases ih with | binary _ b => exact b
  | first _ ih => cases ih with | comparison e _ => exact e
  | link _ mem ih => cases ih with | comparison _ xs => exact xs _ mem

end RustM3.Provenance

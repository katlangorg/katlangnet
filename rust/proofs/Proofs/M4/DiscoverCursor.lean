import Proofs.M4.DiscoverQueue
import Proofs.M4.AbsentCursors

/-! Child cursors count the stored fallback of a dot but never
recurse through it. The next cursor is pushed before any operand. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel modules.discover Ownership RustM3.Layout

variable {g : graph.Graph} {s : Scan} {xs : List Job} {n : graph.Node}
  {e : graph.Expression} {es : List Ownership.Address}

def operands (n : graph.Node) (i : Usize) : Option Ownership.Address → List Job
  | none => []
  | some (_, .inr .Fallback) => [.rest n (inc i)]
  | some (v, _) => [.row v, .rest n (inc i)]

private theorem context (c : Context) (t : graph.Term) (pos : walk.Position) :
    ∃ d, Context.nested c t pos = .ok d := by
  cases t
  case Dot _ _ _ args _ =>
    cases args
    · cases pos <;> simp [Context.nested,Context.with,Context.below,lift]
    · simp [Context.nested,Context.with,Context.below,lift]
  all_goals simp [Context.nested,Context.with,Context.below,lift]

private theorem next (c : Context) (i : Usize) (v : graph.Node) (pos : walk.Position)
    (read : g.nodes.val[n.val]? = some e)
    (child : walk.child g e.term i = .ok (some (v,pos))) (h : Holds s.work xs)
    (room : xs.length + (operands n i (some (Ownership.address (v,pos)))).length ≤ Usize.max) :
    Scheduled s (operands n i (some (Ownership.address (v,pos))) ++ xs)
      (Scan.step s g (.Children n c i)) := by
  have spare : xs.length < Usize.max := by
    cases pos <;> simp [Ownership.address,operands] at room <;> omega
  obtain ⟨q,put,stack⟩ := h.push (.Children n c (inc i)) spare
  obtain ⟨d,down⟩ := context c e.term pos
  unfold inc at put
  simp only [Scan.step,(Admit.expr_iff ..).mpr read,bind_ok,child,lift,put]
  by_cases fallback : pos = .Fallback
  · subst pos
    exact ⟨q,by simp,stack⟩
  obtain ⟨u,add,after⟩ := stack.push (.Row v d) (by
    simp only [List.length_cons]
    cases pos <;> first | contradiction | (simp [Ownership.address,operands] at room; omega))
  refine ⟨u,?_,?_⟩
  · cases hp : pos <;> first | contradiction | (simp only [hp] at down; simp [down,add])
  cases pos <;> first | contradiction | exact after

theorem cursor (c : Context) (i : Usize) (read : g.nodes.val[n.val]? = some e)
    (order : children g e.term = some es) (h : Holds s.work xs)
    (room : xs.length + (operands n i es[i.val]?).length ≤ Usize.max) :
    Scheduled s (operands n i es[i.val]? ++ xs) (Scan.step s g (.Children n c i)) := by
  obtain ⟨o,call,eq⟩ := child_order order i
  rw [← eq] at room ⊢
  cases o with
  | none => exact ⟨_,by simp [Scan.step,(Admit.expr_iff ..).mpr read,call],h⟩
  | some pair =>
    obtain ⟨v,pos⟩ := pair
    exact next c i v pos read call h room

end RustM4.SourceImage.Discovery

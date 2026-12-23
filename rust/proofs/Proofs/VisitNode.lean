import Proofs.VisitRows

/-! Height and traversal order for leaves, spreading and calls. -/

namespace RustM3.Survey

open Aeneas.Std katlang_kernel parser parser.measure RustM2 Fragment

variable {m : parser.Parser} {w : Work} {xs ys : List (Path × Part)} {r p : Path} {a : Part}
  {t : raw.Tree} {n : raw.Node} {u : source.Span} {b : raw.Bundle}

/-- Terminal expressions of weight one used by M2, including the
synthetic recovery operand. -/
inductive LeafNode : raw.Form → Prop where
  | empty : LeafNode .Empty
  | truth (v : Bool) : LeafNode (.Boolean v)
  | ref (s : Span) : LeafNode (.Resolve s)
  | missing : LeafNode .Placeholder

theorem leaf {f : raw.Form} {written : Span} (item : Node m.tree n f u written)
    (terminal : LeafNode f) (small : r.depth.val+1 ≤ 640)
    (rest : Visits m xs) : Visits m ((r,.Expression n)::xs) := by
  obtain ⟨_,get⟩ := item.get
  let p : Path := ⟨Layout.inc r.depth,some u⟩
  have huge := RustM2.room
  apply visit (p := p) (ys := xs)
  · cases terminal <;> simp [measure.descend,get,core.option.Option.is_some,Path.plus,p,
      Layout.inc,lift]
  · change (Layout.inc r.depth).val ≤ 640
    rwa [Layout.inc_val _ (by omega)]
  · intro w h
    refine ⟨w,?_,h⟩
    cases terminal <;> simp [Work.children,Work.expression,get]
  exact rest

def spanPath (r : Path) (s : Span) (cost : Usize) : Path :=
  ⟨core.num.Usize.saturating_add r.depth cost,some s⟩

theorem descendPath (r : Path) (s : Span) (cost : Usize)
    (low : r.depth.val+cost.val ≤ 640) :
    (spanPath r s cost).depth.val = r.depth.val+cost.val := by
  have := RustM2.room
  exact add_val _ _ (by omega)

theorem spread {child : raw.Node} {marker : Span}
    (item : Node m.tree n (.Spread child marker) u u)
    (small : r.depth.val+1 ≤ 640) (space : xs.length < Usize.max)
    (rest : Visits m ((spanPath r u 1#usize,.Expression child)::xs)) :
    Visits m ((r,.Expression n)::xs) := by
  obtain ⟨_,get⟩ := item.get
  apply visit (p := spanPath r u 1#usize) _ _ _ rest
  · simp [measure.descend,get,core.option.Option.is_some,Path.plus,spanPath,lift]
  · rw [descendPath _ _ _ (by simpa using small)]
    simpa using small
  intro w h
  simpa [Work.children,Work.expression,get] using
    push h (spanPath r u 1#usize) (.Expression child) space

theorem call {callee : raw.Node} {ns : List raw.Node}
    (item : Node m.tree n (.Call callee b) u u) (fields : Fields m.tree b ns)
    (small : r.depth.val+2 ≤ 640) (space : xs.length+ns.length < Usize.max)
    (rest : Visits m ((spanPath r u 2#usize,.Expression callee)::
      (jobs (spanPath r u 2#usize) ns ++ xs))) :
    Visits m ((r,.Expression n)::xs) := by
  obtain ⟨_,get⟩ := item.get
  let p := spanPath r u 2#usize
  apply visit (p := p) _ _ _ rest
  · simp [measure.descend,get,core.option.Option.is_some,Path.plus,p,spanPath,lift]
  · rw [show p = spanPath r u 2#usize by rfl,descendPath _ _ _ (by simpa using small)]
    simpa using small
  intro w h
  obtain ⟨v,pushed,ready⟩ := loadRows fields h space.le p
  obtain ⟨q,first,done⟩ := push ready p (.Expression callee) (by simp [jobs];omega)
  exact ⟨q,by simp [Work.children,Work.expression,get,pushed,first],done⟩

end RustM3.Survey

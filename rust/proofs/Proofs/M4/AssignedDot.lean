import Proofs.M4.AssignedTerm

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem dotTerm {i : graph.Node} {e : graph.Expression} {recv title site args alt paths}
    (read : g.nodes.val[i.val]? = some e) (kind : e.term = .Dot recv title site args alt)
    (ok : Catalogued s) (ready : Scheduled g s (termEdges e.term paths)) :
    Expression s g i e.term := by
  rw [kind] at ready ⊢
  have head : Known s 0#usize recv := ready (rowEdge recv) (.head _)
  have tail : Known s 0#usize alt := ready (rowEdge alt) (.tail _ (.head _))
  obtain ⟨x,yes⟩ := head
  obtain ⟨y,back⟩ := tail
  obtain ⟨key,r,v,tag,first,second,syms,nums⟩ := four 13#usize x title y
  have atI := (Admit.expr_iff g _ _).mpr read
  cases args with
  | none =>
    refine ⟨{key with symbols := v},?_,?_⟩
    · simp [admission.written.Shapes.expression,newKey,atI,kind,node ok.addresses yes,
        node ok.addresses back,tag,first,second]
    intro l marked
    simp [fields,term,syms,nums,marked _ _ _ yes,marked _ _ _ back]
  | some b =>
    have child : Known s 1#usize b := ready (bare (.Rows b false)) (by simp [termEdges])
    obtain ⟨z,hit⟩ := child
    obtain ⟨w,add,all⟩ := RustM2.push v z (by simp [syms];have := room;omega)
    refine ⟨{key with symbols := w},?_,?_⟩
    · simp [admission.written.Shapes.expression,newKey,atI,kind,node ok.addresses yes,
        node ok.addresses back,tag,first,second,rows ok.addresses hit,add]
    intro l marked
    simp [fields,term,all,syms,nums,marked _ _ _ yes,marked _ _ _ back,marked _ _ _ hit]

end RustM4.Written.Keys

import Proofs.M4.AssignedDot
import Proofs.M4.AssignedChain

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural


variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

set_option maxHeartbeats 3200000 in
theorem expression {i : graph.Node} {e : graph.Expression} {paths}
    (read : g.nodes.val[i.val]? = some e)
    (ok : Catalogued s) (bounds : Room g acc)
    (edges : Ownership.children g e.term = some paths)
    (ready : Scheduled g s (termEdges e.term paths))
    (nested : ∀ b, e.term = .Block b → ∃ a, g.bodies.val[b.val]? = some a) :
    Expression s g i e.term := by
  have atI := (Admit.expr_iff g _ _).mpr read
  cases kind : e.term with
  | Number x =>
    obtain ⟨k,run,eq,nums⟩ := number (g := g) (i := i) (x := x) ⟨e,read,kind⟩ s
    exact ⟨k,run,by simp [fields,term,eq,nums]⟩
  | Block b =>
    obtain ⟨a,get⟩ := nested b kind
    obtain ⟨k,run,eq,nums⟩ := block_key (g := g) (i := i) (a := a) ⟨e,b,read,kind,get⟩ s
    exact ⟨k,run,by simp [fields,term,eq,nums,parentage,get]⟩
  | Dot recv title site args alt => exact kind ▸ dotTerm read kind ok ready
  | Comparison first link => exact kind ▸ compareTerm read kind ok bounds edges ready
  | Boolean b =>
    obtain ⟨v,push,eq⟩ := one (if b then 2#usize else 3#usize)
    refine ⟨{blank with symbols := v},?_,by simp [fields,term,eq,blank]⟩
    cases b <;> simp at push <;> simp [admission.written.Shapes.expression,newKey,atI,kind,push]
  | Empty =>
    obtain ⟨v,push,eq⟩ := one 4#usize
    exact ⟨{blank with symbols := v},by simp [admission.written.Shapes.expression,newKey,atI,kind,push],
      by simp [fields,term,eq,blank]⟩
  | Hole =>
    obtain ⟨v,push,eq⟩ := one 7#usize
    exact ⟨{blank with symbols := v},by simp [admission.written.Shapes.expression,newKey,atI,kind,push],
      by simp [fields,term,eq,blank]⟩
  | Text m _ =>
    obtain ⟨k,tag,eq,nums⟩ := two 1#usize m
    exact ⟨k,by simp [admission.written.Shapes.expression,newKey,atI,kind,tag],by simp [fields,term,eq,nums]⟩
  | Read m =>
    obtain ⟨k,tag,eq,nums⟩ := two 5#usize m
    exact ⟨k,by simp [admission.written.Shapes.expression,newKey,atI,kind,tag],by simp [fields,term,eq,nums]⟩
  | Parameter m =>
    obtain ⟨k,tag,eq,nums⟩ := two 6#usize m
    exact ⟨k,by simp [admission.written.Shapes.expression,newKey,atI,kind,tag],by simp [fields,term,eq,nums]⟩
  | Capture r =>
    have child : Known s 1#usize r := ready (bare (.Rows r false)) (by simp [kind,termEdges])
    obtain ⟨x,yes⟩ := child
    obtain ⟨k,tag,eq,nums⟩ := two 10#usize x
    exact ⟨k,by simp [admission.written.Shapes.expression,newKey,atI,kind,rows ok.addresses yes,tag],
      fun _ mark => by simp [fields,term,eq,nums,mark _ _ _ yes]⟩
  | List r =>
    have child : Known s 1#usize r := ready (bare (.Rows r true)) (by simp [kind,termEdges])
    obtain ⟨x,yes⟩ := child
    obtain ⟨k,tag,eq,nums⟩ := two 11#usize x
    exact ⟨k,by simp [admission.written.Shapes.expression,newKey,atI,kind,rows ok.addresses yes,tag],
      fun _ mark => by simp [fields,term,eq,nums,mark _ _ _ yes]⟩
  | Call t r =>
    have one : Known s 0#usize t := ready (rowEdge t) (by simp [kind,termEdges])
    have two : Known s 1#usize r := ready (bare (.Rows r false)) (by simp [kind,termEdges])
    obtain ⟨x,yes⟩ := one
    obtain ⟨y,hit⟩ := two
    obtain ⟨k,v,tag,add,eq,nums⟩ := three 12#usize x y
    exact ⟨{k with symbols := v},by simp [admission.written.Shapes.expression,newKey,atI,kind,node ok.addresses yes,
        rows ok.addresses hit,tag,add],
      fun _ mark => by simp [fields,term,eq,nums,mark _ _ _ yes,mark _ _ _ hit]⟩
  | Select t r =>
    have one : Known s 0#usize t := ready (rowEdge t) (by simp [kind,termEdges])
    have two : Known s 1#usize r := ready (bare (.Rows r true)) (by simp [kind,termEdges])
    obtain ⟨x,yes⟩ := one
    obtain ⟨y,hit⟩ := two
    obtain ⟨k,v,tag,add,eq,nums⟩ := three 14#usize x y
    exact ⟨{k with symbols := v},by simp [admission.written.Shapes.expression,newKey,atI,kind,node ok.addresses yes,
        rows ok.addresses hit,tag,add],
      fun _ mark => by simp [fields,term,eq,nums,mark _ _ _ yes,mark _ _ _ hit]⟩
  | Spread t _ =>
    have start : Known s 0#usize t :=
      ready (rowEdge t) (by simp [kind,Ownership.children] at edges; subst paths; simp [kind,termEdges,Ownership.tagged])
    obtain ⟨x,yes⟩ := start
    obtain ⟨k,tag,eq,nums⟩ := two 15#usize x
    exact ⟨k,by simp [admission.written.Shapes.expression,newKey,atI,kind,node ok.addresses yes,
        tag],
      fun _ mark => by simp [fields,term,eq,nums,mark _ _ _ yes]⟩
  | Grace t a b =>
    have start : Known s 0#usize t :=
      ready (rowEdge t) (by simp [kind,Ownership.children] at edges; subst paths; simp [kind,termEdges,Ownership.tagged])
    obtain ⟨x,yes⟩ := start
    obtain ⟨k,r,v,tag,add,more,eq,nums⟩ := four 8#usize x a b
    exact ⟨{k with symbols := v},by simp [admission.written.Shapes.expression,newKey,atI,kind,node ok.addresses yes,
        tag,add,more],
      fun _ mark => by simp [fields,term,eq,nums,mark _ _ _ yes]⟩
  | Unary f t =>
    have start : Known s 0#usize t :=
      ready (rowEdge t) (by simp [kind,Ownership.children] at edges; subst paths; simp [kind,termEdges,Ownership.tagged])
    obtain ⟨x,yes⟩ := start
    obtain ⟨k,v,tag,add,eq,nums⟩ := three 16#usize (operator f) x
    exact ⟨{k with symbols := v},by simp [admission.written.Shapes.expression,newKey,atI,kind,node ok.addresses yes,
        lift,op,tag,add],
      fun _ mark => by simp [fields,term,eq,nums,mark _ _ _ yes]⟩
  | Binary f t u =>
    have start : Known s 0#usize t :=
      ready (rowEdge t) (by simp [kind,Ownership.children] at edges; subst paths; simp [kind,termEdges,Ownership.tagged])
    obtain ⟨x,yes⟩ := start
    have next : Known s 0#usize u :=
      ready (rowEdge u) (by simp [kind,Ownership.children] at edges; subst paths; simp [kind,termEdges,Ownership.tagged])
    obtain ⟨y,hit⟩ := next
    obtain ⟨k,r,v,tag,add,more,eq,nums⟩ := four 17#usize (operator f) x y
    exact ⟨{k with symbols := v},by simp [admission.written.Shapes.expression,newKey,atI,kind,node ok.addresses yes,
        lift,op,node ok.addresses hit,tag,add,more],
      fun _ mark => by simp [fields,term,eq,nums,mark _ _ _ yes,mark _ _ _ hit]⟩

end RustM4.Written.Keys

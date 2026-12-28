import Proofs.M4.Surface

namespace RustM4.Structural

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {i : graph.Node} {e : graph.Expression}

theorem loop {op} (get : g.nodes.val[i.val]? = some e) (term : e.term = .Unary op i)
    (q : Profile) {depth : Usize} (space : 0 < depth.val) :
    preflight.check g (.Expr i) depth q =
      .ok (.Err (.Cycle (anchored e.site none))) := by
  let site := anchored e.site none
  have cost : frames q e.term = 1 := by simp [term,frames]
  have fetch := (Admit.expr_iff _ _ _).mpr get
  have edge : preflight.edges.child g (.Expr i) 0#usize false =
      .ok (some ⟨.Expr i,none⟩) := by
    simp [preflight.edges.child,preflight.edges.expression,fetch,term,
      walk.child,walk.unary,preflight.edges.one]
  have extra : preflight.transition g (.Expr i) (.Expr i) q = .ok 0#usize := by
    cases q <;> simp [preflight.transition,fetch,edge,term,preflight.spine,preflight.composite,core.option.Option.is_some]
  obtain ⟨w,f,check,_,mode,clean,_,keys,stack,part,near,_,_,atZero,_,slot,openSlot⟩ :=
    root (q := q) (depth := depth) (.expr get) (by omega)
  obtain ⟨work,empty,step⟩ := next stack clean g
  let a := { w with work }
  let more := { f with part := preflight.Part.Expr i, next :=
    core.num.Usize.saturating_add 0#usize 1#usize }
  let path : preflight.Path := ⟨core.num.Usize.saturating_add f.path.prior 0#usize,site⟩
  have enough := room
  obtain ⟨u,put,under⟩ := Stack.push empty (.Return more 0#usize) (by simp; omega)
  obtain ⟨v,push,top⟩ := Stack.push under (.Visit (.Expr i) path) (by simp; omega)
  let t := { w with work := v }
  have schedule : preflight.Walk.next a g f = .ok t := by
    unfold more at put
    unfold path site at push
    simp [a,preflight.Walk.next,part,atZero,edge,mode,extra,lift,near,put,push,t]
  obtain ⟨u,_,go⟩ := visit (w := t) top clean g
  have states : Measured {t with work := u} (.Expr i) none := ⟨f.slot,slot,openSlot⟩
  have twice : anchored e.site path.nearest = site := by
    dsimp [path,site]
    cases e.site <;> simp [anchored]
  have charge : Charge g w.profile path.nearest (.Expr i) (frames q e.term) site := by
    rw [mode,←twice]
    exact .expr get
  have back := active_expr (w := {t with work := u}) (g := g) (path := path) keys states charge
  rw [check,step _ schedule,resume]
  have done : t.failure = none := clean
  rw [done,go _ back]
  rfl

end RustM4.Structural

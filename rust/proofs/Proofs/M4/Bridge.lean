import Proofs.M4.Inspect

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {q : Profile} {d : Diagram}
variable {p r : Part} {xs ys : List Arc}

def toll (g : graph.Graph) (q : Profile) (p target : Part) (next : List Arc) : Usize :=
  match q,target with
  | .Evaluation,.Expr n =>
    if populated g n next then
      if spine g p && !spine g target then 7#usize
      else if expansion g p && !expansion g target then 8#usize else 0#usize
    else 0#usize
  | _,_ => 0#usize

theorem toll_value (g : graph.Graph) (q : Profile) (p r : Part) (xs : List Arc) :
    (toll g q p r xs).val = bridge g q p r xs := by
  cases q <;> cases r <;> first | rfl | (simp only [toll,bridge];split_ifs <;> rfl)

private theorem composite {n : graph.Node} (dst : Inspected g q (.Expr n) ys) :
    preflight.composite g n = .ok (populated g n ys) := by
  have ordinary (es : List Arc) :
      core.option.Option.is_some es[(0#usize : Usize).val]? = !es.isEmpty := by cases es <;> rfl
  unfold Inspected at dst
  have first := child dst 0#usize
  cases dst with
  | @expr _ e atoms hit kids =>
    rw [preflight.composite,(Admit.expr_iff ..).mpr hit,bind_ok]
    cases shape : e.term <;> simp only [shape] at first
    case List rows | Capture rows =>
      simp only [shape,Ownership.children] at kids
      obtain ⟨v,read,_⟩ := Option.map_eq_some_iff.mp kids
      simp [populated,hit,shape,graph.Graph.bundle_items,fetch,read,core.slice.Slice.is_empty]
      cases v.val <;> rfl
    all_goals
      simp only [first,bind_ok,populated,hit,Option.map_some,shape,ordinary]

set_option maxHeartbeats 2600000 in
private theorem expression_fee {m n : graph.Node} {a e : graph.Expression}
    (source : g.nodes.val[m.val]? = some a) (target : g.nodes.val[n.val]? = some e)
    (operands : preflight.composite g n = .ok (populated g n ys)) :
    preflight.transition g (.Expr m) (.Expr n) .Evaluation =
      .ok (toll g .Evaluation (.Expr m) (.Expr n) ys) := by
  have left := (Admit.expr_iff _ _ _).mpr source
  have right := (Admit.expr_iff _ _ _).mpr target
  simp [preflight.transition,right,operands,left,spine_shape,toll,spine,expansion,target,source]
  split
  · cases kind : a.term
    case Spread => cases shape : e.term <;> simp [iterative,spread]
    all_goals cases hi : iterative e.term <;> simp [iterative,spread]
  rfl

theorem transition (src : Inspected g q p xs) (dst : Inspected g q r ys) :
    preflight.transition g p r q = .ok (toll g q p r ys) := by
  cases q with
  | Source | Loaded => simp [preflight.transition,toll]
  | Evaluation =>
    cases r
    case Expr n =>
      obtain ⟨e,hit,_⟩ := atExpr dst
      have right := (Admit.expr_iff _ _ _).mpr hit
      have operands := composite dst
      cases p
      case Expr m =>
        obtain ⟨a,stored,_⟩ := atExpr src
        exact expression_fee stored hit operands
      case Rows list flag =>
        cases b : populated g n ys <;> cases flag <;> cases c : iterative e.term <;>
          simp [preflight.transition,right,operands,b,spine_shape,toll,spine,expansion,hit,c]
      all_goals cases b : populated g n ys <;>
        simp [preflight.transition,right,operands,b,toll,spine,expansion]
    all_goals simp [preflight.transition,toll]

end RustM4.Structural

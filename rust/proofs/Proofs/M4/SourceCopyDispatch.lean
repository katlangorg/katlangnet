import Proofs.M4.SourceCopyChildren
import Proofs.M4.SourceCopyInner

/-! A visit skips a known node. Otherwise it places a leave task below
the visits to the expression's children, or below the single nested
body of a block if that body also needs a copy. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

variable {g : graph.Graph} {c : Copies} {xs : List materialization.copy.Task}
  {n : graph.Node} {e : graph.Expression} {es : List Ownership.Address}

inductive Visits (g : graph.Graph) (c : Copies) (xs : List materialization.copy.Task)
    (n : graph.Node) (e : graph.Expression) (es : List Ownership.Address) :
    graph.Graph → Copies → Prop where
  | hit (k) (found : Ownership.Entry c.nodes n 0#usize k)
      (step : Enqueued g c g c xs []) : Visits g c xs n e es g c
  | ordinary {h d} (absent : ¬∃ k, Ownership.Entry c.nodes n 0#usize k)
      (term : ∀ i, e.term ≠ .Block i)
      (step : Enqueued g c h d
        ((es.map fun a => materialization.copy.Task.Visit a.1).reverse ++ .Leave n :: xs) []) :
      Visits g c xs n e es h d
  | block {h d js i a} (absent : ¬∃ k, Ownership.Entry c.nodes n 0#usize k)
      (term : e.term = .Block i) (body : g.bodies.val[i.val]? = some a)
      (step : Enqueued g c h d (.Leave n :: xs) js) (sub : js.Sublist [i])
      (localBody : a.module = none → ∃ j, Ownership.Entry d.bodies i 0#usize j) :
      Visits g c xs n e es h d

theorem copy_visit (ok : CopyState g c) (work : Stack c.work xs)
    (read : g.nodes.val[n.val]? = some e)
    (children : Ownership.children g e.term = some es)
    (space : xs.length + 1 + es.length ≤ Usize.max)
    (block : ∀ i, e.term = .Block i → (∃ b, g.bodies.val[i.val]? = some b) ∧
      g.bodies.val.length < Usize.max ∧ xs.length + 2 ≤ Usize.max) :
    ∃ d h, Copies.visit c g n = .ok (d,h) ∧ Visits g c xs n e es h d := by
  obtain ⟨found,get,spec⟩ := Ownership.indexed ok.nodes n 0#usize
  cases found with
  | some k =>
    exact ⟨c,g,by simp [Copies.visit,get],.hit k ((spec k).mp rfl) (.same ok work)⟩
  | none =>
    have absent : ¬∃ k, Ownership.Entry c.nodes n 0#usize k := by
      rintro ⟨k,hit⟩
      cases (spec k).mpr hit
    by_cases nested : ∃ i, e.term = .Block i
    · obtain ⟨i,term⟩ := nested
      obtain ⟨⟨a,body⟩,room,tasks⟩ := block i term
      obtain ⟨w,push,stack⟩ := Stack.push work (.Leave n) (by omega)
      have next : CopyState g {c with work := w} :=
        ⟨⟨ok.nodes,ok.bodies,ok.unique,ok.pairs⟩,ok.small,ok.targets⟩
      obtain ⟨d,h,js,call,step,sub,covered⟩ := inner_body next stack body room
        (by simp only [List.length_cons]; omega)
      have expr : graph.Graph.expr g n = .ok e := by
        simp [graph.Graph.expr,fetch,deref_val,read]
      exact ⟨d,h,by simp [Copies.visit,get,push,expr,term,call],
        .block absent term body
          ⟨step.ok,step.frame,step.table,step.prefixBefore,step.size,step.pending,
            step.old,step.fresh⟩ sub covered⟩
    have ordinary : ∀ i, e.term ≠ .Block i := fun i h => nested ⟨i,h⟩
    obtain ⟨w,call,stack⟩ := source_copy_children get read ordinary children work space
    exact ⟨_,_,call,.ordinary absent ordinary
      ⟨⟨⟨ok.nodes,ok.bodies,ok.unique,ok.pairs⟩,ok.small,ok.targets⟩,
        rfl,rfl,List.prefix_refl _,rfl,stack,fun _ _ h => h,by simp⟩⟩

end RustM4.Clauses

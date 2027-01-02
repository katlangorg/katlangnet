import Proofs.M4.Visibility
import Proofs.M4.Coherent
import Relations.M4.Completion

/-! Resolution retains the selected table even when the program is
subsequently refused. The two possible versions of the graph (before
and after identification) need not be equal. We use the earlier one
for the survey and keep the exact observations of the later one. -/

namespace RustM4.Applied

open Aeneas.Std katlang_kernel

private theorem published {a b} (call : publish a = .ok b) :
    b.selection = a.selection ∧ b.rewrites = a.rewrites ∧
    b.facts = a.facts ∧ b.map = a.map := by
  obtain ⟨flag,read,iff⟩ := Route.decision a
  cases flag
  · rw [publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl,rfl⟩
  cases root : a.root with
  | none =>
    rw [publish,read,bind_ok,ite_eq_left rfl,root] at call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl,rfl⟩
  | some id =>
    obtain ⟨_,_,_,_,rfl,_⟩ := Route.on_root call (iff.mp rfl) root
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- All source returns, including deferred programs, cancelled passes,
diagnostic recovery and admission failures. Only the aggregate refusal
executes before the parser. The proof does not assume eligibility. -/
theorem receipt {t cap profile ops policy inputs a}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (room : ¬ Loading.Over t inputs) :
    ∃ d l first original root staged,
      parser.parse t cap profile = .ok d ∧ acquire t d profile ops policy inputs = .ok l ∧
      katlang_kernel.begin l = .ok (first,original,root) ∧
      resolve first root = .ok staged ∧ a.selection = staged.selection ∧
      a.rewrites = staged.rewrites ∧ a.facts = staged.facts ∧ a.map = staged.map ∧
      scope.build l.program l.prelude root = .ok first.scopes ∧
      first.program = l.program ∧ signature.Selection.empty = .ok first.selection ∧
      (staged.rewrites.complete = true → Reported first root staged ∧ root = l.root) := by
  rw [Route.normal room] at call
  obtain ⟨d,parse,call⟩ := returned call
  obtain ⟨l,load,call⟩ := returned call
  rw [katlang_kernel.complete] at call
  obtain ⟨b,run,pub⟩ := returned call
  obtain ⟨_,first,old,root,staged,init,res,build,empty,g,sel,rwrt,facts,map,fullRoot⟩ :=
    Access.inspected run
  obtain ⟨p,q,r,s⟩ := published pub
  refine ⟨d,l,first,old,root,staged,parse,load,init,res,p.trans sel,q.trans rwrt,
    r.trans facts,s.trans map,build,g,empty,?_⟩
  intro done
  have route := reported res (initial_selection empty) done
  refine ⟨route,?_⟩
  obtain ⟨_,_,_,trace,clear,_⟩ := route
  exact fullRoot clear trace.clean

theorem settled {t cap profile ops policy inputs a}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (room : ¬ Loading.Over t inputs) (done : a.rewrites.complete = true) :
    a.facts.settled = true ∧ a.selection.finished = true ∧
      Lifting.blocked a.selection 0#usize = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,sel,rwrt,facts,_,_,_,_,trace⟩ := receipt call room
  obtain ⟨_,_,_,reached,_⟩ := (trace (rwrt ▸ done)).1
  rw [sel,facts]
  exact ⟨reached.settled,reached.finished,reached.accepted⟩

end RustM4.Applied

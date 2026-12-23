import Proofs.Frames
import Proofs.Nesting

/-! Scheduling equations for the extracted heap stack. The relation
uses the topmost action first. The same store/reuse lemma serves the
structural walk. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel parser RustM2

def Pending (s : Stack) (xs : List Action) := Slots s.slots s.depth xs

theorem idle : Pending ⟨alloc.vec.Vec.new Action,0#usize⟩ [] := Slots.empty

variable {s : Stack} {a : Action} {as' : List Action}

theorem push (h : Pending s as') (a : Action) (space : as'.length < Usize.max) :
    ∃ r, Stack.push s a = .ok r ∧ Pending r (a::as') := by
  obtain ⟨w,store,kept⟩ := Slots.more h a space
  refine ⟨⟨w,Layout.inc s.depth⟩,?_,kept⟩
  simp only [Stack.push,lift,bind_ok]
  simp [alloc.vec.Vec.deref_mut,core.slice.Slice.get_mut,core.slice.index.Usize.get_mut]
  simp only [Slots.store,write,alloc.vec.Vec.val] at store
  cases eq : s.slots.slice.val[s.depth.val]? <;> simp only [eq] at store
  · simp [store,Layout.inc]
  · simp at store
    simp [Layout.inc,store]

theorem pop (h : Pending s (a::as')) :
    ∃ r, Stack.pop s = .ok (some a,r) ∧ Pending r as' := by
  obtain ⟨nz,get,kept⟩ := Slots.less h
  refine ⟨{s with depth := Slots.dec s.depth},?_,kept⟩
  simp [Stack.pop,nz,lift,readAt,←Slots.dec.eq_def,get]

theorem done (h : Pending s []) :
    Stack.pop s = .ok (none,s) := by
  have zero : s.depth = 0#usize := by simp [eqval,Slots.size h]
  simp only [Stack.pop,ite_eq_left zero]

theorem schedule {m : Parser} (h : Pending m.stack as') (t : expression.Step)
    (space : as'.length < Usize.max) :
    ∃ r, Parser.expression m t = .ok {m with stack := r} ∧ Pending r (.Expr t::as') := by
  obtain ⟨r,get,ok⟩ := push h (.Expr t) space
  exact ⟨r,by simp [Parser.expression,get],ok⟩

theorem body {m : Parser} (h : Pending m.stack as') (t : declarations.BodyStep)
    (space : as'.length < Usize.max) :
    ∃ r, Parser.body m t = .ok {m with stack := r} ∧ Pending r (.Body t::as') := by
  obtain ⟨r,get,ok⟩ := push h (.Body t) space
  exact ⟨r,by simp [Parser.body,get],ok⟩

end RustM3.Machine

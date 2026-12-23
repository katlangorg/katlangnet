import Proofs.Arena
import Relations.RawSyntax

/-! Single-slot grouping preserves the form of the expression,
including the exact identifier span and any existing comparison chain.
A spread is a slot that still requires a capture. -/

namespace RustM3.Arena

open Aeneas.Std katlang_kernel raw RustM2

variable {t : Tree} {b : Body} {s : Scope} {n : Node} {e : Expr}
  {id : Bundle} {v : Vec Node} {opens : List Node}

theorem declaration (h : t.bodies.val[b.val]? = some s)
    (os : Fragment.Fields t s.opens opens) :
    Tree.declares t b = .ok (!(s.declarations.val.isEmpty && opens.isEmpty)) := by
  obtain ⟨i,get,len⟩ := os.size
  cases d : s.declarations.val <;> cases o : opens <;>
    simp [Tree.declares,scope h,alloc.vec.Vec.is_empty,d,get,eqval,bne_iff_ne,len,o]

theorem undeclared (h : t.bodies.val[b.val]? = some s)
    (os : Fragment.Fields t s.opens []) (empty : s.declarations.val = []) :
    Tree.declares t b = .ok false := by simp [declaration h os,empty]

def Redundant (f : Form) := match f with
  | .Spread .. => False
  | _ => True

def named (f : Form) : Bool := match f with
  | .Resolve _ | .Grace .. => true
  | _ => false

def widened (e : Expr) (g : Span) :=
  {e with span := if named e.form then e.span else some g, written := some g}

theorem redundant (h : t.bodies.val[b.val]? = some s)
    (os : Fragment.Fields t s.opens []) (empty : s.declarations.val = [])
    (one : Fragment.Fields t s.output [n]) (item : t.nodes.val[n.val]? = some e)
    (regular : Redundant e.form) (g : Span) (room : t.nodes.val.length < Usize.max) :
    Tree.group t b g = .ok (fresh t.nodes,{t with nodes := snoc t.nodes (widened e g) room}) := by
  obtain ⟨i,size,len⟩ := one.size
  have ne : i ≠ 0#usize := by simp [len]
  simp only [Tree.group,scope h,undeclared h os empty,bind_ok,Bool.false_eq_true,ite_false,
    size,ite_eq_right ne,one.only,expr item]
  rcases e with ⟨f,loc,w,c⟩
  cases f <;> simp [Redundant] at regular <;> simp [pushExpr t _ room,widened,named]

theorem onlySpread {target : Node} {marker : Span} {u w : Option Span} {c : Usize}
    (h : t.bodies.val[b.val]? = some s)
    (os : Fragment.Fields t s.opens []) (empty : s.declarations.val = [])
    (one : Fragment.Fields t s.output [n])
    (item : t.nodes.val[n.val]? = some ⟨.Spread target marker,u,w,c⟩)
    (g : Span) :
    Tree.group t b g = Tree.emit t (.Capture s.output) (some g) 0#usize := by
  obtain ⟨i,size,len⟩ := one.size
  have ne : i ≠ 0#usize := by simp [len]
  simp [Tree.group,scope h,undeclared h os empty,size,ne,one.only,expr item]

theorem many {x y : Node} {zs : List Node} (h : t.bodies.val[b.val]? = some s)
    (os : Fragment.Fields t s.opens []) (empty : s.declarations.val = [])
    (slots : Fragment.Fields t s.output (x::y::zs)) (g : Span) :
    Tree.group t b g = Tree.emit t (.Capture s.output) (some g) 0#usize := by
  obtain ⟨i,size,len⟩ := slots.size
  have zero : i ≠ 0#usize := by simp [len]
  have one : i ≠ 1#usize := by simp [len]
  simp [Tree.group,scope h,undeclared h os empty,size,zero,Tree.only,one]

theorem noSlots (h : t.bodies.val[b.val]? = some s)
    (os : Fragment.Fields t s.opens []) (empty : s.declarations.val = [])
    (slots : Fragment.Fields t s.output []) (g : Span) :
    Tree.group t b g = Tree.emit t .Empty (some g) 0#usize := by
  simp [Tree.group,scope h,undeclared h os empty,slots.empty]

theorem block (h : t.bodies.val[b.val]? = some s)
    (os : Fragment.Fields t s.opens opens)
    (nonempty : s.declarations.val ≠ [] ∨ opens ≠ []) (g : Span) :
    Tree.group t b g = Tree.emit t (.Block b) (some g) 0#usize := by
  have either : (!(s.declarations.val.isEmpty && opens.isEmpty)) = true := by
    cases a : s.declarations.val <;> cases b : opens <;> simp_all
  simp only [Tree.group,scope h,declaration h os,either,bind_ok,ite_true]

end RustM3.Arena

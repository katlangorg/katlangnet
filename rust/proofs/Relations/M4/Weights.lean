import Relations.M4.Ownership

/-! Charges on one path. Shared subtrees contribute their full height at
each incoming edge. The visit key includes how a bundle is reached since
the evaluator incurs different transition costs on an iterative spine. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

abbrev Part := preflight.Part
abbrev Profile := preflight.Profile

def address : Part → Usize × Usize
  | .Body i => (0#usize,i)
  | .Level i => (1#usize,i)
  | .Expr i => (2#usize,i)
  | .Rows i b => (if b then 4#usize else 3#usize,i)
  | .Head i => (5#usize,i)
  | .Patterns i => (6#usize,i)

def frames (q : Profile) (term : graph.Term) : Nat :=
  match term with
  | .Capture .. | .Call .. => 2
  | .Dot _ _ _ a _ => (match q with | .Evaluation => 3 | _ => 1) + a.toList.length
  | .Spread .. => match q with | .Evaluation => 0 | _ => 1
  | _ => 1

def branch : List graph.Pattern → Nat
  | [p] => match p.kind with | .List .. | .Sequence .. => 1 | _ => 0
  | _ => 1

def anchored (site parent : Option graph.Site) : Option graph.Site :=
  match site with
  | some s => if s.unit.val = 0 then some s else parent
  | none => parent

inductive Charge (g : graph.Graph) (q : Profile) (base : Option graph.Site) :
    Part → Nat → Option graph.Site → Prop where
  | body {i} : Charge g q base (.Body i) 1 base
  | level {i} : Charge g q base (.Level i) 1 base
  | rows {i b} : Charge g q base (.Rows i b) 0 base
  | expr {i : graph.Node} {e} : g.nodes.val[i.val]? = some e →
    Charge g q base (.Expr i) (frames q e.term) (anchored e.site base)
  | head {i : graph.Patterns} {v} : g.patterns.val[i.val]? = some v →
    Charge g q base (.Head i) (branch v.val) base
  | patterns {i : graph.Patterns} {v} : g.patterns.val[i.val]? = some v →
    Charge g q base (.Patterns i) (min v.val.length 1) base

def At (w : preflight.Walk) (p : Part) (id : Usize) : Prop :=
  Ownership.Entry w.slots (address p).1 (address p).2 id

def Measured (w : preflight.Walk) (p : Part) (v : Option Usize) : Prop :=
  ∃ slot, At w p slot ∧ w.heights.val[slot.val]? = some v

structure Consistent (w : preflight.Walk) : Prop where
  length : w.slots.entries.val.length = w.heights.val.length
  bounds : ∀ i j k, Ownership.Entry w.slots i j k → k.val < w.heights.val.length
  distinct : ∀ i j u v k, Ownership.Entry w.slots i j k → Ownership.Entry w.slots u v k →
    i = u ∧ j = v

def fits (w : preflight.Walk) (p : preflight.Path) (h : Nat) :=
  p.prior.val + h ≤ w.limit.val

end RustM4.Structural

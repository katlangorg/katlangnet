import Relations.M4.Cardinality
import Relations.M4.Marked
import Relations.M4.Ownership

/-! An undecided guard still matters at a currently inactive edge
unless the target is fixed and accepts zero arguments. A waiting dependency matters only at an active edge to another
component. In particular a stale waiting bit of a peer cannot make a
cycle wait for itself. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel

abbrev Groups := signature.components.Partition
abbrev Home := Key → Option Usize

def Located (p : Groups) (atKey : Home) : Prop :=
  ∀ k, Ownership.Exact p.owners k 0#usize (atKey k)

def enabled (classes : List Bool) (r : signature.Read) : Bool :=
  match r.guard with
  | none => true
  | some k => classes[k.val]? == some true

/-- Only references outside the candidate domain have a fixed
signature. A missing lower answer cannot be discarded. -/
def relevant (g : graph.Graph) (s : Reading) (atKey : Home) : signature.Target → Bool
  | .External p =>
    match g.patterns.val[p.val]? with
    | some ps => Cardinality.required ps.val
    | none => true
  | .Equation k =>
    match atKey k, s.cells.val[k.val]? with
    | none, some (some a) => a.requires
    | _, _ => true

def allocated (g : graph.Graph) : signature.Target → Prop
  | .External p => ∃ ps, g.patterns.val[p.val]? = some ps
  | .Equation _ => True

def ExternalLists (g : graph.Graph) (sys : signature.System) : Prop :=
  ∀ e ∈ sys.equations.val, ∀ r ∈ e.reads.val, allocated g r.target

def awaits (g : graph.Graph) (s : Reading) (atKey : Home) (i : Usize) (r : signature.Read) : Bool :=
  (r.guard.any (fun k => s.unassigned.val[k.val]? == some true) && relevant g s atKey r.target) ||
    (enabled s.classes.val r &&
      match r.target with
      | .External _ => false
      | .Equation k => atKey k != some i && s.waiting.val[k.val]? == some true)

def delayed (g : graph.Graph) (s : Reading) (sys : signature.System) (atKey : Home) (i : Usize) (k : Key) :=
  sys.equations.val[k.val]?.any fun e => e.reads.val.any (awaits g s atKey i)

def selfEdge (c : List Bool) (k : Key) (r : signature.Read) : Bool :=
  enabled c r && match r.target with
    | .Equation t => t == k
    | .External _ => false

def cyclic (sys : signature.System) (c : List Bool) : List Key → Bool
  | [k] => sys.equations.val[k.val]?.any fun e => e.reads.val.any (selfEdge c k)
  | _ => true

def localKeys (sys : signature.System) (ks : List Key) : Prop :=
  ∀ k ∈ ks, k.val < sys.equations.val.length

structure Waiting (s t : Reading) (ks : List Key) (b : Bool) : Prop where
  reads : t = {s with waiting := t.waiting, consulted := t.consulted}
  length : t.waiting.val.length = s.waiting.val.length
  marked : ∀ k ∈ ks, t.waiting.val[k.val]? = some b
  stable : ∀ k : Key, k ∉ ks → t.waiting.val[k.val]? = s.waiting.val[k.val]?

end RustM4.Support

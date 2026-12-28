import Relations.M4.Patterns

/-! Rules of one parameter list or clause head. A graph can store a
group once and use it in several places. These rules speak of the written
forest, in which every place counts. They say nothing about how often a
traversal opens a shared group. -/

namespace RustM4.HeadRules

open Aeneas.Std katlang_kernel

/-- One pattern in written order. `outer` marks an argument position and
`level` is the content of the group that the pattern opens. -/
structure Item where
  outer : Bool
  pattern : graph.Pattern
  level : List graph.Pattern

inductive Unfold (g : graph.Graph) : Bool → List graph.Pattern → List Item → Prop where
  | nil {o} : Unfold g o [] []
  | cons {o p ps inner below rest} : Patterns.Contents g (Patterns.child p) inner →
      Unfold g false inner below → Unfold g o ps rest →
      Unfold g o (p::ps) (⟨o,p,inner⟩::(below ++ rest))

def capture (p : graph.Pattern) : Option graph.Capture :=
  match p.kind with
  | .Bind b => some b
  | _ => none

def collects : graph.Mode → Bool
  | .Collecting => true
  | _ => false

def refers : graph.Mode → Bool
  | .Meta => true
  | _ => false

def gathers (p : graph.Pattern) : Bool := (capture p).any fun b => collects b.mode

def literal (p : graph.Pattern) : Bool :=
  match p.kind with
  | .Number _ | .Text _ | .Boolean _ => true
  | _ => false

def packed (p : graph.Pattern) : Bool :=
  match p.kind with
  | .Unpack _ => true
  | _ => false

def sequence (p : graph.Pattern) : Bool :=
  match p.kind with
  | .Sequence _ => true
  | _ => false

/-- A level with exactly one item, which collects nothing. -/
def single : List graph.Pattern → Bool
  | [q] => !gathers q
  | _ => false

def lone (x : Item) : Bool := sequence x.pattern && single x.level

def bound (x : Item) : Bool := (capture x.pattern).isSome

/-- The first two collecting captures that stand side by side. -/
def pair (ps : List graph.Pattern) : Option (graph.Name × graph.Name) :=
  match (ps.filterMap capture).filter (fun b => collects b.mode) with
  | a :: b :: _ => some (a.name,b.name)
  | _ => none

def captures (xs : List Item) : List graph.Capture := xs.filterMap fun x => capture x.pattern

/-- The first written capture of a name. -/
def earliest (bs : List graph.Capture) (n : graph.Name) : Option graph.Capture :=
  bs.find? fun a => decide (a.name = n)

/-- The name was written before, and either that first capture or the new
one satisfies the test. -/
def fires (test : graph.Mode → Bool) (prior : List graph.Capture) (b : graph.Capture) : Bool :=
  (earliest prior b.name).any fun a => test a.mode || test b.mode

/-- The first capture that fires. -/
def clash (test : graph.Mode → Bool) : List graph.Capture → List graph.Capture → Option graph.Name
  | _, [] => none
  | prior, b::bs => if fires test prior b then some b.name else clash test (prior ++ [b]) bs

/-- A name is written twice, and one of its captures satisfies the test. -/
def Repeats (test : graph.Mode → Bool) (bs : List graph.Capture) : Prop :=
  ∃ n, 2 ≤ (bs.filter fun b => decide (b.name = n)).length ∧
    ∃ b ∈ bs, b.name = n ∧ test b.mode = true

/-- The first level in written order with two collectors. -/
def crowded (ps : List graph.Pattern) (xs : List Item) : Option signature.Violation :=
  ((ps :: xs.map (·.level)).findSome? pair).map fun x => .Multiple x.1 x.2

/-- The first violation by priority: a sequence pattern with one item,
two collectors on one level, then a repeated name with a collector. -/
def violation (ps : List graph.Pattern) (xs : List Item) : Option signature.Violation :=
  if xs.any lone then some .Singleton
  else (crowded ps xs).or ((clash collects [] (captures xs)).map .Repeated)

/-- `meta` belongs on a name written once, in an argument position. -/
def misplaced (xs : List Item) : Bool :=
  (xs.any fun x => !x.outer && (capture x.pattern).any fun b => refers b.mode) ||
    (clash refers [] (captures xs)).isSome

structure Report (ps : List graph.Pattern) (xs : List Item)
    (r : signature.shapes.Inspection) : Prop where
  rule : r.rule = violation ps xs
  singleton : r.singleton = (xs.find? lone).bind (·.pattern.written)
  first : r.first = (xs.find? bound).bind (·.pattern.written)
  binds : r.binds = xs.any bound
  direct : r.direct = xs.any fun x => x.outer && gathers x.pattern
  refers : r.«meta» = xs.any fun x => (capture x.pattern).any fun b => refers b.mode
  misplaced : r.invalid_meta = misplaced xs
  literal : r.literal = xs.any fun x => literal x.pattern
  packed : r.unpack = xs.any fun x => packed x.pattern

end RustM4.HeadRules

import Proofs.M4.GrowTable
import Proofs.M4.CloseTable
import Proofs.M4.ReturnEdge

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

abbrev Jobs := List preflight.Step
abbrev Frame := preflight.Frame
abbrev Path := preflight.Path

structure Inspection where
  graph : graph.Graph
  profile : Profile
  parts : Diagram
  limit : Usize
  bound : limit.val < Usize.max
  valid : Layout graph profile parts

def Allows (c : Inspection) (p : Part) (prior : Nat) :=
  ∃ h, Below c.parts p h ∧ prior + h ≤ c.limit.val

structure Valid (c : Inspection) (w : Walk) (path : Trail) : Prop where
  memo : Memo c.parts w path
  mode : w.profile = c.profile
  cap : w.limit = c.limit
  clean : w.failure = none

structure Extends (w t : Walk) : Prop where
  length : w.heights.val.length ≤ t.heights.val.length
  slots : ∀ p i, At w p i → At t p i

structure Vertex (c : Inspection) (w : Walk) (path : Trail) (xs : Jobs)
    (p : Part) (cost : Path) : Prop where
  valid : Valid c w path
  atNode : p ∈ c.parts.nodes
  below : ∀ r ∈ path, Descends c.parts r p
  stack : Stack w.work (.Visit p cost :: xs)
  width : xs.length ≤ w.heights.val.length

structure Inspecting (c : Inspection) (w : Walk) (path : Trail) (xs : Jobs)
    (f : Frame) (prior : Nat) : Prop where
  valid : Valid c w (f.part :: path)
  atNode : f.part ∈ c.parts.nodes
  below : ∀ r ∈ path, Descends c.parts r f.part
  fresh : f.part ∉ path
  slot : At w f.part f.slot
  stack : Stack w.work (.More f :: xs)
  width : xs.length < w.heights.val.length
  weight : f.weight.val = c.parts.weight f.part
  total : f.path.prior.val = prior + f.weight.val
  paid : f.path.prior.val + f.longest.val ≤ c.limit.val
  least : ∀ h, Below c.parts f.part h → f.weight.val + f.longest.val ≤ h
  checked : ∀ e ∈ (c.parts.edges f.part).take f.next.val,
    c.parts.extra f.part e.part ≤ f.longest.val ∧
    Below c.parts e.part (f.longest.val - c.parts.extra f.part e.part)

def Trace (c : Inspection) (w : Walk) (path : Trail) (p : Part) (prior : Nat)
    (near : Place) (rest : Option (List Arc)) (result : TraceEnd) :=
  Traversal c.graph c.profile c.parts c.limit path p prior near rest (reached w) result

def pending (c : Inspection) (f : Frame) :=
  some ((c.parts.edges f.part).drop f.next.val)

def Finished (c : Inspection) (w : Walk) (path : Trail) (xs : Jobs) (p : Part) (prior : Nat)
    (near : Place) (rest : Option (List Arc)) :=
  (∃ err, run w c.graph = .ok (.Err err) ∧ ¬Allows c p prior ∧
    Trace c w path p prior near rest (.blocked err)) ∨
    ∃ t, run w c.graph = run t c.graph ∧ Stack t.work xs ∧ Valid c t path ∧
      Extends w t ∧ ExactHeight c.parts p t.height.val ∧ prior + t.height.val ≤ c.limit.val ∧
        Trace c w path p prior near rest (.returned (reached t))

end RustM4.Structural

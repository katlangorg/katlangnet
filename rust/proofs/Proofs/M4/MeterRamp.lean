import Proofs.M4.MeterEmit

/-! The reverse of the recorded open path has a strictly increasing
chain depth. Rebuilding the path from the inside consumes one level
per appended expression. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Blocks (Growth)

inductive Ramp (a : raw.Tree) : List raw.Node → Nat → Prop
  | start {d} : Ramp a [] d
  | link {path d} {n : raw.Node} {e k} (next : Ramp a path d)
      (read : a.nodes.val[n.val]? = some e) (low : k < e.chain.val)
      (limit : e.chain.val ≤ 256) (room : e.chain.val ≤ d) : Ramp a (n :: path) k

variable {path : List raw.Node}

theorem Ramp.bound (steps : Ramp a path k) :
    path = [] ∨ path.length + k ≤ 256 := by
  induction steps with
  | start => exact .inl rfl
  | link _ _ _ _ _ ih =>
    right
    rw [List.length_cons]
    rcases ih with empty | limit
    · rw [empty,List.length_nil];omega
    omega

theorem Ramp.grow (steps : Ramp a path k) (move : Growth a b) : Ramp b path k := by
  induction steps with
  | start => exact .start
  | link _ read low lim room ih => exact .link ih (move.nodes _ _ read) low lim room

def Under (a : raw.Tree) (n : raw.Node) (d : Nat) :=
  ∃ e, a.nodes.val[n.val]? = some e ∧ e.chain.val ≤ d

theorem Under.upper (h : Under a n k) {e} (get : raw.Tree.expr a n = .ok e) :
    e.chain.val ≤ k := by
  obtain ⟨_,read,le⟩ := h
  cases Option.some.inj (read.symm.trans (Blocks.read_node get))
  exact le

theorem first {e} (call : raw.Tree.expr a n = .ok e) : Under a n e.chain.val :=
  ⟨e,Blocks.read_node call,le_rfl⟩

theorem Ramp.price (steps : Ramp a path k) : path.length ≤ 256 := by
  rcases steps.bound with empty | le
  · simp [empty]
  omega

theorem finish {e} (steps : Ramp a (n :: path) k)
    (get : raw.Tree.expr a n = .ok e) :
    ∃ d, Ramp a path d ∧ k < e.chain.val ∧ e.chain.val ≤ 256 ∧ e.chain.val ≤ d := by
  cases steps with
  | link rest read low lim room =>
    cases Option.some.inj (read.symm.trans (Blocks.read_node get))
    exact ⟨_,rest,low,lim,room⟩

end RustM4.ParserRoom.Meter

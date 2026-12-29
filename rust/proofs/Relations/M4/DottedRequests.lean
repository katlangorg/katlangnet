import Relations.M4.Caller
import Relations.M4.SubmissionSpace
import Relations.Encoding

/-! Host request families built from dotted alias heads. Numeric ordinals
describe the caller's handles independently of the builder and meter. -/

namespace RustM4.Host.Input.Dotted

open Aeneas.Std katlang_kernel

inductive Write where
  | word (text : String)
  | literal
  | read (key : Nat)
  | dot (receiver fallback : Nat)
  | rows
  | user (identity output : Nat) (members : List (Nat × Nat))
  | alias (identity target : Nat)
  | block (root : Nat)

def row (x : Nat × Nat) (d : host.Declaration) : Prop :=
  d.name.val = x.1 ∧ d.value.val = x.2 ∧ d.public = true ∧ d.access = .Exported ∧ d.span = none

def scopeOf (a : host.Algorithm) (i : Nat) (xs : List (Nat × Nat)) : Prop :=
  a.identity.val = i ∧ a.scope.parent = none ∧ a.scope.opens.val = 0 ∧
  List.Forall₂ row xs a.scope.declarations.val

def matchesWrite : Write → Request → Prop
  | .word s, .word text => text.val = RustM2.Encoding.units s
  | .literal, .expression (.Boolean true) none => True
  | .read i, .expression (.Read key) none => key.val = i
  | .dot r f, .expression (.Dot i m j none) none => i.val = r ∧ m.val = 0 ∧ j.val = f
  | .rows, .rows items => items.val = [0#usize]
  | .user i out xs, .algorithm a =>
      scopeOf a i xs ∧ ∃ k : graph.Rows, k.val = out ∧ a.body = .User 0#usize true k
  | .alias i target, .algorithm a =>
      scopeOf a i [] ∧ ∃ n : graph.Node, n.val = target ∧ a.body = .Alias n true
  | .block root, .expression (.Block id) none => id.val = root
  | _, _ => False

def heads (i : Nat) : List Write :=
  [.word ("X" ++ toString i), .read (4 + 2*i), .read 0, .dot (2 + 3*i) (3 + 3*i),
    .word ("A" ++ toString i), .alias (3 + i) (4 + 3*i)]

def requests (count depth uses : Nat) (block : Bool) : List Write :=
  let ids := List.range count
  let levels := depth - 1
  let inner := ids.map (fun i => (5 + 2*i, 2 + i)) ++ (if depth = 0 then [] else [(1,0)])
  let child := 2 + count + levels
  let names := List.range uses
  let outer := [(1,0),(2,1)] ++ names.map (fun i => (Nat.add (4 + 2*count) i,child))
  [.word "M",.word "Z",.word "Q",.word "Inside",.literal,.rows,.user 1 1 [],.read 1,.alias 2 1] ++
    ids.flatMap heads ++ [.user (3 + count) 0 inner] ++
    (List.range levels).map (fun i => .user (Nat.add (4 + count) i) 0 [(1,0),(3,Nat.add (2 + count) i)]) ++
    names.map (fun i => .word ("H" ++ toString i)) ++
    [.user (child + 2) 0 outer] ++ (if block then [.block (child + 1)] else [])

def entry (count depth : Nat) (block : Bool) (e : host.Entry) : Prop :=
  match e with
  | .Expression i => block = true ∧ i.val = 2 + 3*count
  | .Algorithm i => block = false ∧ i.val = Nat.add (3 + count) (depth - 1)

end RustM4.Host.Input.Dotted

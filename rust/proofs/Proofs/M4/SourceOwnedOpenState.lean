import Proofs.M4.AssignmentWalk
import Proofs.M4.BlockAdopt
import Proofs.M4.PlacementCalls
import Proofs.M4.SourceBundlePlace

/-! A waiting frame can fill a list that no scope and no expression uses
yet. Such a list stays apart from both lists of every scope and is no
operand of a stored expression. The open list of a scope is never an
operand either. The rows of a scope can become one, when its delimiter
closes. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {a b : raw.Tree} {s u : katlang_kernel.parser.Stack} {x : Action} {xs : List Action}
  {i j : raw.Bundle} {d : raw.Body} {ks gs js : List raw.Bundle} {ds : List raw.Body}

/-! ## Lists -/

/-- The lists that the waiting frames still fill, newest frame first. -/
def buffers (xs : List Action) : List raw.Bundle := xs.filterMap buffer

theorem buffers_cons : buffers (x :: xs) = (buffer x).toList ++ buffers xs := by
  cases eq : buffer x <;> simp [buffers,eq]

def openLists (a : raw.Tree) : List raw.Bundle := a.bodies.val.map (·.opens)

def outputLists (a : raw.Tree) : List raw.Bundle := a.bodies.val.map (·.output)

/-- The list is an operand of a stored expression, or `gs` lets the next one take it. -/
def Taken (a : raw.Tree) (gs : List raw.Bundle) (i : raw.Bundle) : Prop :=
  i ∈ gs ∨ ∃ e ∈ a.nodes.val, operand e.form = some i

/-- The lists `ks` and the two lists of every scope are all different.
No expression takes one of `ks` or an open list. -/
structure Owned (a : raw.Tree) (ks gs : List raw.Bundle) : Prop where
  once : (ks ++ openLists a ++ outputLists a).Nodup
  idle : ∀ i ∈ ks ++ openLists a, ¬Taken a gs i
  known : ∀ i, i ∈ ks ++ openLists a ++ outputLists a ∨ Taken a gs i →
    i.val < a.bundles.val.length

namespace Owned

theorem perm (h : Owned a ks gs) (same : ks.Perm js) : Owned a js gs :=
  ⟨((same.append_right _).append_right _).nodup_iff.mp h.once,
    fun i mem => h.idle i ((same.append_right _).mem_iff.mpr mem),
    fun i use => h.known i (use.imp_left ((same.append_right _).append_right _).mem_iff.mpr)⟩

theorem drop (h : Owned a (i :: ks) gs) : Owned a ks gs :=
  ⟨(List.nodup_cons.mp h.once).2,fun j mem => h.idle j (List.mem_cons_of_mem _ mem),
    fun j use => h.known j (use.imp_left (List.mem_cons_of_mem _ ·))⟩

theorem rest : ∀ {js}, Owned a (js ++ ks) gs → Owned a ks gs
  | [],h => h
  | _ :: _,h => rest h.drop

theorem less (h : Owned a ks (i :: gs)) : Owned a ks gs :=
  ⟨h.once,fun j mem use => h.idle j mem (use.imp_left (List.mem_cons_of_mem _ ·)),
    fun j use => h.known j (use.imp_right (·.imp_left (List.mem_cons_of_mem _ ·)))⟩

/-- A list in hand is given up and can become an operand. -/
theorem spend (h : Owned a (i :: ks) gs) : Owned a ks (i :: gs) := by
  refine ⟨h.drop.once,fun j mem use => ?_,fun j use => ?_⟩
  · rcases use with use | use
    · rcases List.mem_cons.mp use with rfl | old
      · exact (List.nodup_cons.mp h.once).1 (List.mem_append_left _ mem)
      exact h.drop.idle j mem (.inl old)
    exact h.drop.idle j mem (.inr use)
  rcases use with mem | use | use
  · exact h.drop.known j (.inl mem)
  · rcases List.mem_cons.mp use with rfl | old
    · exact h.known _ (.inl List.mem_cons_self)
    exact h.drop.known j (.inr (.inl old))
  exact h.drop.known j (.inr (.inr use))

/-- The rows of a stored scope can become an operand. -/
theorem output {v : raw.Scope} (h : Owned a ks gs) (mem : v ∈ a.bodies.val) :
    Owned a ks (v.output :: gs) := by
  have here : v.output ∈ outputLists a := List.mem_map_of_mem mem
  refine ⟨h.once,fun j own use => ?_,fun j use => ?_⟩
  · rcases use with use | use
    · rcases List.mem_cons.mp use with rfl | old
      · exact (List.nodup_append.mp h.once).2.2 _ own _ here rfl
      exact h.idle j own (.inl old)
    exact h.idle j own (.inr use)
  rcases use with own | use | use
  · exact h.known j (.inl own)
  · rcases List.mem_cons.mp use with rfl | old
    · exact h.known _ (.inl (List.mem_append_right _ here))
    exact h.known j (.inr (.inl old))
  exact h.known j (.inr (.inr use))

/-! ## Edits -/

/-- Other tables and the items of a list can change freely. -/
theorem edit (h : Owned a ks gs) (nodes : b.nodes = a.nodes) (opens : openLists b = openLists a)
    (outputs : outputLists b = outputLists a)
    (size : a.bundles.val.length ≤ b.bundles.val.length) : Owned b ks gs := by
  have taken (j) (use : Taken b gs j) : Taken a gs j := by
    rw [Taken,nodes] at use
    exact use
  refine ⟨by rw [opens,outputs]; exact h.once,fun j mem use => ?_,fun j use => ?_⟩
  · rw [opens] at mem
    exact h.idle j mem (taken j use)
  rw [opens,outputs] at use
  exact (h.known j (use.imp_right (taken j))).trans_le size

/-- A new list is known to nobody. -/
theorem bundle (h : Owned a ks gs) (call : raw.Tree.bundle a = .ok (i,b)) :
    Owned b (i :: ks) gs := by
  rw [raw.Tree.bundle] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have size : v.val.length = a.bundles.val.length + 1 := by simp [Host.pushedAny push]
  have new (j : raw.Bundle) (use : j ∈ ks ++ openLists a ++ outputLists a ∨ Taken a gs j) :
      j ≠ alloc.vec.Vec.len a.bundles := by
    rintro rfl
    exact absurd (h.known _ use) (by simp)
  refine ⟨List.nodup_cons.mpr ⟨fun mem => new _ (.inl mem) rfl,h.once⟩,fun j mem use => ?_,?_⟩
  · rcases List.mem_cons.mp mem with rfl | old
    · exact new _ (.inr use) rfl
    exact h.idle j old use
  rintro j (mem | use)
  · rcases List.mem_cons.mp mem with rfl | old
    · change (alloc.vec.Vec.len a.bundles).val < v.val.length
      simp [size]
    exact (h.known j (.inl old)).trans (by change _ < v.val.length; omega)
  exact (h.known j (.inr use)).trans (by change _ < v.val.length; omega)

/-- The rows in hand move into a new scope, beside a new open list. -/
theorem body {block} (h : Owned a (i :: ks) gs) (call : raw.Tree.body a i block = .ok (d,b)) :
    Owned b ks gs := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨j,t⟩,make,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have own := h.bundle make
  have opens : openLists {t with bodies := v} = openLists t ++ [j] := by
    simp [openLists,Host.pushedAny push]
  have outputs : outputLists {t with bodies := v} = outputLists t ++ [i] := by
    simp [outputLists,Host.pushedAny push]
  have same : (ks ++ (openLists t ++ [j]) ++ (outputLists t ++ [i])).Perm
      (j :: i :: ks ++ openLists t ++ outputLists t) := by
    refine List.perm_iff_count.mpr fun k => ?_
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have part (k) (mem : k ∈ ks ++ (openLists t ++ [j])) : k ∈ j :: i :: ks ++ openLists t := by
    simp only [List.mem_append,List.mem_cons] at mem ⊢
    tauto
  refine ⟨?_,fun k mem use => ?_,fun k use => ?_⟩
  · rw [opens,outputs]
    exact same.nodup_iff.mpr own.once
  · rw [opens] at mem
    exact own.idle k (part k mem) use
  rw [opens,outputs] at use
  exact own.known k (use.imp_left same.mem_iff.mp)

/-- An expression refers only to a list that is free to be taken. -/
theorem expr {e n} (h : Owned a ks gs) (call : raw.Tree.push_expr a e = .ok (n,b))
    (fine : ∀ i, operand e.form = some i → Taken a gs i) : Owned b ks gs := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have old (j) (use : Taken {a with nodes := v} gs j) : Taken a gs j := by
    rcases use with use | ⟨y,mem,form⟩
    · exact .inl use
    change y ∈ v.val at mem
    rw [Host.pushedAny push] at mem
    rcases List.mem_append.mp mem with here | last
    · exact .inr ⟨y,here,form⟩
    cases List.mem_singleton.mp last
    exact fine j form
  exact ⟨h.once,fun j mem use => h.idle j mem (old j use),
    fun j use => h.known j (use.imp_right (old j))⟩

end Owned

/-! ## Frames -/

/-- The scope that a waiting frame continues or writes to. -/
def scope : Action → Option raw.Body
  | .Body (.Scope v) => some v.body
  | .Body (.Property i _ _ _ _) => some i
  | .Body (.Assignment v) => some v.scope.body
  | .Body (.Target o) | .Body (.More o) => some o.scope.body
  | _ => none

/-- The scope is the root, or a frame below closes its delimiter. -/
def Backs (xs : List Action) (d : raw.Body) : Prop :=
  d = 0#usize ∨ ∃ how start, Action.Expr (.Body how d start) ∈ xs

/-- The scope of each frame is still supported by the frames below it. -/
def Backed : List Action → Prop
  | [] => True
  | x :: xs => (∀ d, scope x = some d → Backs xs d) ∧ Backed xs

theorem Backs.push (h : Backs xs d) : Backs (x :: xs) d :=
  h.imp_right fun ⟨how,start,mem⟩ => ⟨how,start,List.mem_cons_of_mem _ mem⟩

/-- Between two calls the parser has the lists `ks` in hand, may use `gs` as
operands and stands inside the scopes `ds`. -/
def Held (ds : List raw.Body) (gs : List raw.Bundle) (a : raw.Tree)
    (s : katlang_kernel.parser.Stack) (ks : List raw.Bundle) : Prop :=
  ∃ xs, Machine.Pending s xs ∧ Owned a (ks ++ buffers xs) gs ∧ Backed xs ∧ ∀ d ∈ ds, Backs xs d

theorem Held.tree {hs} (h : Held ds gs a s ks)
    (step : ∀ js, Owned a (ks ++ js) gs → Owned b (hs ++ js) gs) : Held ds gs b s hs := by
  obtain ⟨xs,stack,own,rest⟩ := h
  exact ⟨xs,stack,step _ own,rest⟩

/-- A frame takes over the list that it will fill. -/
theorem Held.push (h : Held ds gs a s (js ++ ks))
    (call : katlang_kernel.parser.Stack.push s x = .ok u) (own : (buffer x).toList = js)
    (fits : ∀ d, scope x = some d → d ∈ ds) : Held ds gs a u ks := by
  obtain ⟨xs,stack,old,back,inside⟩ := h
  refine ⟨x :: xs,ParserRoom.Targets.pushed stack call,old.perm ?_,
    ⟨fun d eq => inside d (fits d eq),back⟩,fun d mem => (inside d mem).push⟩
  rw [buffers_cons,own,List.append_assoc,←List.append_assoc ks]
  exact (List.append_assoc js ks _ ▸ List.perm_append_comm.append_right _)

/-- The frame that closes a delimiter supports the scope inside it. -/
theorem Held.enter {how start} (h : Held ds gs a s ks)
    (call : katlang_kernel.parser.Stack.push s (.Expr (.Body how d start)) = .ok u) :
    Held (d :: ds) gs a u ks := by
  obtain ⟨xs,stack,old,back,inside⟩ := h
  refine ⟨_,ParserRoom.Targets.pushed stack call,old,⟨nofun,back⟩,?_⟩
  exact List.forall_mem_cons.mpr
    ⟨.inr ⟨how,start,List.mem_cons_self⟩,fun e mem => (inside e mem).push⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen

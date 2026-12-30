import Proofs.M4.ParserEntries
import Proofs.M4.AssignmentWalk

/-! Address facts for expression operands, including rows and
comparisons kept after an error. Replacing a name or dropping a
diagnostic cannot justify ignoring an allocated expression. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

def Inside (a : raw.Tree) (n : raw.Node) := n.val < a.nodes.val.length

def Children (a : raw.Tree) : raw.Form → Prop
  | .Grace n _ | .Call n _ | .Select n _ | .Spread n _ | .Unary _ n | .Comparison n _ =>
    Inside a n
  | .Binary _ i j | .Dot i _ _ j => Inside a i ∧ Inside a j
  | _ => True

structure Safe (a : raw.Tree) : Prop where
  nodes : ∀ e ∈ a.nodes.val, Children a e.form
  rows : ∀ vs ∈ a.bundles.val, ∀ n ∈ vs.val, Inside a n
  links : ∀ vs ∈ a.links.val, ∀ l ∈ vs.val, Inside a l.operand
  grace : ∀ (i : Nat) (e : raw.Expr), a.nodes.val[i]? = some e → ∀ (n : raw.Node) side, e.form = .Grace n side → n.val < i

structure Change (a b : raw.Tree) : Prop where
  grows : a.nodes.val.length ≤ b.nodes.val.length
  safe : Safe a → Safe b

theorem Change.same (nodes : b.nodes = a.nodes) (rows : b.bundles = a.bundles)
    (links : b.links = a.links) : Change a b := by
  refine ⟨by rw [nodes],fun ok => ⟨?_,?_,?_,?_⟩⟩
  · intro e mem
    have old := ok.nodes e (by rwa [nodes] at mem)
    generalize e.form = f at old ⊢
    cases f <;> simp only [Children,Inside,nodes] at old ⊢ <;> exact old
  · simpa only [Inside,nodes,rows] using ok.rows
  · simpa only [Inside,nodes,links] using ok.links
  simpa only [nodes] using ok.grace

theorem Change.refl (a) : Change a a := ⟨le_rfl,fun ok => ok⟩

theorem Change.trans (ab : Change a b) (bc : Change b c) : Change a c :=
  ⟨ab.grows.trans bc.grows,bc.safe ∘ ab.safe⟩

theorem Inside.later (h : Inside a n) (le : a.nodes.val.length ≤ b.nodes.val.length) :
    Inside b n := Nat.lt_of_lt_of_le h le

theorem Children.later {f} (h : Children a f) (le : a.nodes.val.length ≤ b.nodes.val.length) :
    Children b f := by
  cases f <;> simp only [Children] at h ⊢ <;>
    first | exact h.later le | exact ⟨h.1.later le,h.2.later le⟩

theorem read {e} (get : raw.Tree.expr a n = .ok e) :
    Inside a n ∧ (Safe a → Children a e.form) := by
  simp only [raw.Tree.expr,fetch,deref_val,bind_ok] at get
  cases hit : a.nodes.val[n.val]? with
  | none => simp [hit] at get
  | some value =>
    rw [hit] at get
    cases Result.ok_injective get
    exact ⟨(List.getElem?_eq_some_iff.mp hit).choose,fun h => h.nodes _ (List.mem_of_getElem? hit)⟩

theorem item {i} (h : Safe a) (get : raw.Tree.item a out i = .ok (some n)) : Inside a n := by
  simp only [raw.Tree.item,fetch,deref_val,bind_ok] at get
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at get
  | some vs =>
    rw [hit] at get
    dsimp only at get
    cases atId : vs.val[i.val]? with
    | none => simp [atId] at get
    | some m =>
      rw [atId] at get
      cases Result.ok_injective get
      exact h.rows _ (List.mem_of_getElem? hit) _ (List.mem_of_getElem? atId)

theorem pushed {e} (call : raw.Tree.push_expr a e = .ok (n,b))
    (ok : Safe a → Children a e.form) : Change a b ∧ Inside b n := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have longer : a.nodes.val.length ≤ v.val.length := by simp [Host.pushedAny push]
  refine ⟨⟨longer,fun safe => ⟨?_,?_,?_,?_⟩⟩,by simp [Inside,Host.pushedAny push]⟩
  · intro y mem
    change y ∈ v.val at mem
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
    apply Children.later _ longer
    rcases mem with prev|rfl
    · exact safe.nodes y prev
    exact ok safe
  · exact fun _ h _ m => (safe.rows _ h _ m).later longer
  · exact fun _ h _ m => (safe.links _ h _ m).later longer
  intro i expr atI k side isGrace
  change v.val[i]? = some expr at atI
  rw [Host.pushedAny push] at atI
  by_cases lt : i < a.nodes.val.length
  · rw [List.getElem?_append_left lt] at atI
    exact safe.grace _ _ atI k side isGrace
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at atI
  have same := List.mem_singleton.mp (List.mem_of_getElem? atI)
  subst expr
  have bound := ok safe
  rw [isGrace] at bound
  exact Nat.lt_of_lt_of_le bound (Nat.le_of_not_gt lt)

theorem emitted {f pos k} (call : raw.Tree.emit a f pos k = .ok (n,b))
    (ok : Safe a → Children a f) : Change a b ∧ Inside b n :=
  pushed (e := ⟨f,pos,pos,k⟩) call ok

end RustM4.ParserRoom.Operands

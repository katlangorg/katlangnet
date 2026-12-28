import Proofs.M4.TreeUnique
import Relations.M4.CoreBridge

/-! No change in the interpretation of a nested member is possible at a
fixed address. Clause bodies erase locations, declaration marks and the
numeric representation only at the advertised core observation. -/

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel

variable {g : graph.Graph}

theorem text_one {i : graph.Name} {s t : String} (x : Heads.readsText g i s)
    (y : Heads.readsText g i t) : s = t :=
  HostTree.worded_one (word := fun _ => s) (word' := fun _ => t) (g := g) (n := i) x y

theorem decoded {xs ys} (h : Heads.Decodes g xs ys) :
    ∃ word, HostTree.Arguments g word xs ys := by
  classical
  let word : graph.Name → String := fun n =>
    if p : ∃ s, Heads.readsText g n s then p.choose else ""
  have agree : ∀ {i s}, Heads.readsText g i s → s = word i := by
    intro i s got
    have titleAt : ∃ s, Heads.readsText g i s := ⟨s,got⟩
    simp only [word,dite_eq_left titleAt]
    exact text_one got titleAt.choose_spec
  refine ⟨word,?_⟩
  induction h with
  | nil => exact .nil
  | bind atP whole mode titleAt _ ih =>
    have eq := agree titleAt
    rw [eq] at titleAt ⊢
    exact .bind atP whole mode titleAt ih
  | integer atP n _ ih => exact .integer atP n ih
  | string atP titleAt _ ih =>
    have eq := agree titleAt
    rw [eq] at titleAt ⊢
    exact .string atP titleAt ih
  | bool atP _ ih => exact .bool atP ih
  | seq atP get _ _ head tail => exact .sequence atP get head tail
  | list atP get _ _ head tail => exact .list atP get head tail

theorem incompatible {i : graph.Instance} {a} (p : Plain g i)
    (read : g.bodies.val[i.val]? = some a) (group : GroupLayout g i a) : False := by
  obtain ⟨b,seen,kind,_⟩ := p
  cases Option.some.inj (seen.symm.trans read)
  rcases group with ⟨w,_⟩|⟨w,_⟩ <;> rw [kind] at w <;> cases w

set_option maxHeartbeats 3200000 in
theorem view_one {k : Key} {x y : Data} (h : View g k x) : View g k y → x = y := by
  induction h generalizing y with
  | node get _ ih =>
    intro h'
    cases h' with
    | node get' view =>
      rw [get] at get'
      cases get'
      cases ih view
      rfl
  | number n => intro h'; cases h' with | number n' => rw [Heads.Integer.unique n n']
  | text n => intro h'; cases h' with | text n' => rw [text_one n n']
  | read n => intro h'; cases h' with | read n' => rw [text_one n n']
  | bool | empty | absent | nil | links_nil | members_nil | arms_nil =>
    intro h'; cases h'; rfl
  | block _ _ ih => intro h'; cases h' with | block _ v => cases ih v; rfl
  | capture _ ih => intro h'; cases h' with | capture v => cases ih v; rfl
  | list _ ih => intro h'; cases h' with | list v => cases ih v; rfl
  | call _ _ one two => intro h'; cases h' with | call v w => cases one v; cases two w; rfl
  | dot _ n _ _ one two three =>
    intro h'
    cases h' with
    | dot u n' v w => cases one u; cases two v; cases three w; rw [text_one n n']
  | project _ _ one two => intro h'; cases h' with | project v w => cases one v; cases two w; rfl
  | spread _ ih => intro h'; cases h' with | spread v => cases ih v; rfl
  | unary op _ ih =>
    intro h'
    cases h' with
    | unary op' v => cases ih v; rw [HostTree.unary_one op op']
  | binary op _ _ one two =>
    intro h'
    cases h' with
    | binary op' v w => cases one v; cases two w; rw [HostTree.binary_one op op']
  | comparison _ _ one two =>
    intro h'
    cases h' with
    | comparison v w => cases one v; cases two w; rfl
  | present _ ih => intro h'; cases h' with | present v => cases ih v; rfl
  | bundle get _ ih =>
    intro h'
    cases h' with
    | bundle get' view =>
      rw [get] at get'
      cases get'
      exact ih view
  | cons _ _ one two => intro h'; cases h' with | cons v w => cases one v; cases two w; rfl
  | chain get _ ih =>
    intro h'
    cases h' with
    | chain get' view =>
      rw [get] at get'
      cases get'
      exact ih view
  | links_cons op _ _ one two =>
    intro h'
    cases h' with
    | links_cons op' v w => cases one v; cases two w; rw [HostTree.compare_one op op']
  | body get _ _ _ one two three =>
    intro h'
    cases h' with
    | body get' u v w =>
      cases Option.some.inj (get.symm.trans get')
      cases one u
      cases two v
      cases three w
      rfl
  | members_cons _ _ one two =>
    intro h'
    cases h' with
    | members_cons u v => cases one u; cases two v; rfl
  | property get titleAt plain _ ih =>
    intro h'
    cases h' with
    | property get' titleAt' _ body =>
      cases Option.some.inj (get.symm.trans get')
      cases ih body
      rw [text_one titleAt titleAt']
    | family get' _ read group =>
      cases Option.some.inj (get.symm.trans get')
      exact (incompatible plain read group).elim
  | family get titleAt read group _ ih =>
    intro h'
    cases h' with
    | property get' _ plain =>
      cases Option.some.inj (get.symm.trans get')
      exact (incompatible plain read group).elim
    | family get' titleAt' read' _ arms =>
      cases Option.some.inj (get.symm.trans get')
      cases Option.some.inj (read.symm.trans read')
      cases ih arms
      rw [text_one titleAt titleAt']
  | arm _ get patterns _ ih =>
    intro h'
    cases h' with
    | arm _ get' patterns' body =>
      cases Option.some.inj (get.symm.trans get')
      obtain ⟨_,u⟩ := decoded patterns
      obtain ⟨_,v⟩ := decoded patterns'
      cases HostTree.arguments_one u v
      cases ih body
      rfl
  | arms_cons _ _ one two =>
    intro h'
    cases h' with
    | arms_cons u v => cases one u; cases two v; rfl

theorem branches_one {i : graph.Instance} {a b} (x : View g (.body i) (.body a))
    (y : View g (.body i) (.body b)) : a = b := Data.body.inj (view_one x y)

end RustM4.CoreView

import Relations.M4.Events

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def total {α} (cost : α → Nat) (xs : List α) := (xs.map cost).sum

theorem change_total {α} (f : α → Nat) {xs : List α} {i : Nat} {x : α}
    (found : xs[i]? = some x) (y : α) :
    total f (xs.set i y) + f x = total f xs + f y := by
  induction xs generalizing i with
  | nil => simp at found
  | cons a xs ih =>
    cases i with
    | zero =>
      have : a = x := by simpa using found
      simp [total,this]
      omega
    | succ i =>
      have h := ih (i := i) (by simpa using found)
      simp [total] at h ⊢
      omega

def unassigned (l : scope.Level) := if l.ingress.isNone then 1 else 0
def absent (x : Option scope.Occurrence) := if x.isNone then 1 else 0
def rooms (s : scope.Scopes) := total unassigned s.levels.val + total absent s.sites.val

def charge : scope.Task → Nat
  | .Children _ _ i => (Usize.max - i.val) * 2 + 1
  | _ => 1

def less (s : scope.Scopes) (xs : Jobs) (t : scope.Scopes) (ys : Jobs) : Prop :=
  Prod.Lex (· < ·) (· < ·) (rooms t,total charge ys) (rooms s,total charge xs)

theorem consumes {g p s ts x t us} (ev : Event g p s ts x t us) : less s (x::ts) t us := by
  cases ev with
  | shared | present | last =>
    apply Prod.Lex.right
    simp [total,charge]
  | @child n e xs x pos r i j _ _ _ step =>
    apply Prod.Lex.right
    have jmax : j.val ≤ Usize.max := by
      simp only [Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt j.hBounds
    simp [total,charge]
    omega
  | @occurrence n e l r t next _ vacant here _ record =>
    apply Prod.Lex.left
    obtain ⟨v,_,set⟩ := record.levels
    have level := change_total unassigned here {l with occurrences := v}
    have site := change_total absent vacant (some r)
    simp only [unassigned,absent,Option.isNone_none,Option.isNone_some,↓reduceIte,
      Bool.false_eq_true] at level site
    simp only [rooms,set,record.sites]
    omega
  | @openLevel e a l outer t jobs slot _ registered =>
    apply Prod.Lex.left
    obtain ⟨v,k,cs,_,_,set,_⟩ := registered.placed
    have level := change_total unassigned slot.level (layer l e a p v k s.earlier outer t.order)
    have distinct : e.body.val ≠ (container s e).val := fun h =>
      slot.separate (UScalar.eq_of_val_eq h)
    have here : (s.levels.val.set e.body.val (layer l e a p v k s.earlier outer t.order))[(container s e).val]? =
        some outer := by simp [distinct,slot.ancestor]
    have place := change_total unassigned here {outer with children := cs}
    simp only [layer,unassigned,slot.unset,Option.isNone_none,Option.isNone_some,
      Bool.false_eq_true,↓reduceIte] at level place
    simp only [rooms,set,registered.sites,layer]
    omega

end RustM4.Ownership

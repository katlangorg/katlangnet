import Relations.SyntaxLanguage
import Proofs.Derivation
import Proofs.Marks

/-! A source has at most one syntactic interpretation, including every reported issue and recovered position. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel RustM2 Layout

variable {p : Page} {i j : Nat} {a b : layout.Head}

theorem closeUnique {x y : Option layout.Index}
    (l : MaybeClose p i x) (r : MaybeClose p i y) : x = y := by
  cases x <;> cases y
  · rfl
  · have := l.2 _ (r.1 _ rfl); contradiction
  · have := r.2 _ (l.1 _ rfl); contradiction
  · exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj (l.2 _ (r.1 _ rfl))))

set_option maxHeartbeats 3200000 in
theorem labelUnique (l : Role p i a) (r : Role p j b) (same : i = j) : a = b := by
  induction l generalizing j b <;> cases r
  case identifier.identifier =>
    rename_i k stop next arm hn after prev close ih k' stop' next' arm' hn' after' prev' close'
    have indices : k = k' := UScalar.eq_of_val_eq same
    subst k'
    have heads := after.unique after'
    subst stop'
    rw [closeUnique close close',ih prev' rfl]
  all_goals first | rfl | solve | grind only [starter,named]

theorem streakUnique {k} (x : Streak p i j) (y : Streak p i k) : j = k := by
  obtain ⟨a,_,s,u⟩ := x
  obtain ⟨b,_,t,v⟩ := y
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · have q := t (j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at q
    exact (u q).elim
  · exact eq
  have q := s (k-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at q
  exact (v q).elim

theorem gapsUnique {ts gap n xs ys} (x : View ts i gap n xs)
    (y : View ts i gap n ys) : xs = ys := by
  induction x generalizing ys <;> cases y
  all_goals first | rfl | solve | grind only

theorem pageUnique (a b : Page) (eq : a.full = b.full) : a = b := by
  have last : a.eof = b.eof := by
    have := congrArg List.getLast? eq
    simpa [Page.full] using this
  have words : a.words = b.words := by simpa [Page.full,last] using eq
  cases a; cases b; congr

variable {x y : Source} {t : Units} {ts : List lexer.Token} {ns : List (Nat × Nat)}
  {profile : reader.Profile}

theorem sourceUnique (l : OnPage x t ts ns profile) (r : OnPage y t ts ns profile) : x = y := by
  have data := l.units.trans r.units.symm
  have page := pageUnique _ _ (l.visible.symm.trans r.visible)
  have size := l.limit.trans r.limit.symm
  have raw := l.raw.trans r.raw.symm
  have gaps := gapsUnique l.gaps r.gaps
  have labels : x.label = y.label := by
    funext i
    have right := r.heads i
    rw [← page] at right
    exact labelUnique (l.heads i) right rfl
  have marks : x.decoration = y.decoration := by
    funext i
    simp [Bool.eq_iff_iff,l.decor,r.decor,page]
  have equals : x.splitAt = y.splitAt := by
    funext i
    simp [Bool.eq_iff_iff,l.split,r.split,page]
  cases x; cases y; simp_all only

theorem sameOut {a b} (p : language t ts ns profile a) (q : language t ts ns profile b) : a = b := by
  unfold language at p q
  split at p <;> rename_i h
  · rw [ite_eq_left h] at q
    obtain ⟨s,u,v,tree,done⟩ := p
    obtain ⟨r,w,z,other,finish⟩ := q
    have eq := sourceUnique u w
    subst r
    have := unique tree other
    subst z
    cases v <;> simp only [finishes] at done finish <;> grind
  · rw [ite_eq_right h] at q
    exact p.2.2.trans q.2.2.symm

end RustM3.Grammar

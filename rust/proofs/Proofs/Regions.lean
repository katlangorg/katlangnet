import Relations.Regions
import Proofs.LinePolicy

namespace RustM3.Layout
open katlang_kernel lexer

variable {p : Page} {i j r k : Nat}

theorem opening {a b} (h : Surrounds a b) : opener a := by
  cases h <;> simp [opener]

theorem closing {a b} (h : Surrounds a b) : closer b := by
  cases h <;> simp [closer]

theorem separate {a} (h : opener a) : ¬ closer a := by
  rcases h with rfl|rfl|rfl <;> simp [closer]

theorem Region.order (h : Region p i j) : i ≤ j := by
  induction h with
  | empty => exact le_rfl
  | atom | group => omega

theorem Region.limit (h : Region p i j) (lo : i ≤ p.words.length) : j ≤ p.words.length := by
  induction h with
  | empty => exact lo
  | @atom m n _ _ ne _ ih =>
    have := mt (p.final m).mpr ne
    exact ih (by omega)
  | @group m n a surrounds _ _ _ ih =>
    have ne : (p.word n).kind ≠ .EndOfFile := by
      have := closing surrounds
      rcases this with h|h|h <;> simp [h]
    have := mt (p.final n).mpr ne
    exact ih (by omega)

theorem Boundary.atEnd (p : Page) (i : Nat)
    (last : closer (p.word i).kind ∨ (p.word i).kind = .EndOfFile) : Boundary p i i := by
  have eq (k) (region : Region p i k) : i = k := by
    cases region with
    | empty => rfl
    | atom _ notClose notEnd =>
      exact False.elim (last.elim notClose notEnd)
    | group pair =>
      have op := opening pair
      rcases last with last|last
      · exact (separate op last).elim
      simp [opener,last] at op
  exact ⟨.empty _,fun k h => (eq k h).ge,fun k h _ => eq k h⟩

theorem Boundary.beforeAtom (tail : Boundary p (i+1) j)
    (notOpen : ¬ opener (p.word i).kind) (notClose : ¬ closer (p.word i).kind)
    (notEnd : (p.word i).kind ≠ .EndOfFile) : Boundary p i j := by
  have ord := tail.balanced.order
  refine ⟨.atom notOpen notClose notEnd tail.balanced,?_,?_⟩
  · intro m h
    cases h with
    | empty => omega
    | atom _ _ _ next => exact tail.maximal m next
    | group pair => exact False.elim (notOpen (opening pair))
  · intro m h close
    cases h with
    | empty => contradiction
    | atom _ _ _ next => exact tail.atClose m next close
    | group pair => exact False.elim (notOpen (opening pair))

theorem Boundary.wrong (inner : Boundary p (i+1) r)
    (op : opener (p.word i).kind) (miss : ¬Surrounds (p.word i).kind (p.word r).kind) :
    Boundary p i i := by
  have eq (k) (region : Region p i k) : i = k := by
    cases region with
    | empty => rfl
    | atom ne => contradiction
    | group pair middle =>
      obtain rfl := inner.atClose _ middle (closing pair)
      exact (miss pair).elim
  exact ⟨.empty _,fun k h => (eq k h).ge,fun k h _ => eq k h⟩

theorem Boundary.beforeGroup (inner : Boundary p (i+1) r)
    (pair : Surrounds (p.word i).kind (p.word r).kind)
    (tail : Boundary p (r+1) j) : Boundary p i j := by
  have left := inner.balanced.order
  have right := tail.balanced.order
  have op := opening pair
  refine ⟨.group pair inner.balanced tail.balanced,?_,?_⟩
  · intro m h
    cases h with
    | empty => omega
    | atom ne => contradiction
    | group pair' middle after =>
      obtain rfl := inner.atClose _ middle (closing pair')
      exact tail.maximal m after
  · intro m h close
    cases h with
    | empty => exact (separate op close).elim
    | atom ne => contradiction
    | group pair' middle after =>
      obtain rfl := inner.atClose _ middle (closing pair')
      exact tail.atClose m after close

end RustM3.Layout

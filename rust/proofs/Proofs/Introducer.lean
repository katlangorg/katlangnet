import Proofs.Lookahead

/-! No lookahead past the end of a parameter-free expression can
fabricate a declaration without an introducer or an equals sign.
An ordinary call and a clause differ here before elaboration. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer

def NoDeclarations (p : Page) (i : Nat) :=
  ∀ j, i ≤ j → (p.word j).kind ≠ .Equals ∧ (p.word j).kind ≠ .KeywordOpen

variable {p : Page} {i j : Nat}

theorem NoDeclarations.after (h : NoDeclarations p i) (le : i ≤ j) :
    NoDeclarations p j := fun k lo => h k (le.trans lo)

theorem NoDeclarations.noClause (h : NoDeclarations p i) (r : Nat) :
    ¬ Clause p i r := by
  rintro ⟨_,_,range,_,k,after',equals⟩
  have := range.order
  have := after'.1
  exact (h k (by omega)).1 equals.1

theorem NoDeclarations.label (h : NoDeclarations p i) {a} (r : Role p i a) :
    a = .None := by
  induction r with
  | other => rfl
  | opening start => exact False.elim ((h _ le_rfl).2 start)
  | @identifier i j suffix opt named run _ close ih =>
    have eq := (h j run.1.le).1
    have tail := ih (h.after (by have := run.1;omega))
    have absent : opt = none := by
      cases opt with
      | none => rfl
      | some o => exact False.elim (h.noClause o.val (close.1 o rfl))
    simp [nameRole,tail,eq,absent,clauseLabel,target]
  | exposed _ _ ih => simp [ih (h.after (Nat.le_succ _)),published]
  | collector _ _ ih => simp [ih (h.after (Nat.le_succ _)),target]
  | grace _ _ ih => simp [ih (h.after (Nat.le_succ _)),graceful]

theorem NoDeclarations.peek {t} (h : NoDeclarations p i) {a : Aligned p t}
    (ready : Indexed a 0) : (a.cell i).head = .None := h.label (ready.roles i (Nat.zero_le _))

theorem NoDeclarations.silent {r : reader.Reader} {a : Aligned p r.tape}
    (h : NoDeclarations p r.at.val) (ready : Indexed a 0) :
    reader.Reader.declares r = .ok false := by
  simp [reader.Reader.declares,a.declaration,h.peek ready,declares]

end RustM3.Layout

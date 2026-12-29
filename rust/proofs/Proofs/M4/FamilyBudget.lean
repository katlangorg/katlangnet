import Proofs.M4.FamilyUses

/-! Initial offsets have disappeared from the remaining proof
obligations. The ordinary-use check is invariant under rebasing.
Keep the full allocation count and the original clean-parse condition. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open Lowering CoreView

variable {a : raw.Tree} {r u : lower.Region}

theorem mem_touched {i : Nat} :
    r.bodies.val + i ∈ touched r a a.bodies.val ↔ i ∈ assigned a := by
  rw [touched_in]
  simp [assigned,published]

private theorem form (f : raw.Form) : FreeForm r a f ↔ FreeForm u a f := by
  cases f <;> simp [FreeForm,mem_touched]

private theorem node (i) : FreeNode r a i ↔ FreeNode u a i := by
  simp only [FreeNode,form (r := r) (u := u)]

private theorem rows (i) : FreeRows r a i ↔ FreeRows u a i := by
  simp only [FreeRows,node (r := r) (u := u)]

private theorem body (i) : FreeBody r a i ↔ FreeBody u a i := by
  simp only [FreeBody,rows (r := r) (u := u)]

private theorem member (p) : FreeMember r a p ↔ FreeMember u a p := by
  cases p <;> simp [FreeMember,mem_touched,body (r := r) (u := u)]

private theorem args (i) : FreeArgs r a i ↔ FreeArgs u a i := by
  cases i <;> simp [FreeArgs,rows (r := r) (u := u)]

private theorem children (f) : FreeChildren r a f ↔ FreeChildren u a f := by
  cases f <;> simp [FreeChildren,node (r := r) (u := u),rows (r := r) (u := u),
    body (r := r) (u := u),args (r := r) (u := u)]

theorem separate {root} (ok : SeparateUses r a root) : SeparateUses u a root :=
  ⟨fun e m => (children _).mp (ok.children e m),
   fun v m l n => (node _).mp (ok.links v m l n),
   fun i eq => (body _).mp (ok.rows i eq),
   fun g m c n => (body _).mp (ok.arms g m c n),
   fun s m p n => (member _).mp (ok.members s m p n)⟩

theorem storage :
    Completion.ParserStorage ↔
      ∀ (t : Units) (cap : Usize) (profile : reader.Profile) (d : raw.Document),
        t.val.length ≤ 2097152 → parser.parse t cap profile = .ok d → d.tokens.val ≠ [] →
        1 + allocationCount d ≤ Usize.max ∧ (assigned d.tree).Nodup ∧
          (d.diagnostics.errors.val = 0 → ∀ r, SeparateUses r d.tree d.root) := by
  rw [reduction]
  constructor
  · intro all t cap profile d le read tokens
    obtain ⟨g,fresh,budget,clean⟩ := all t cap profile d le read tokens
    obtain ⟨fits,once⟩ := (requirements le read fresh).mp budget
    exact ⟨fits,distinct.mp once,fun noErrors _ => separate (clean noErrors)⟩
  intro all t cap profile d le read tokens
  obtain ⟨g,fresh,_⟩ := Lowering.start
  obtain ⟨fits,once,clean⟩ := all t cap profile d le read tokens
  exact ⟨g,fresh,(requirements le read fresh).mpr ⟨fits,distinct.mpr once⟩,
    fun noErrors => clean noErrors _⟩

end RustM4.ParserRoom.Registry

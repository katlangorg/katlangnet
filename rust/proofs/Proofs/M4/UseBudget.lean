import Proofs.M4.UseExpressions
import Proofs.M4.UseDispatch
import Proofs.M4.UseNested

/-! A clean document cannot reuse an adopted block in an ordinary
position. This leaves only the allocation bound in parser storage. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Lowering

theorem actions : Actions := by
  intro p q text x prior live step clean
  cases x with
  | Body => exact Pass.bodies prior step
  | Expr => exact Expr.expressions prior step clean
  | Pattern => exact Tail.active (Pass.patterns p text _ q step prior.tail)
  | Exit => contradiction

theorem separate {t : Units} {cap profile d}
    (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) (r) : CoreView.SeparateUses r d.tree d.root :=
  clean_uses actions le read clean r

theorem storage :
    Completion.ParserStorage ↔
      ∀ (t : Units) (cap : Usize) (profile : reader.Profile) (d : raw.Document),
        t.val.length ≤ 2097152 → parser.parse t cap profile = .ok d → d.tokens.val ≠ [] →
        1 + allocationCount d ≤ Usize.max := by
  rw [Blocks.storage]
  constructor
  · intro all t cap profile d le read tokens
    exact (all t cap profile d le read tokens).1
  intro all t cap profile d le read tokens
  exact ⟨all t cap profile d le read tokens,separate le read⟩

end RustM4.ParserRoom.Uses

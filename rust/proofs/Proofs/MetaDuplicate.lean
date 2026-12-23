import Proofs.Driver.Step

/-! A duplicate plain binder cannot activate catch-all warnings after an invalid meta head. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

open diagnostics lexer reader Grammar parser signatures

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {ps qs : List Pat} {data : List (List Pat)} {x : Pat} {i j : Nat}

def oneBinder (x : source.Span) (kind : Syntax.NameKind) : Syntax.Arm :=
  .mk ⟨[.bind x kind],x,x,x,false,false,none⟩ (.mk [] [] [] false)

/-- F(meta x) followed by F(y). The first head cannot cover a
family. The second matches the same inputs and is a duplicate. It
does not establish the catch-all for a subsequent F(1). -/
theorem metaThenDuplicate (s : Source) (x y : source.Span) :
    (Group.catch s ⟨oneBinder x .metaRef,[oneBinder y .fixed]⟩ 1).isNone = true := by
  simp [Group.catch,Group.arms,oneBinder,firstCover,presentIn,catchAll,Grammar.armHead,fixed,
    signature,shape,flattened,descendants,Grammar.allNames,immediateNames,patternName]

end RustM3.Driver

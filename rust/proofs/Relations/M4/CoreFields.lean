import Relations.M4.Differences

/-! The shared domain keeps the truth value of each written comparison.
In particular, this is not an assumption that projecting Decimal128 to Int
preserves the written-expression comparison. A pair with equality only after
discarding a sign or quantum is outside this correspondence. -/

namespace RustM4.Written

open Aeneas.Std katlang_kernel

inductive Variant : Form → Option KatLang.Algorithm → Prop where
  | rows {p o h ps os ds rs i} :
    Variant (.rows p o) (some (.mk h ps os ds rs i))
  | family {b h os bs i} :
    Variant (.family b) (some (.conditional h os bs i))
  | link {x ref h os ds t i} :
    Variant (.link x ref) (some (.alias h os ds t i ref))

def commonParts : Form → Form → Option KatLang.Algorithm → Option KatLang.Algorithm → Prop
  | .rows p x,.rows q y,some (.mk _ ps _ _ xs _),some (.mk _ qs _ _ ys _) =>
    KatLang.parameterPatternListsAgree ps qs = (p == q) ∧
      KatLang.writtenExprListsAgree xs ys = (x == y)
  | .family x,.family y,some (.conditional _ _ xs _),some (.conditional _ _ ys _) =>
    KatLang.declarationBranchesAgree xs ys = (x == y)
  | .link x _,.link y _,some (.alias _ _ _ l _ _),some (.alias _ _ _ r _ _) =>
    KatLang.writtenExprsAgree l r = (x == y)
  | _,_,_,_ => True

structure Shared (x y : Occurrence) (a b : KatLang.DeclarationOccurrence) : Prop where
  first : Variant x.form a.algorithm
  second : Variant y.form b.algorithm
  properties : KatLang.declarationMemberListsAgree a.props b.props = (x.members == y.members)
  opens : KatLang.writtenExprListsAgree a.opens b.opens = (x.opens == y.opens)
  written : commonParts x.form y.form a.algorithm b.algorithm

end RustM4.Written

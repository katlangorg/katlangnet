import KatLangArityLaws.RepeatedNameLaws

open KatLang KatLang.RepeatedNameLaws

/-!
# FWD-03: the written target view

THE ONE DECLARATION RULE compares two written expressions (an alias target, an `open` target, an output
row) as written, each block by its declaration (`aliasTargetsAgree`, the equality of the printed
`Expr.writtenTargetView`), and then how their blocks are wired (`writtenExprsAgree`). This module is
about the first half.

* **Agreement** (§ 1). `aliasTargetsAgree` is an equivalence (`agree_refl`, `agree_symm`,
  `agree_trans`); equal written target views agree (`agree_of_view_eq`), the kernel-checkable
  direction.
* **The view** (§ 2). Kernel facts: a block is its declaration (body, kind and parent wiring erased,
  `agree_blocks_of_declaration`), a builtin its tag, a leaf itself. DISAGREEMENT needs the printed
  views, which the kernel cannot evaluate (`reprStr` stops in `Std.Format.prettyM`), so every
  disagreement below is an interpreter `#guard`, never a theorem.
* **The constructors** (§ 3), checked by the interpreter: one field differs, the targets disagree.

The C# twin is `WrittenDeclarations.SameWritten`, pinned in `AliasDeclarationConflictAdmissionTests`
and, end to end through the encoder, by HP-36.
-/

namespace KatLang.WrittenTargetView

/-! ## 1. Agreement -/

theorem agree_refl (e : Expr) : aliasTargetsAgree e e = true := by
  simp [aliasTargetsAgree]

theorem agree_symm (x y : Expr) : aliasTargetsAgree x y = aliasTargetsAgree y x := by
  unfold aliasTargetsAgree; exact beq_comm_of_lawful _ _

theorem agree_trans {x y z : Expr} (h1 : aliasTargetsAgree x y = true) (h2 : aliasTargetsAgree y z = true) :
    aliasTargetsAgree x z = true := by
  simp only [aliasTargetsAgree, beq_iff_eq] at h1 h2 ⊢
  exact h1.trans h2

/-- Agreement is equality of the printed written target views. -/
theorem agree_iff (x y : Expr) :
    aliasTargetsAgree x y = true ↔ reprStr x.writtenTargetView = reprStr y.writtenTargetView := by
  simp [aliasTargetsAgree]

/-- Equal written target views agree: the direction the kernel can check. The converse would need
    the printer to be injective, which no kernel fact provides. -/
theorem agree_of_view_eq {x y : Expr} (h : x.writtenTargetView = y.writtenTargetView) :
    aliasTargetsAgree x y = true := by
  simp [aliasTargetsAgree, h]

/-! ## 2. The written target view

`aliasTargetsAgree` compares PRINTED written target views. The kernel can compute a view but not
print one, so the kernel proves AGREEMENT from equal views (`agree_of_view_eq`) and never
disagreement. Each constructor's view is its own constructor over its children's views, except
that an algorithm written in a target is replaced by its declaration alone and a leaf is itself. C#
`WrittenDeclarations.SameWritten` makes the same structural comparison directly: spans and front-end
metadata take no part (a Lean expression has none), a block is its declaration object (a builtin its
id), and it also compares the scope a block is pre-wired under, as `writtenExprsAgree` does over this
view. -/

/-- A block written in a target is its declaration: body, kind and parent wiring take no part. -/
theorem writtenTargetView_block (a : Algorithm) (h : ∀ x, a ≠ .builtin x) :
    (Expr.algorithmExpr a).writtenTargetView =
      .algorithmExpr (.mk none [] [] [] [] a.declarationId) := by
  cases a with
  | builtin x => exact absurd rfl (h x)
  | _ => simp [Expr.writtenTargetView]

/-- A builtin written in a target is itself (C#: its `BuiltinId`). -/
theorem writtenTargetView_builtin (x : Builtin) :
    (Expr.algorithmExpr (.builtin x)).writtenTargetView = .algorithmExpr (.builtin x) := by
  simp [Expr.writtenTargetView]

/-- Leaves are their own views: names (`resolve` and `param` stay distinct constructors), literals
    and the empty sequence. -/
theorem writtenTargetView_leaves (n : Ident) (i : Int) (s : String) (v : Bool) :
    (Expr.resolve n).writtenTargetView = .resolve n ∧ (Expr.param n).writtenTargetView = .param n ∧
      (Expr.num i).writtenTargetView = .num i ∧ (Expr.stringLiteral s).writtenTargetView = .stringLiteral s ∧
      (Expr.boolLiteral v).writtenTargetView = .boolLiteral v ∧
      Expr.emptySequence.writtenTargetView = .emptySequence := by
  simp [Expr.writtenTargetView]

/-- Two blocks of one declaration are one written target, whatever their bodies, kinds or parents
    (C#: `ReferenceEquals` of the declarations). -/
theorem agree_blocks_of_declaration (a b : Algorithm) (ha : ∀ x, a ≠ .builtin x) (hb : ∀ x, b ≠ .builtin x)
    (h : a.declarationId = b.declarationId) :
    aliasTargetsAgree (.algorithmExpr a) (.algorithmExpr b) = true :=
  agree_of_view_eq (by rw [writtenTargetView_block a ha, writtenTargetView_block b hb, h])

/-- The views are compositional: equal views of the children give equal views of the parent (shown
    for the dot edge, whose fallback and argument bundle both take part). -/
theorem writtenTargetView_dotMember (t f : Expr) (name : Ident) (args? : Option (List Expr)) :
    (Expr.dotMember t name f args?).writtenTargetView =
      .dotMember t.writtenTargetView name f.writtenTargetView (args?.map (·.map Expr.writtenTargetView)) := by
  cases args? <;> simp [Expr.writtenTargetView]

/-! ## 3. Interpreter checks (`#guard`)

Per supported constructor, a pair of targets that differ in exactly that constructor's own field: the
targets disagree. The view erases block bodies. -/

-- Leaves: names (resolve vs param), literal values and kinds, the empty sequence and the empty list.
#guard aliasTargetsAgree (resolve "C") (resolve "D") == false
#guard aliasTargetsAgree (resolve "C") (.param "C") == false
#guard aliasTargetsAgree (num 1) (num 2) == false
#guard aliasTargetsAgree (num 1) (.stringLiteral "1") == false
#guard aliasTargetsAgree (.stringLiteral "a") (.stringLiteral "b") == false
#guard aliasTargetsAgree (.boolLiteral true) (.boolLiteral false) == false
#guard aliasTargetsAgree .emptySequence (.listLiteral []) == false
#guard aliasTargetsAgree .emptySequence (.capture []) == false
-- Operators: the operator and every operand.
#guard aliasTargetsAgree (.unary .minus (num 1)) (.unary .not (num 1)) == false
#guard aliasTargetsAgree (.unary .minus (num 1)) (.unary .minus (num 2)) == false
#guard aliasTargetsAgree (.binary .add (num 1) (num 2)) (.binary .sub (num 1) (num 2)) == false
#guard aliasTargetsAgree (.binary .add (num 1) (num 2)) (.binary .add (num 1) (num 3)) == false
#guard aliasTargetsAgree (.comparison (num 1) [⟨.lt, num 2⟩]) (.comparison (num 1) [⟨.le, num 2⟩]) == false
#guard aliasTargetsAgree (.comparison (num 1) [⟨.lt, num 2⟩]) (.comparison (num 1) [⟨.lt, num 3⟩]) == false
#guard aliasTargetsAgree (.comparison (num 1) [⟨.lt, num 2⟩]) (.comparison (num 1) [⟨.lt, num 2⟩, ⟨.lt, num 3⟩]) == false
-- Selection, spreads, lists, captures and calls: every child and the list lengths.
#guard aliasTargetsAgree (.index (resolve "X") [num 0]) (.index (resolve "X") [num 1]) == false
#guard aliasTargetsAgree (.index (resolve "X") [num 0]) (.index (resolve "X") [num 0, num 1]) == false
#guard aliasTargetsAgree (.capture [num 1, num 2]) (.capture [num 2, num 1]) == false
#guard aliasTargetsAgree (.sequenceSpread (resolve "X")) (resolve "X") == false
#guard aliasTargetsAgree (.listLiteral [num 1, num 2]) (.capture [num 1, num 2]) == false
#guard aliasTargetsAgree (.listLiteral [num 1, num 2]) (.listLiteral [num 2, num 1]) == false
#guard aliasTargetsAgree (.call (resolve "F") [num 1]) (.call (resolve "F") [num 2]) == false
#guard aliasTargetsAgree (.call (resolve "F") [num 1]) (.call (resolve "G") [num 1]) == false
-- The dot edge: target, member name, EFFECTIVE fallback and argument bundle (`none` vs `some []`),
-- the C# `SameWrittenTarget_IsStructuralAndPositionBlind` rows.
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (Expr.dotCall (resolve "R") "n" none) == false
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (Expr.dotCall (resolve "S") "m" none) == false
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (.dotMember (resolve "R") "m" (.param "m") none) == false
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (Expr.dotCall (resolve "R") "m" (some [])) == false
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (resolve "C") == false
-- An explicit default fallback IS the smart constructor's (C#: `EffectiveLexicalFallback`).
#guard aliasTargetsAgree (Expr.dotCall (resolve "R") "m" none) (.dotMember (resolve "R") "m" (resolve "m") none)
-- Blocks: one declaration agrees whatever the bodies and kinds; two declarations disagree even with
-- equal bodies; a builtin is its tag (C#: `BlocksInTargets_AreComparedByDeclaration`).
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11))))
  (.algorithmExpr ((alg [] [] [] [num 2]).withDeclarationId (some (.shared 11))))
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11))))
  (.algorithmExpr (Algorithm.alias none [] [] (resolve "Q") (some (.shared 11))))
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11))))
  (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 12)))) == false
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.syntax 11))))
  (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11)))) == false
#guard aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin)) (.algorithmExpr (.builtin .tickBuiltin))
#guard aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin)) (.algorithmExpr (.builtin .countBuiltin)) == false
#guard aliasTargetsAgree (.algorithmExpr (.builtin .tickBuiltin))
  (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11)))) == false
-- The internal C# fixture SameWrittenTarget_ModuleMarkOnACopy exposes this encoding boundary:
-- its two block objects share a declaration, but the encoder writes different identity tags.
#guard aliasTargetsAgree (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.module 11))))
  (.algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.shared 11)))) == false
-- Raw, unidentified Lean blocks both project to the absent declaration. Public runs identify
-- the tree first. HP-36h checks separately constructed, equal-bodied C# blocks on that route.
#guard aliasTargetsAgree (.algorithmExpr (alg [] [] [] [num 1])) (.algorithmExpr (alg [] [] [] [num 2]))

end KatLang.WrittenTargetView

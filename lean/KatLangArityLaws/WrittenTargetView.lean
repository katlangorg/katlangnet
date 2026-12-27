import KatLang

open KatLang

/-!
# FWD-03: the written target view

THE ONE DECLARATION RULE compares two written expressions (an alias target, an `open` target, an output
row) as written, each block by its declaration (`aliasTargetsAgree`), and then how their blocks are
wired (`writtenExprsAgree`). This module is about the first half: `Expr.writtenTargetView` says what the
production comparison compares. `WrittenDeclarationLaws.lean` continues with the wiring, the patterns
and the rule's decisions.

* **Agreement** (§ 1). `aliasTargetsAgree x y = true` exactly when the two written views are equal
  (`agree_iff`), for every two expressions. So agreement is an equivalence (`agree_refl`, `agree_symm`,
  `agree_trans`), and two targets disagree exactly when their views differ (`agree_eq_false_iff`).
* **The view** (§ 2). A block is its declaration (body, kind and parent wiring erased,
  `agree_blocks_iff`), a builtin its tag (`agree_builtins_iff`), a leaf itself (`agree_leaves`), and a
  dot edge its target, member name, stored fallback and argument bundle (`agree_dotMember_iff`).
* **The constructors** (§ 3): one field differs, the targets disagree. Checks of the compiled
  comparison, and a few evaluated by the kernel.

The C# twin is `WrittenDeclarations.SameWritten`, pinned in `AliasDeclarationConflictAdmissionTests`
and, end to end through the encoder, by HP-36.
-/

namespace KatLang.WrittenTargetView

/-! ## 1. Agreement is equality of the written views -/

/-- The view of a block: a builtin is itself, every other block its declaration alone. -/
theorem writtenTargetView_algorithmExpr (a : Algorithm) :
    (Expr.algorithmExpr a).writtenTargetView = .algorithmExpr (match a with
      | .builtin b => .builtin b
      | other => .mk none [] [] [] [] other.declarationId) := by
  cases a <;> simp [Expr.writtenTargetView]

/-- The views are compositional: the view of a parent is built from its children's views (shown for
    the dot edge, whose fallback and argument bundle both take part). -/
theorem writtenTargetView_dotMember (t f : Expr) (name : Ident) (args? : Option (List Expr)) :
    (Expr.dotMember t name f args?).writtenTargetView =
      .dotMember t.writtenTargetView name f.writtenTargetView (args?.map (·.map Expr.writtenTargetView)) := by
  cases args? <;> simp [Expr.writtenTargetView]

/-- Two blocks are one declaration exactly when their views are equal. -/
theorem sameBlockDeclaration_iff (a b : Algorithm) :
    sameBlockDeclaration a b = true ↔
      (Expr.algorithmExpr a).writtenTargetView = (Expr.algorithmExpr b).writtenTargetView := by
  cases a <;> cases b <;> simp [sameBlockDeclaration, Expr.writtenTargetView]

local macro "agreement" : tactic => `(tactic| simp_all [aliasTargetsAgree, Expr.writtenTargetView,
  writtenTargetView_algorithmExpr, writtenTargetView_dotMember, and_assoc])

mutual
  /-- AGREEMENT IS EQUALITY OF THE WRITTEN VIEWS, for every two expressions: the production comparison
      decides `Expr.writtenTargetView` and nothing else. A field the comparison left out, or a
      constructor it did not compare, would fail this proof. -/
  theorem agree_iff : ∀ x y : Expr,
      aliasTargetsAgree x y = true ↔ x.writtenTargetView = y.writtenTargetView
    | .param _, y | .num _, y | .stringLiteral _, y | .boolLiteral _, y | .resolve _, y | .emptySequence, y => by
        cases y <;> agreement
    | .algorithmExpr a, y => by
        cases y with
        | algorithmExpr b => simp only [aliasTargetsAgree]; exact sameBlockDeclaration_iff a b
        | _ => agreement
    | .unary _ a, y | .sequenceSpread a, y => by have := agree_iff a; cases y <;> agreement
    | .binary _ a b, y => by have := agree_iff a; have := agree_iff b; cases y <;> agreement
    | .comparison first links, y => by
        have := agree_iff first; have := agree_links_iff links; cases y <;> agreement
    | .index f args, y | .call f args, y => by
        have := agree_iff f; have := agree_lists_iff args; cases y <;> agreement
    | .listLiteral rows, y | .capture rows, y => by have := agree_lists_iff rows; cases y <;> agreement
    | .dotMember target _ fallback args?, y => by
        have := agree_iff target; have := agree_iff fallback; have := agree_arguments_iff args?
        cases y <;> agreement

  /-- Two expression lists agree exactly when their views are one list: one length, one order. -/
  theorem agree_lists_iff : ∀ xs ys : List Expr,
      aliasTargetListsAgree xs ys = true ↔ xs.map Expr.writtenTargetView = ys.map Expr.writtenTargetView
    | [], ys => by cases ys <;> simp [aliasTargetListsAgree]
    | x :: xs, ys => by cases ys <;> simp [aliasTargetListsAgree, agree_iff x, agree_lists_iff xs]

  /-- Two lists of comparison links agree exactly when they are one list of operators and operand
      views. -/
  theorem agree_links_iff : ∀ xs ys : List ComparisonLink,
      aliasTargetLinksAgree xs ys = true ↔
        xs.map (fun link => { link with operand := link.operand.writtenTargetView }) =
          ys.map (fun link => { link with operand := link.operand.writtenTargetView })
    | [], ys => by cases ys <;> simp [aliasTargetLinksAgree]
    | _ :: _, [] => by simp [aliasTargetLinksAgree]
    | ⟨_, x⟩ :: xs, ⟨_, y⟩ :: ys => by simp [aliasTargetLinksAgree, agree_iff x y, agree_links_iff xs ys]

  /-- Two argument bundles agree exactly when both are absent or both are present with one list of
      views: an absent bundle is not the empty one. -/
  theorem agree_arguments_iff : ∀ xs ys : Option (List Expr),
      aliasTargetArgumentsAgree xs ys = true ↔
        xs.map (·.map Expr.writtenTargetView) = ys.map (·.map Expr.writtenTargetView)
    | none, ys => by cases ys <;> simp [aliasTargetArgumentsAgree]
    | some xs, ys => by cases ys <;> simp [aliasTargetArgumentsAgree, agree_lists_iff xs]
end

/-- Two targets disagree exactly when their written views differ: the direction a refusal reads. -/
theorem agree_eq_false_iff (x y : Expr) :
    aliasTargetsAgree x y = false ↔ x.writtenTargetView ≠ y.writtenTargetView := by
  rw [← Bool.not_eq_true, agree_iff]

theorem agree_refl (e : Expr) : aliasTargetsAgree e e = true := (agree_iff e e).mpr rfl

theorem agree_symm (x y : Expr) : aliasTargetsAgree x y = aliasTargetsAgree y x := by
  rw [Bool.eq_iff_iff, agree_iff, agree_iff, eq_comm]

theorem agree_trans {x y z : Expr} (h1 : aliasTargetsAgree x y = true) (h2 : aliasTargetsAgree y z = true) :
    aliasTargetsAgree x z = true :=
  (agree_iff x z).mpr (((agree_iff x y).mp h1).trans ((agree_iff y z).mp h2))

/-- Equal written target views agree. -/
theorem agree_of_view_eq {x y : Expr} (h : x.writtenTargetView = y.writtenTargetView) :
    aliasTargetsAgree x y = true := (agree_iff x y).mpr h

/-- Agreeing targets have equal written views. -/
theorem view_eq_of_agree {x y : Expr} (h : aliasTargetsAgree x y = true) :
    x.writtenTargetView = y.writtenTargetView := (agree_iff x y).mp h

/-! ## 2. The written target view

Each constructor's view is its own constructor over its children's views, except that an algorithm
written in a target is replaced by its declaration alone and a leaf is itself. C#
`WrittenDeclarations.SameWritten` makes the same structural comparison: spans and front-end
metadata take no part (a Lean expression has none), a block is its declaration object (a builtin its
id), and it also compares the scope a block is pre-wired under, as `writtenExprsAgree` does beside this
comparison. -/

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

/-- A leaf agrees with itself alone. -/
theorem agree_leaves (n : Ident) (i : Int) (s : String) (v : Bool) (y : Expr) :
    (aliasTargetsAgree (.resolve n) y = true ↔ y = .resolve n) ∧
      (aliasTargetsAgree (.param n) y = true ↔ y = .param n) ∧
      (aliasTargetsAgree (.num i) y = true ↔ y = .num i) ∧
      (aliasTargetsAgree (.stringLiteral s) y = true ↔ y = .stringLiteral s) ∧
      (aliasTargetsAgree (.boolLiteral v) y = true ↔ y = .boolLiteral v) ∧
      (aliasTargetsAgree .emptySequence y = true ↔ y = .emptySequence) := by
  cases y <;> simp [aliasTargetsAgree, eq_comm]

/-- Two blocks that are no builtins agree exactly when they carry one declaration identity, whatever
    their bodies, kinds or parents (C#: `ReferenceEquals` of the declarations). -/
theorem agree_blocks_iff (a b : Algorithm) (ha : ∀ x, a ≠ .builtin x) (hb : ∀ x, b ≠ .builtin x) :
    aliasTargetsAgree (.algorithmExpr a) (.algorithmExpr b) = true ↔ a.declarationId = b.declarationId := by
  simp [agree_iff, writtenTargetView_block a ha, writtenTargetView_block b hb]

/-- Two blocks of one declaration are one written target. -/
theorem agree_blocks_of_declaration (a b : Algorithm) (ha : ∀ x, a ≠ .builtin x) (hb : ∀ x, b ≠ .builtin x)
    (h : a.declarationId = b.declarationId) :
    aliasTargetsAgree (.algorithmExpr a) (.algorithmExpr b) = true :=
  (agree_blocks_iff a b ha hb).mpr h

/-- Two builtins agree exactly when they are one builtin, and a builtin agrees with no other block. -/
theorem agree_builtins_iff (x : Builtin) (a : Algorithm) :
    aliasTargetsAgree (.algorithmExpr (.builtin x)) (.algorithmExpr a) = true ↔ a = .builtin x := by
  cases a <;> simp [aliasTargetsAgree, sameBlockDeclaration, eq_comm]

/-- Two dot edges agree exactly when their targets, member names, stored fallbacks and argument bundles
    do, on every route: the fallback takes part whether or not a run would reach it. -/
theorem agree_dotMember_iff (t f t' f' : Expr) (n n' : Ident) (args? args?' : Option (List Expr)) :
    aliasTargetsAgree (.dotMember t n f args?) (.dotMember t' n' f' args?') = true ↔
      aliasTargetsAgree t t' = true ∧ n = n' ∧ aliasTargetsAgree f f' = true ∧
        args?.map (·.map Expr.writtenTargetView) = args?'.map (·.map Expr.writtenTargetView) := by
  simp [agree_iff, writtenTargetView_dotMember]

/-! ## 3. The constructors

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

-- The kernel evaluates the same comparison: a constructor, a stored fallback, an argument bundle, a
-- link's operator and a block's declaration.
example : aliasTargetsAgree (resolve "C") (.param "C") = false := by decide
example : aliasTargetsAgree (.unary .minus (num 1)) (num (-1)) = false := by decide
example : aliasTargetsAgree (.dotMember (resolve "R") "m" (resolve "m") none)
    (.dotMember (resolve "R") "m" (.param "m") none) = false := by decide
example : aliasTargetsAgree (.dotMember (resolve "R") "m" (resolve "m") none)
    (.dotMember (resolve "R") "m" (resolve "m") (some [])) = false := by decide
example : aliasTargetsAgree (.comparison (num 1) [⟨.lt, num 2⟩]) (.comparison (num 1) [⟨.le, num 2⟩]) = false := by decide
example : aliasTargetsAgree (.algorithmExpr (.mk none [] [] [] [num 1] (some (.shared 11))))
    (.algorithmExpr (.mk none [] [] [] [num 2] (some (.shared 11)))) = true := by decide
example : aliasTargetsAgree (.algorithmExpr (.mk none [] [] [] [num 1] (some (.shared 11))))
    (.algorithmExpr (.mk none [] [] [] [num 1] (some (.module 11)))) = false := by decide

/-! ## 4. Axioms -/

/-- info: 'KatLang.WrittenTargetView.agree_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agree_iff

/-- info: 'KatLang.WrittenTargetView.agree_eq_false_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agree_eq_false_iff

end KatLang.WrittenTargetView

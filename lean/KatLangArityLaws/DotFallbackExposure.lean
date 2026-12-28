import KatLang

open KatLang

/-!
# What a stored lexical fallback contributes to exposure

A dot edge `receiver.name` keeps its lexical fallback on the node whatever the edge does. It counts
in the reader's static requirements EXACTLY WHEN THE EDGE CAN DISPATCH TO IT (owner decision of
2026-12-24, extended 2026-12-26; RES-08 with DOT-01). These theorems are about the live collector
`collectExpr` of `lean/KatLang.lean` (§ Static exposure), the one THE EXPOSURE JUDGMENT runs
(`ruleMode`), at every mode that counts selections (`mode.full`):

* an edge whose member name takes an intrinsic miss route, and an edge that production refuses
  (`Sel.refused`), collect the same requirements and the same completeness flag whatever their
  fallback requires (`collectExpr_dot_intrinsic`, `collectExpr_dot_refused`);
* a refused edge refuses every argumentless edge written above it, so the whole chain requires what
  the receiver of the refused step requires (`dottedRequirements_refused_above`,
  `collectExpr_edgesAbove_refused`);
* a transparent reference to a refused path refuses every path that steps through it
  (`walkSteps_refused_reference`);
* an edge whose miss calls an extension keeps its fallback's requirements (`collectExpr_dot_extension`);
* an undecided selection stays undecided whatever the name (`collectExpr_dot_stuck`);
* the fragments without `full` charge the receiver and the fallback of every edge, as before
  (`collectExpr_dot_fragment`).

`walkSteps_missing_route` ties the last step of the static walk to `selectDotEdge`, the evaluator's
own route decision, over the algorithm the walk located. That a located algorithm is the one the
evaluator resolves there is the model's assumption, not a theorem: see
[ledger E-18.12](../../docs/design/formal-correspondence-ledger.md#e-1812-the-static-exposure-model-f1).
-/

namespace KatLang.NavigationSourceDomain

/-! ## The route decision over one walk outcome -/

/-- A selected declaration requires that selection only, whatever the edge's miss route. -/
theorem dotRequirements_found {outer inner : Stack} {e : Expr} {requirements : List Requirement}
    (h : dottedRequirements outer inner e = .found requirements) (name : Ident) (receiver fallback : Reqs) :
    dotRequirements outer inner e name receiver fallback = (requirements, true) := by
  simp only [dotRequirements, h]

/-- A refused path requires what its receiver requires, and nothing else. -/
theorem dotRequirements_refused {outer inner : Stack} {e : Expr} {checked : List Located}
    (h : dottedRequirements outer inner e = .refused checked) (name : Ident) (receiver fallback : Reqs) :
    dotRequirements outer inner e name receiver fallback = receiver := by
  simp only [dotRequirements, h]

/-- An undecided selection is no empty classification, whatever the edge's miss route. -/
theorem dotRequirements_stuck {outer inner : Stack} {e : Expr} (h : dottedRequirements outer inner e = .stuck)
    (name : Ident) (receiver fallback : Reqs) :
    dotRequirements outer inner e name receiver fallback = ([], false) := by
  simp only [dotRequirements, h]

/-- An edge whose member name takes an intrinsic miss route collects the same requirements and the same
    completeness flag whatever its fallback requires: it selects a declaration, is refused, is undecided,
    or runs the intrinsic. -/
theorem dotRequirements_intrinsic {name : Ident} (hname : DotMiss.ofName name ≠ .extension) (outer inner : Stack)
    (e : Expr) (receiver fallback₁ fallback₂ : Reqs) :
    dotRequirements outer inner e name receiver fallback₁ = dotRequirements outer inner e name receiver fallback₂ := by
  simp only [dotRequirements, hname, ite_false]

/-- A certain or possible miss whose route is the extension counts the receiver and the fallback. -/
theorem dotRequirements_extension {name : Ident} (hname : DotMiss.ofName name = .extension) {outer inner : Stack}
    {e : Expr} {checked : List Located}
    (h : dottedRequirements outer inner e = .miss checked ∨ dottedRequirements outer inner e = .runtime checked)
    (receiver fallback : Reqs) :
    dotRequirements outer inner e name receiver fallback = Reqs.cat receiver fallback := by
  rcases h with h | h <;> simp only [dotRequirements, h, hname, ite_true]

/-! ## The same facts at the collector -/

/-- The written arguments of a dot edge, absent, empty or not: they count on every route. -/
def argumentRequirements (mode : Mode) (outer inner : Stack) : Option (List Expr) → Reqs
  | none => ([], true)
  | some args => collectExprs mode outer inner args

theorem Reqs.cat_none (a : Reqs) : Reqs.cat a ([], true) = a := by
  simp only [Reqs.cat, List.append_nil, Bool.and_true]

/-- The collector's dot arms, with and without an argument list, at a mode that counts selections. -/
theorem collectExpr_dot {mode : Mode} (hfull : mode.full = true) (outer inner : Stack) (target : Expr) (name : Ident)
    (fallback : Expr) (args : Option (List Expr)) :
    collectExpr mode outer inner (.dotMember target name fallback args) =
      Reqs.cat
        (dotRequirements outer inner (.dotMember target name fallback none) name
          (collectExpr mode outer inner target) (collectExpr mode outer inner fallback))
        (argumentRequirements mode outer inner args) := by
  cases args <;> simp only [collectExpr, hfull, ite_true, argumentRequirements, Reqs.cat_none]

/-- Without `full` every dot edge charges its receiver and its fallback, with its arguments: the
    direct-lexical and the deep fragment (`exposureComplete`, `exposureDeep`) are unchanged. -/
theorem collectExpr_dot_fragment {mode : Mode} (hfull : mode.full = false) (outer inner : Stack) (target : Expr)
    (name : Ident) (fallback : Expr) (args : Option (List Expr)) :
    collectExpr mode outer inner (.dotMember target name fallback args) =
      Reqs.cat (Reqs.cat (collectExpr mode outer inner target) (collectExpr mode outer inner fallback))
        (argumentRequirements mode outer inner args) := by
  cases args <;> simp only [collectExpr, hfull, Bool.false_eq_true, ite_false, argumentRequirements, Reqs.cat_none]

/-- The static selection of an edge does not read its fallback, only its selection weight (the fuel). A stored
    name fallback weighs nothing. -/
theorem dottedRequirements_fallback (outer inner : Stack) (target : Expr) (name : Ident) {fallback₁ fallback₂ : Expr}
    (hweight : weightExpr fallback₁ = weightExpr fallback₂) :
    dottedRequirements outer inner (.dotMember target name fallback₁ none) =
      dottedRequirements outer inner (.dotMember target name fallback₂ none) := by
  have hpath : Expr.staticAliasPath? (.dotMember target name fallback₁ none) =
      Expr.staticAliasPath? (.dotMember target name fallback₂ none) := by
    cases target <;> rfl
  have hfuel : selFuel (inner ++ outer) (.dotMember target name fallback₁ none) =
      selFuel (inner ++ outer) (.dotMember target name fallback₂ none) := by
    simp only [selFuel, weightExpr, hweight]
  simp only [dottedRequirements, hpath, hfuel]

/-- **AN INTRINSIC MISS EXCLUDES THE FALLBACK.** An edge spelled `string`, `Invoke`, `Arguments` or
    `Algorithm` (`DotMiss.ofName`) collects the same requirements and the same completeness flag
    whichever fallback of the same weight the node stores, whatever its receiver turns out to be. -/
theorem collectExpr_dot_intrinsic {mode : Mode} (hfull : mode.full = true) {name : Ident}
    (hname : DotMiss.ofName name ≠ .extension) (outer inner : Stack) (target : Expr) {fallback₁ fallback₂ : Expr}
    (hweight : weightExpr fallback₁ = weightExpr fallback₂) (args : Option (List Expr)) :
    collectExpr mode outer inner (.dotMember target name fallback₁ args) =
      collectExpr mode outer inner (.dotMember target name fallback₂ args) := by
  rw [collectExpr_dot hfull, collectExpr_dot hfull,
    dotRequirements_intrinsic hname outer inner _ _ _ (collectExpr mode outer inner fallback₂)]
  simp only [dotRequirements, dottedRequirements_fallback outer inner target name hweight]

/-- **A REFUSED EDGE EXCLUDES THE FALLBACK.** An edge that production refuses requires what its receiver and its
    written arguments require. Its fallback appears nowhere in the result. -/
theorem collectExpr_dot_refused {mode : Mode} (hfull : mode.full = true) {outer inner : Stack} {target : Expr}
    {name : Ident} {fallback : Expr} {checked : List Located}
    (h : dottedRequirements outer inner (.dotMember target name fallback none) = .refused checked)
    (args : Option (List Expr)) :
    collectExpr mode outer inner (.dotMember target name fallback args) =
      Reqs.cat (collectExpr mode outer inner target) (argumentRequirements mode outer inner args) := by
  rw [collectExpr_dot hfull, dotRequirements_refused h]

/-- **A POSSIBLE EXTENSION KEEPS THE FALLBACK.** An edge that may miss and whose name calls the extension
    requires everything its receiver, its fallback and its written arguments require. -/
theorem collectExpr_dot_extension {mode : Mode} (hfull : mode.full = true) {name : Ident}
    (hname : DotMiss.ofName name = .extension) {outer inner : Stack} {target fallback : Expr} {checked : List Located}
    (h : dottedRequirements outer inner (.dotMember target name fallback none) = .miss checked ∨
      dottedRequirements outer inner (.dotMember target name fallback none) = .runtime checked)
    (args : Option (List Expr)) :
    collectExpr mode outer inner (.dotMember target name fallback args) =
      Reqs.cat (Reqs.cat (collectExpr mode outer inner target) (collectExpr mode outer inner fallback))
        (argumentRequirements mode outer inner args) := by
  rw [collectExpr_dot hfull, dotRequirements_extension hname h]

/-- An edge whose selection is undecided makes its reader's classification incomplete, whatever its name. -/
theorem collectExpr_dot_stuck {mode : Mode} (hfull : mode.full = true) {outer inner : Stack} {target : Expr}
    {name : Ident} {fallback : Expr}
    (h : dottedRequirements outer inner (.dotMember target name fallback none) = .stuck) (args : Option (List Expr)) :
    (collectExpr mode outer inner (.dotMember target name fallback args)).2 = false := by
  rw [collectExpr_dot hfull, dotRequirements_stuck h]
  simp only [Reqs.cat, Bool.false_and]

/-! ## The static step and the evaluator's route decision -/

/-- **THE LAST STEP DECIDES AS `selectDotEdge` DOES.** Over the algorithm the walk located, a step whose
    member is not declared ends the static walk refused exactly where the evaluator's route decision is an
    error, and otherwise as a miss or the runtime link where that decision is the miss route of the
    member's name. A declared member is the selection of both; its access check is judged separately and
    never changes the route (K1-08). -/
theorem walkSteps_missing_route (ctx : EvalCtx) (receiver : Expr) {R : Stack} {fuel : Nat}
    {visited : List (List String)} {c : Located} {container : Hit} {name : Ident}
    (hcontainer : structureOf R false fuel visited c = .found container)
    (hmissing : Algorithm.lookupPropDefAny? container.loc.alg name = none) :
    (∃ error, selectDotEdge ctx receiver name (some container.loc.alg) = .error error ∧
        walkSteps R .value (fuel + 1) visited [name] c = .refused container.trail) ∨
      (selectDotEdge ctx receiver name (some container.loc.alg) = .ok (.miss (DotMiss.ofName name)) ∧
        (walkSteps R .value (fuel + 1) visited [name] c = .miss container.trail ∨
          name = "Algorithm" ∧ walkSteps R .value (fuel + 1) visited [name] c = .runtime container.trail)) := by
  have hprops : lookupPropDefAny?
      (levelOf container.loc.key container.loc.name container.loc.alg).props name = none := hmissing
  cases hbranch : container.loc.alg.conditionalBranchesDefineProperty name with
  | true =>
    refine .inl ⟨Error.localOnlyProperty (openExprName receiver) name .localConditional, ?_, ?_⟩
    · simp [selectDotEdge, hmissing, hbranch]
    · simp [walkSteps, hcontainer, hprops, hbranch]
  | false =>
    refine .inr ⟨?_, ?_⟩
    · simp [selectDotEdge, hmissing, hbranch]
    · by_cases hname : name = "Algorithm"
      · refine .inr ⟨hname, ?_⟩
        subst hname
        simp [walkSteps, hcontainer, hprops, hbranch]
      · refine .inl ?_
        simp [walkSteps, hcontainer, hprops, hbranch, hname]

/-! ## More fuel decides the same

Every walk takes fuel, and a longer path has more of it (`selFuel`). To carry an outcome from an edge
to the edges above it, more fuel must not change a decided outcome. -/

/-- `a` is undecided, or `b` is the same outcome. -/
def Sel.Settles {α : Type} (a b : Sel α) : Prop := a = .stuck ∨ a = b

theorem Sel.Settles.refl {α : Type} (a : Sel α) : a.Settles a := .inr rfl

theorem Sel.Settles.trans {α : Type} {a b c : Sel α} (h : a.Settles b) (k : b.Settles c) : a.Settles c := by
  rcases h with h | h
  · exact .inl h
  · subst h; exact k

theorem Sel.Settles.bind {α β : Type} {a b : Sel α} (h : a.Settles b) {f g : α → Sel β}
    (hf : ∀ x, (f x).Settles (g x)) : (a.bind f).Settles (b.bind g) := by
  rcases h with h | h
  · subst h; exact .inl rfl
  · subst h
    cases a with
    | found x => exact hf x
    | _ => exact .inr rfl

theorem Sel.Settles.after (checked : List Located) {a b : Sel Hit} (h : a.Settles b) :
    (Sel.after checked a).Settles (Sel.after checked b) := by
  rcases h with h | h
  · subst h; exact .inl rfl
  · subst h; exact .inr rfl

theorem Sel.Settles.within (scope : List (Option Nat)) {a b : Sel Hit} (h : a.Settles b) :
    (a.within scope).Settles (b.within scope) := by
  rcases h with h | h
  · subst h; exact .inl rfl
  · subst h; exact .inr rfl

/-- A level's providers: one undecided provider leaves the level undecided, and otherwise each is the same. -/
theorem Sel.Settles.all {α γ : Type} (items : List γ) {f g : γ → Sel α} (h : ∀ x, (f x).Settles (g x)) :
    (Sel.all (items.map f)).Settles (Sel.all (items.map g)) := by
  by_cases hstuck : ∃ x ∈ items, f x = .stuck
  · obtain ⟨x, hx, hfx⟩ := hstuck
    refine .inl ?_
    rw [Sel.all, ite_eq_left]
    exact List.any_eq_true.mpr ⟨f x, List.mem_map_of_mem hx, by rw [hfx]⟩
  · refine .inr (congrArg Sel.all (List.map_congr_left fun x hx => ?_))
    rcases h x with hx' | hx'
    · exact absurd ⟨x, hx, hx'⟩ hstuck
    · exact hx'

/-- More fuel never changes a decided outcome, for the five walks together. -/
theorem walks_settle (R : Stack) : ∀ {fuel more : Nat}, fuel ≤ more →
    (∀ opn visited c, (structureOf R opn fuel visited c).Settles (structureOf R opn more visited c)) ∧
    (∀ w visited S M head steps key, (walkPath R w fuel visited S M head steps key).Settles
      (walkPath R w more visited S M head steps key)) ∧
    (∀ w visited steps c, (walkSteps R w fuel visited steps c).Settles (walkSteps R w more visited steps c)) ∧
    (∀ name S M, (openedAt R fuel name S M).Settles (openedAt R more name S M)) ∧
    (∀ S M levelKey j e, (openProvider R fuel S M levelKey j e).Settles
      (openProvider R more S M levelKey j e)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro more _
    refine ⟨fun opn visited c => ?_, fun _ _ _ _ _ _ _ => .inl rfl, fun w visited steps c => ?_,
      fun _ _ _ => .inl rfl, fun _ _ _ _ _ => .inl rfl⟩
    · cases halg : c.alg with
      | alias _ _ _ _ _ reference =>
        cases reference with
        | true => exact .inl (by simp only [structureOf, halg])
        | false => exact .inr (by cases more <;> simp only [structureOf, halg])
      | _ => exact .inr (by cases more <;> simp only [structureOf, halg])
    · cases steps with
      | nil => exact .inr (by simp only [walkSteps])
      | cons => exact .inl rfl
  | succ fuel ih =>
    intro more hle
    obtain ⟨more, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by omega⟩
    obtain ⟨hstructure, hpath, hsteps, hopened, hprovider⟩ := ih (Nat.le_of_succ_le_succ hle)
    refine ⟨fun opn visited c => ?_, fun w visited S M head steps key => ?_, fun w visited steps c => ?_,
      fun name S M => ?_, fun S M levelKey j e => ?_⟩
    · cases halg : c.alg with
      | alias _ _ _ target _ reference =>
        cases reference with
        | false => exact .inr (by simp only [structureOf, halg])
        | true =>
          simp only [structureOf, halg]
          split
          · exact .refl _
          · split
            · exact .refl _
            · next head steps _ =>
              rcases hpath (if opn then .reference else .value) (c.key :: visited) c.ownScope.1 c.ownScope.2
                head steps (c.key ++ ["#target"]) with h | h
              · rw [h]
                split
                · exact .inl rfl
                · exact .inl rfl
              · rw [h]
                cases walkPath R (if opn then .reference else .value) more (c.key :: visited) c.ownScope.1
                    c.ownScope.2 head steps (c.key ++ ["#target"]) with
                | found v =>
                  have hend := (hstructure opn (c.key :: visited) v.loc).after v.trail
                  simp only
                  split
                  · exact hend
                  · exact hend.within _
                | _ => exact .refl _
      | _ => exact .inr (by simp only [structureOf, halg])
    · simp only [walkPath]
      have hbind : ∀ (a b : Sel Hit), a.Settles b →
          Sel.Settles (match a with
            | .found h => Sel.after h.trail (walkSteps R w fuel visited steps h.loc)
            | other => other)
          (match b with
            | .found h => Sel.after h.trail (walkSteps R w more visited steps h.loc)
            | other => other) := by
        intro a b hab
        rcases hab with h | h
        · subst h; exact .inl rfl
        · subst h
          cases a with
          | found v => exact (hsteps w visited steps v.loc).after _
          | _ => exact .refl _
      refine hbind _ _ ?_
      split
      · split
        · exact .refl _
        · split
          · exact hopened _ _ _
          · exact .refl _
      · split
        · exact .refl _
        · exact .refl _
      · exact .refl _
    · cases steps with
      | nil => exact .inr (by simp only [walkSteps])
      | cons m rest =>
        simp only [walkSteps]
        rcases hstructure (w != .value) visited c with h | h
        · rw [h]; exact .inl rfl
        · rw [h]
          cases structureOf R (w != .value) more visited c with
          | found container =>
            simp only
            split
            · split
              · exact .refl _
              · exact (hsteps w visited rest _).after _
            · exact .refl _
          | _ => exact .refl _
    · cases S with
      | nil => exact .inr (by simp only [openedAt])
      | cons level rest =>
        simp only [openedAt]
        rcases Sel.Settles.all (indexed 0 level.opens) (f := fun x => openProvider R fuel (level :: rest) M level.key x.2 x.1)
          (g := fun x => openProvider R more (level :: rest) M level.key x.2 x.1)
          (fun x => hprovider _ _ _ _ _) with h | h
        · rw [h]; exact .inl rfl
        · rw [h]
          split
          · split
            · exact (hopened name rest (M.drop 1)).bind fun _ => .refl _
            · exact .refl _
            · exact .refl _
          · exact .refl _
          · exact .refl _
    · simp only [openProvider]
      refine Sel.Settles.bind ?_ fun h => ((hstructure true [] h.loc).after h.trail).bind fun _ => .refl _
      split
      · exact .refl _
      · split
        · exact .refl _
        · exact hpath _ _ _ _ _ _ _

/-! ## A refused step refuses every edge above it -/

theorem Sel.after_eq_refused {checked reached : List Located} {s : Sel Hit} (h : Sel.after checked s = .refused reached) :
    ∃ later, s = .refused later ∧ reached = checked ++ later := by
  cases s with
  | refused later => exact ⟨later, rfl, by simpa only [Sel.after, Sel.refused.injEq, eq_comm] using h⟩
  | _ => simp only [Sel.after, reduceCtorEq] at h

/-- Steps written after a refused step are never walked. -/
theorem walkSteps_append_refused (R : Stack) (w : Walk) (visited : List (List String)) (above : List Ident) :
    ∀ (steps : List Ident) (fuel : Nat) (c : Located) (checked : List Located),
      walkSteps R w fuel visited steps c = .refused checked →
        walkSteps R w fuel visited (steps ++ above) c = .refused checked := by
  intro steps
  induction steps with
  | nil => intro fuel c checked h; simp only [walkSteps, reduceCtorEq] at h
  | cons m rest ih =>
    intro fuel c checked h
    cases fuel with
    | zero => simp only [walkSteps, reduceCtorEq] at h
    | succ fuel =>
      simp only [walkSteps, List.cons_append] at h ⊢
      cases hcontainer : structureOf R (w != .value) fuel visited c with
      | found container =>
        rw [hcontainer] at h
        simp only at h ⊢
        split at h
        · split at h
          · simp only [reduceCtorEq] at h
          · next hpublic =>
            obtain ⟨later, hrest, hreached⟩ := Sel.after_eq_refused h
            rw [ite_eq_right hpublic, ih fuel _ later hrest, hreached]
            rfl
        · exact h
      | _ => rw [hcontainer] at h; exact h

theorem walkPath_append_refused (R : Stack) (w : Walk) (fuel : Nat) (visited : List (List String)) (S : Stack)
    (M : List (Option Nat)) (head : Expr) (steps above : List Ident) (key : List String) (checked : List Located)
    (h : walkPath R w fuel visited S M head steps key = .refused checked) :
    walkPath R w fuel visited S M head (steps ++ above) key = .refused checked := by
  cases fuel with
  | zero => simp only [walkPath, reduceCtorEq] at h
  | succ fuel =>
    simp only [walkPath] at h ⊢
    split at h
    · next start hstart =>
      obtain ⟨later, hsteps, hreached⟩ := Sel.after_eq_refused h
      rw [walkSteps_append_refused R w visited above steps fuel _ later hsteps, hreached]
      rfl
    · exact h

/-- **A REFERENCE KEEPS ITS TARGET'S STOP**, whatever its row. When production refuses the target walk of a
    transparent reference, it refuses every path that steps through the reference, at the same point. -/
theorem walkSteps_refused_reference {R : Stack} {fuel : Nat} {visited : List (List String)} {c : Located}
    {parent : Option ScopeCtx} {opens : List Expr} {props : List PropDef} {target : Expr}
    {id : Option PropertyIdentity} (halg : c.alg = .alias parent opens props target id true)
    (hcycle : visited.contains c.key = false) {head : Expr} {steps : List Ident}
    (hpath : Expr.staticAliasPath? target = some (head, steps)) {checked : List Located}
    (h : walkPath R .value fuel (c.key :: visited) c.ownScope.1 c.ownScope.2 head steps (c.key ++ ["#target"]) =
      .refused checked) (step : Ident) (above : List Ident) :
    walkSteps R .value (fuel + 2) visited (step :: above) c = .refused (checked.map (Located.within c.ownScope.2)) := by
  simp only [walkSteps, bne_self_eq_false, structureOf, halg, hcycle, hpath, h, Sel.within, Bool.false_eq_true, ite_false]

theorem weightExpr_le_above (e : Expr) (name : Ident) (fallback : Expr) :
    weightExpr e ≤ weightExpr (.dotMember e name fallback none) := by
  simp only [weightExpr]; omega

theorem selFuel_mono (R : Stack) {e above : Expr} (h : weightExpr e ≤ weightExpr above) : selFuel R e ≤ selFuel R above := by
  simp only [selFuel]
  have hn : (R.map fun level => weightProps level.props + weightExprs level.opens + 1).sum + weightExpr e + 2 ≤
      (R.map fun level => weightProps level.props + weightExprs level.opens + 1).sum + weightExpr above + 2 := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hn) hn) 16

/-- **CONTINUATION ABOVE A REFUSED STEP.** Once production refuses an edge, it refuses the argumentless
    edge written on it, each at its own fuel: `Fam.Hidden.Q` ends where `Fam.Hidden` ends. -/
theorem dottedRequirements_refused_above {outer inner : Stack} {target : Expr} {name : Ident} {fallback : Expr}
    {checked : List Located}
    (h : dottedRequirements outer inner (.dotMember target name fallback none) = .refused checked)
    (name' : Ident) (fallback' : Expr) :
    dottedRequirements outer inner (.dotMember (.dotMember target name fallback none) name' fallback' none) =
      .refused checked := by
  have hpath : Expr.staticAliasPath? (.dotMember (.dotMember target name fallback none) name' fallback' none) =
      (Expr.staticAliasPath? (.dotMember target name fallback none)).map fun path => (path.1, path.2 ++ [name']) := rfl
  simp only [dottedRequirements] at h ⊢
  rw [hpath]
  cases hstatic : Expr.staticAliasPath? (.dotMember target name fallback none) with
  | none => rw [hstatic] at h; simp only [reduceCtorEq] at h
  | some path =>
    obtain ⟨head, steps⟩ := path
    rw [hstatic] at h
    simp only [Option.map_some] at h ⊢
    have hwalk : walkPath (inner ++ outer) .value (selFuel (inner ++ outer) (.dotMember target name fallback none)) []
        (inner ++ outer) (readerMap (inner ++ outer) 0) head steps (stackKey (inner ++ outer) ++ ["#block"]) =
          .refused checked := by
      revert h
      cases walkPath (inner ++ outer) .value (selFuel (inner ++ outer) (.dotMember target name fallback none)) []
        (inner ++ outer) (readerMap (inner ++ outer) 0) head steps (stackKey (inner ++ outer) ++ ["#block"]) with
      | refused reached => intro h; simpa only [Sel.bind, Sel.refused.injEq] using h
      | _ => intro h; simp only [Sel.bind, reduceCtorEq] at h
    have hmore := (walks_settle (inner ++ outer) (selFuel_mono (inner ++ outer)
      (weightExpr_le_above (.dotMember target name fallback none) name' fallback'))).2.1 .value []
        (inner ++ outer) (readerMap (inner ++ outer) 0) head steps (stackKey (inner ++ outer) ++ ["#block"])
    rw [hwalk] at hmore
    rcases hmore with hmore | hmore
    · simp only [reduceCtorEq] at hmore
    · rw [walkPath_append_refused _ _ _ _ _ _ _ _ [name'] _ checked hmore.symm]
      rfl

/-- The argumentless edges `above`, innermost first, written on the receiver `e` (`e.a.b…`), each with the
    fallback it stores. -/
def edgesAbove (e : Expr) (above : List (Ident × Expr)) : Expr :=
  above.foldl (fun receiver edge => .dotMember receiver edge.1 edge.2 none) e

/-- **NO EDGE ABOVE A REFUSED STEP ADDS A DEPENDENCY.** However many edges are written on a refused one,
    and whatever their names and fallbacks, the chain requires exactly what the refused step's receiver
    requires. -/
theorem collectExpr_edgesAbove_refused {mode : Mode} (hfull : mode.full = true) {outer inner : Stack}
    (above : List (Ident × Expr)) : ∀ {target : Expr} {name : Ident} {fallback : Expr} {checked : List Located},
    dottedRequirements outer inner (.dotMember target name fallback none) = .refused checked →
      collectExpr mode outer inner (edgesAbove (.dotMember target name fallback none) above) =
        collectExpr mode outer inner target := by
  induction above with
  | nil =>
    intro target name fallback checked h
    simpa only [edgesAbove, List.foldl_nil, argumentRequirements, Reqs.cat_none] using
      collectExpr_dot_refused hfull h none
  | cons edge rest ih =>
    intro target name fallback checked h
    have hstep := ih (dottedRequirements_refused_above h edge.1 edge.2)
    have hbase : collectExpr mode outer inner (.dotMember target name fallback none) =
        collectExpr mode outer inner target := by
      simpa only [argumentRequirements, Reqs.cat_none] using collectExpr_dot_refused hfull h none
    simpa only [edgesAbove, List.foldl_cons, hbase] using hstep

/-! ## One decision for the report and for the charge -/

/-- Where the never-passing judgment's walk reports a step declared only inside clause branches
    (`stepSelections`, the reason `branchOnly`), the collector's walk of the same steps is refused: the read
    is reported and no fallback at or above it is charged. -/
theorem walkSteps_refused_of_branchOnly (R : Stack) (m : Ident) :
    ∀ (steps : List Ident) (fuel : Nat) (c : Located), .branchOnly m ∈ stepSelections R fuel steps c →
      ∃ checked, walkSteps R .value fuel [] steps c = .refused checked := by
  intro steps
  induction steps with
  | nil => intro fuel c h; simp only [stepSelections, List.not_mem_nil] at h
  | cons step rest ih =>
    intro fuel c h
    cases fuel with
    | zero => simp only [stepSelections, List.not_mem_nil] at h
    | succ fuel =>
      simp only [stepSelections] at h
      simp only [walkSteps, bne_self_eq_false]
      cases hcontainer : structureOf R false fuel [] c with
      | found container =>
        rw [hcontainer] at h
        simp only at h ⊢
        split at h
        · next p _ =>
          rcases List.mem_cons.mp h with h | h
          · simp only [reduceCtorEq] at h
          · obtain ⟨checked, hrest⟩ := ih fuel _ h
            refine ⟨container.trail ++ [memberOf R container.loc p] ++ checked, ?_⟩
            simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, hrest, Sel.after]
        · split at h
          · next hbranch => exact ⟨container.trail, by simp only [hbranch, decide_true, Bool.true_and, ite_true]⟩
          · simp only [List.not_mem_nil] at h
      | _ => rw [hcontainer] at h; simp only [List.not_mem_nil] at h

end KatLang.NavigationSourceDomain

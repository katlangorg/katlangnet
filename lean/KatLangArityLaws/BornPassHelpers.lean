import KatLangArityLaws.BornPassBounds

open KatLang KatLang.EvaluatorCore
open KatLang.CallPlan (bind_run map_run get_run pure_run modify_run throw_run lift_run evalAttempt_run)

/-!
# Born-cell pass: loops, selection, spread layers and the alias binding cell (ledger E-18.11, E-5)

`AddressInvariantHelpers.lean` over the combined triple, for the helpers the bodies outside
`HeapInsertionCellsBorn.Covered` run: the loop combinators, the numeric folds, the ordered selection loop and its
readers, row formation, the positional collection view, spread peeling, the two field writes that hold no scope
level (`aliasCells`, `tickCounter`), the binding cell of a runtime-target alias and the value view's cell.
-/

namespace KatLang.BornPass

open KatLang.HeapInsertionCellsBorn (Reached Grows GMono BSound bnd Bnd shapeBnd)
open KatLang.HeapInsertionProbeSettles (CellsBorn BornSusp BExpr BExprs BAlg BCtx BScope BChain BProps boundLevel)

section WithAliases
variable [AliasDomain]

macro_rules | `(tactic| bp_mono_atom $g) => `(tactic| exact KatLang.AddressInvariant.OptRowsV.mono (KatLang.BornPass.growsHeap $g) ‹_›)

theorem CSound.forIn_true {α β : Type} {P : EvalState → Prop} (xs : List α) (init : β)
    {f : α → β → EvalM (ForInStep β)} (hf : ∀ a b, CSound P (f a b) (fun _ _ => True)) :
    CSound P (forIn xs init f) (fun _ _ => True) := by
  intro hp
  suffices ∀ (as' : List α) (b : β) (hh : ∃ bs, bs ++ as' = xs),
      BSound P (List.forIn'.loop xs (fun a _ b => f a b) as' b hh) (fun _ _ => True) from
    this xs init ⟨[], rfl⟩
  intro as'
  induction as' with
  | nil => intro b hh; unfold List.forIn'.loop; exact CSound.pure _ (fun _ _ => trivial) hp
  | cons a rest ih =>
    intro b hh
    unfold List.forIn'.loop
    refine CSound.bind (hf a b) PMono.true (fun r => ?_) hp
    intro hp'
    cases r with
    | done b' => exact CSound.pure _ (fun _ _ => trivial) hp'
    | yield b' =>
      intro s vs ps
      exact ih b' _ s vs ps.1

theorem CSound.forM_true {α : Type} {P : EvalState → Prop} (xs : List α) {f : α → EvalM PUnit}
    (hf : ∀ a, CSound P (f a) (fun _ _ => True)) : CSound P (xs.forM f) (fun _ _ => True) := by
  induction xs with
  | nil => unfold List.forM; exact CSound.pure _ (fun _ _ => trivial)
  | cons x rest ih =>
    unfold List.forM
    intro hp
    refine CSound.bind (hf x) PMono.true (fun _ => ?_) hp
    intro hp' s vs ps
    exact ih hp s vs ps.1

theorem CSound.foldlM_true {α β : Type} {P : EvalState → Prop} {f : β → α → EvalM β}
    (hf : ∀ b a, CSound P (f b a) (fun _ _ => True)) (xs : List α) (init : β) :
    CSound P (xs.foldlM f init) (fun _ _ => True) := by
  induction xs generalizing init with
  | nil => unfold List.foldlM; exact CSound.pure _ (fun _ _ => trivial)
  | cons x rest ih =>
    unfold List.foldlM
    intro hp
    refine CSound.bind (hf init x) PMono.true (fun b => ?_) hp
    intro hp' s vs ps
    exact ih b hp s vs ps.1

attribute [bp_spec] CSound.forIn_true CSound.forM_true CSound.foldlM_true CSound.mapM_true

theorem collectSingleAtomicNumbers_aux {P : EvalState → Prop} (_hP : GMono P) (b : Builtin) (index : Nat)
    (items : List Result) : CSound P (collectSingleAtomicNumbers b index items) (fun _ _ => True) := by
  induction items generalizing index with
  | nil => unfold collectSingleAtomicNumbers; bp_tac
  | cons i rest ih => unfold collectSingleAtomicNumbers; bp_tac

theorem collectSingleAtomicNumbers_spec {P : EvalState → Prop} {b : Builtin} {index : Nat}
    {items : List Result} : CSound P (collectSingleAtomicNumbers b index items) (fun _ _ => True) :=
  fun hP => collectSingleAtomicNumbers_aux hP b index items hP

theorem minLoop_aux {P : EvalState → Prop} (_hP : GMono P) (numbers : List Int) (current : Int) :
    CSound P (evalMinCounted.minLoop numbers current) (fun _ _ => True) := by
  induction numbers generalizing current with
  | nil => unfold evalMinCounted.minLoop; bp_tac
  | cons n rest ih => unfold evalMinCounted.minLoop; bp_tac

theorem maxLoop_aux {P : EvalState → Prop} (_hP : GMono P) (numbers : List Int) (current : Int) :
    CSound P (evalMaxCounted.maxLoop numbers current) (fun _ _ => True) := by
  induction numbers generalizing current with
  | nil => unfold evalMaxCounted.maxLoop; bp_tac
  | cons n rest ih => unfold evalMaxCounted.maxLoop; bp_tac

theorem minLoop_spec {P : EvalState → Prop} {numbers : List Int} {current : Int} :
    CSound P (evalMinCounted.minLoop numbers current) (fun _ _ => True) := fun hP => minLoop_aux hP numbers current hP
theorem maxLoop_spec {P : EvalState → Prop} {numbers : List Int} {current : Int} :
    CSound P (evalMaxCounted.maxLoop numbers current) (fun _ _ => True) := fun hP => maxLoop_aux hP numbers current hP

attribute [bp_spec] collectSingleAtomicNumbers_spec minLoop_spec maxLoop_spec

/-- The ONE ordered selection loop: a sound selector demand at each valid supplied cell and a sound
    position read at every index give valid selected values. The readers `selectWith`,
    `selectViewWith` and `selectPositionsWith` are its specializations. -/
theorem selectMany_aux {P : EvalState → Prop} (hP : GMono P) {demand : Nat → EvalM Result}
    {atIndex : Nat → EvalM Result}
    (hd : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demand a) (fun r h => RV h r))
    (ha : ∀ n, CSound P (atIndex n) (fun r h => RV h r))
    {cells : List Nat} (hreq : ∀ h, P h → ValidAddresses h cells) :
    CSound P (selectMany demand atIndex cells) (fun xs h => RLV h xs) := by
  induction cells with
  | nil => unfold selectMany; bp_tac
  | cons c rest ih =>
    have ih' := ih (fun h ph b m => hreq h ph b (List.mem_cons_of_mem _ m))
    clear ih
    unfold selectMany selectorIndex; bp_tac

theorem selectWith_aux {P : EvalState → Prop} (hP : GMono P) {demand : Nat → EvalM Result}
    {receiver : Result} (hd : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demand a) (fun r h => RV h r))
    {cells : List Nat} (hreq : ∀ h, P h → RV h receiver ∧ ValidAddresses h cells) :
    CSound P (selectWith demand receiver cells) (fun xs h => RLV h xs) :=
  selectMany_aux hP hd (fun _ => by unfold selectAt; bp_tac) (fun h ph => (hreq h ph).2)

theorem selectWith_spec {P : EvalState → Prop} {demand : Nat → EvalM Result} {receiver : Result}
    {cells : List Nat} (hd : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demand a) (fun r h => RV h r))
    (hreq : ∀ h, P h → RV h receiver ∧ ValidAddresses h cells) :
    CSound P (selectWith demand receiver cells) (fun xs h => RLV h xs) :=
  fun hP => selectWith_aux hP hd hreq hP

theorem selectViewWith_aux {P : EvalState → Prop} (hP : GMono P) {demand : Nat → EvalM Result}
    {cellsOf : EvalM (List NeedSupply.Sourced)} {demandCell : Nat → EvalM Result}
    (hd : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demand a) (fun r h => RV h r))
    (hc : CSound P cellsOf (fun xs h => ValidSourced h xs))
    (hdc : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demandCell a) (fun r h => RV h r))
    {selectors : List Nat} (hreq : ∀ h, P h → ValidAddresses h selectors) :
    CSound P (selectViewWith demand cellsOf demandCell selectors) (fun xs h => RLV h xs) :=
  selectMany_aux hP hd (fun _ => by bp_tac) hreq

theorem selectViewWith_spec {P : EvalState → Prop} {demand : Nat → EvalM Result}
    {cellsOf : EvalM (List NeedSupply.Sourced)} {demandCell : Nat → EvalM Result} {selectors : List Nat}
    (hd : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demand a) (fun r h => RV h r))
    (hc : CSound P cellsOf (fun xs h => ValidSourced h xs))
    (hdc : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demandCell a) (fun r h => RV h r))
    (hreq : ∀ h, P h → ValidAddresses h selectors) :
    CSound P (selectViewWith demand cellsOf demandCell selectors) (fun xs h => RLV h xs) :=
  fun hP => selectViewWith_aux hP hd hc hdc hreq hP

theorem formLeftToRight_aux {P : EvalState → Prop} (hP : GMono P) {form : Expr → EvalM (List Result)}
    (hf : ∀ e, CSound (fun h => P h ∧ Bd h e) (form e) (fun xs h => RLV h xs)) (rows : List Expr)
    (hreq : ∀ h, P h → Bd h rows) :
    CSound P (OutputRows.formLeftToRight form rows) (fun xs h => RLV h xs) := by
  induction rows with
  | nil => unfold OutputRows.formLeftToRight; bp_tac
  | cons e rest ih =>
    have ih' := ih (fun h ph x hx => hreq h ph x (List.mem_cons_of_mem _ hx))
    clear ih
    unfold OutputRows.formLeftToRight; bp_tac

theorem formLeftToRight_spec {P : EvalState → Prop} {form : Expr → EvalM (List Result)}
    {rows : List Expr} (hf : ∀ e, CSound (fun h => P h ∧ Bd h e) (form e) (fun xs h => RLV h xs))
    (hreq : ∀ h, P h → Bd h rows) :
    CSound P (OutputRows.formLeftToRight form rows) (fun xs h => RLV h xs) :=
  fun hP => formLeftToRight_aux hP hf rows hreq hP

theorem discover_aux {P : EvalState → Prop} (hP : GMono P) {form : Expr → EvalM (List Result)}
    (hf : ∀ e, CSound (fun h => P h ∧ Bd h e) (form e) (fun xs h => RLV h xs)) (rows : List Expr)
    (hreq : ∀ h, P h → Bd h rows) :
    CSound P (WhileRound.discover form rows) (fun r h => AddressInvariant.OptRowsV h.needs r ∧ Bd h r) := by
  induction rows with
  | nil => unfold WhileRound.discover; bp_tac
  | cons e rest ih =>
    have ih' := ih (fun h ph x hx => hreq h ph x (List.mem_cons_of_mem _ hx))
    clear ih
    unfold WhileRound.discover; bp_tac

theorem discover_spec {P : EvalState → Prop} {form : Expr → EvalM (List Result)}
    {rows : List Expr} (hf : ∀ e, CSound (fun h => P h ∧ Bd h e) (form e) (fun xs h => RLV h xs))
    (hreq : ∀ h, P h → Bd h rows) :
    CSound P (WhileRound.discover form rows) (fun r h => AddressInvariant.OptRowsV h.needs r ∧ Bd h r) :=
  fun hP => discover_aux hP hf rows hreq hP

attribute [bp_spec] selectWith_spec selectViewWith_spec formLeftToRight_spec discover_spec

theorem collectionPositions_spec {P : EvalState → Prop} {demand : Nat → EvalM CountedResult}
    {b : Builtin} {value : Result} (hd : DemandSpec demand) (hreq : ∀ h, P h → RV h value) :
    CSound P (collectionPositions demand b value) (fun rs h => RLV h rs) := by
  unfold collectionPositions; bp_tac

attribute [bp_spec] collectionPositions_spec

/-- Postfix selection over positions read on demand: the selected positions are valid values. -/
theorem selectPositions_aux {P : EvalState → Prop} (hP : GMono P) {demand : Nat → EvalM Result}
    {need : Nat → EvalM CountedResult} {receiver : Result}
    (hd : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demand a) (fun r h => RV h r)) (hn : DemandSpec need)
    {cells : List Nat} (hreq : ∀ h, P h → RV h receiver ∧ ValidAddresses h cells) :
    CSound P
      (selectPositionsWith demand
        (fun n => do pure (<- discoveredPositions need (some (n + 1)) receiver)[n]?)
        (forcePosition need) cells) (fun xs h => RLV h xs) :=
  selectMany_aux hP hd (fun _ => by bp_tac) (fun h ph => (hreq h ph).2)

theorem selectPositions_spec {P : EvalState → Prop} {demand : Nat → EvalM Result}
    {need : Nat → EvalM CountedResult} {receiver : Result} {cells : List Nat}
    (hd : ∀ a, CSound (fun h => P h ∧ a < h.needs.size) (demand a) (fun r h => RV h r)) (hn : DemandSpec need)
    (hreq : ∀ h, P h → RV h receiver ∧ ValidAddresses h cells) :
    CSound P
      (selectPositionsWith demand
        (fun n => do pure (<- discoveredPositions need (some (n + 1)) receiver)[n]?)
        (forcePosition need) cells) (fun xs h => RLV h xs) :=
  fun hP => selectPositions_aux hP hd hn hreq hP

/-- The written stars of a spread peeled over levels read on demand: the value the last star
    opens is valid. -/
theorem peelSpreadLayers_valid {need : Nat → EvalM CountedResult} (hn : DemandSpec need) :
    ∀ (n : Nat) (value : Result),
      CSound (fun h => RV h value) (peelSpreadLayers (forceLevel need) n value) (fun r h => RV h r.2) := by
  intro n
  induction n with
  | zero => intro value; unfold peelSpreadLayers; bp_tac
  | succ n ih => intro value; unfold peelSpreadLayers; bp_tac

theorem peelSpreadLayers_spec {P : EvalState → Prop} {need : Nat → EvalM CountedResult} {n : Nat}
    {value : Result} (hn : DemandSpec need) (hreq : ∀ h, P h → RV h value) :
    CSound P (peelSpreadLayers (forceLevel need) n value) (fun r h => RV h r.2) :=
  CSound.weaken (peelSpreadLayers_valid hn n value) hreq (by bp_hmono) (fun _ _ v => v)

attribute [bp_spec] selectPositions_spec peelSpreadLayers_spec

end WithAliases

/-- **The `aliasCells` write point**: an address, no scope level. -/
theorem CSound.modify_aliasCells {P : EvalState → Prop} {key : AliasBindingCellKey} {a : Nat}
    (hreq : ∀ h, P h → a < h.needs.size) :
    CSound P (modify fun s => { s with aliasCells := (key, a) :: s.aliasCells } : EvalM Unit)
      (fun _ _ => True) := by
  intro _ s vs ps
  rw [modify_run]
  exact ⟨⟨AddressInvariant.inv_aliasCell vs.inv key a (hreq _ ps), fun a c h => vs.born a c h,
    (fun a c h => vs.stored a c h), fun _ _ => trivial⟩, grows_of_fields rfl rfl, fun _ _ => trivial⟩

section WithAliases
variable [AliasDomain]

/-- **The `tickCounter` write point** (`runTick`): the counter holds no address and no scope level. -/
theorem CSound.modify_tickCounter {P : EvalState → Prop} :
    CSound P (modify fun s => { s with tickCounter := s.tickCounter + 1 } : EvalM Unit)
      (fun _ _ => True) := by
  intro _ s vs _
  rw [modify_run]
  exact ⟨reached_of_fields vs rfl rfl rfl rfl, grows_of_fields rfl rfl, fun _ _ => trivial⟩

attribute [bp_spec] CSound.modify_aliasCells CSound.modify_tickCounter

/-- **The binding cell of a runtime-target alias** (`HeapInsertionCellsBorn.aliasBindingCell_allowed`). -/
theorem aliasBindingCell_allowed_spec {P : EvalState → Prop} {p : Option ScopeCtx} {op : List Expr}
    {pr : List PropDef} {id : Option PropertyIdentity} {r : Bool} {target : Expr} {ctx : EvalCtx}
    (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h (.alias p op pr target id r : Algorithm)) :
    CSound P (aliasBindingCell (.alias p op pr target id r) target ctx) (fun a h => a < h.needs.size) :=
  fun _ => HeapInsertionCellsBorn.aliasBindingCell_allowed
    (fun s ps => ⟨(hreq s ps).1.1, (hreq s ps).2,
      (AliasDomain.row_iff.mp (hreq s ps).2.2.2.2).1, (hreq s ps).1.2⟩)
    (fun s ps => by
      show AliasDomain.allows id (!(!r))
      rw [Bool.not_not]
      exact (AliasDomain.row_iff.mp (hreq s ps).2.2.2.2).2)

attribute [bp_spec] aliasBindingCell_allowed_spec

end WithAliases

theorem aliasBindingCell_spec {P : EvalState → Prop} {wired : Algorithm} {target : Expr}
    {ctx : EvalCtx} (hreq : ∀ h, P h → ValidCtx h ctx ∧ Bd h wired ∧ Bd h target) :
    CSound P (aliasBindingCell wired target ctx) (fun a h => a < h.needs.size) :=
  fun _ => HeapInsertionCellsBorn.aliasBindingCell_bsound
    (fun s ps => ⟨(hreq s ps).1.1, (hreq s ps).2.1, (hreq s ps).2.2, (hreq s ps).1.2⟩)

attribute [bp_spec] aliasBindingCell_spec

section WithAliases
variable [AliasDomain]

/-- **The value view's cell** (`valueViewCell?`): a READ of a recorded alias binding cell. -/
theorem valueViewCell_spec {P : EvalState → Prop} {a : Algorithm} {ctx : EvalCtx} :
    CSound P (valueViewCell? a ctx) (fun o h => OptAddr h o) := by
  intro _ s vs _
  unfold valueViewCell?
  split
  · rw [EvalM.bind_runState, get_run]
    dsimp only
    cases hk : recordedCarrier? _ s.aliasCells with
    | none => exact ⟨vs, Grows.refl _, fun x hx => by cases hx; exact AddressInvariant.OptAddr.nil⟩
    | some carrier =>
      simp only [Option.bind_some]
      cases hl : lookupAliasCell (aliasBindingCellKey _ ctx s) s.aliasCells with
      | none => exact ⟨vs, Grows.refl _, fun x hx => by cases hx; exact AddressInvariant.OptAddr.nil⟩
      | some address =>
        have ha : address < s.needs.size := AddressInvariant.GotV.aliasCell ⟨vs.inv, Nat.le_refl _⟩ hl
        exact ⟨vs, Grows.refl _, fun x hx => by cases hx; exact AddressInvariant.OptAddr.mk ha⟩
  · exact ⟨vs, Grows.refl _, fun x hx => by cases hx; exact AddressInvariant.OptAddr.nil⟩

attribute [bp_spec] valueViewCell_spec

end WithAliases
end KatLang.BornPass

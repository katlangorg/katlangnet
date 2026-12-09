import KatLang

open KatLang

/-!
# E-6: the raw admission check refuses an activated host level as misplaced

The incoming check `checkIncomingProgram` (owner decision of 2026-12-07, option 2) refuses a program
as received when it holds an activated host level (`Expr.holdsActivatedHostLevel`): a scope level
whose identity slot holds a host-scope token, `PropertyIdentity.host`, and that also carries a runtime
activation. Its documentation and `HostActivationAdmission` say that this is the violation the raw
admission check `checkProgramAdmission` reports on the tree as received. That module pins one tree.
This module proves the claim for every tree:

* **The scan never clears its flag** (§ 1). Every step of the host provenance scan
  (`scanHostProvenanceExpr` and its companions) ends misplaced when it starts misplaced
  (`keeps_expr`, `keeps_algorithm`, `keeps_scope`, `keeps_property`).
* **The scan raises its flag** (§ 2). On a tree that holds an activated host level, the scan ends
  misplaced from every start (`raisesIf_expr`): it reads every part the predicate reads, and
  `HostProvenanceScan.level` marks a host level that carries an activation as misplaced.
* **The checks** (§ 3). On such a tree the host provenance check is `hostMisplaced`
  (`hostProvenanceViolation_of_holds`), so the raw admission check refuses the tree with
  `hostMisplaced` before any later rule (`checkProgramAdmission_of_holds`), and so does the
  algorithm-level check (`checkAlgorithmAdmission_of_holds`). Every refusal of the incoming check is
  the raw check's refusal of the same tree (`checkProgramAdmission_of_incoming`).
* **Precedence** (§ 4). One tree has four defects, each reported by a different rule of the raw
  check: an activated host level, an incoherent host token, the internal materializer and a
  property with an explicit parameter and no output. The raw check reports `hostMisplaced`, and
  removing the defects one at a time exposes each later violation in the order of
  `checkProgramAdmission`. The identified tree has lost the activation and is refused for its
  incoherent token; the public run refuses the received tree as misplaced.

The converse does not hold: a host token on an algorithm or a property is misplaced too, with no
activated host level (§ 4, `hostOnAlgorithm`). The claim concerns the tree as received:
identification gives every scope level no activation, so the public run makes the incoming check
before identification (`withAdmittedProgram`).
-/

namespace KatLang.HostActivationRawCheck

/-! ## 1. The scan never clears its flag -/

/-- A scan step KEEPS the misplaced flag: from a state that has it, it ends with it. -/
def Keeps (m : StateM HostProvenanceScan PUnit) : Prop :=
  ∀ s : HostProvenanceScan, s.misplaced = true → (m.run s).2.misplaced = true

/-- A scan step RAISES the misplaced flag: from every state, it ends with it. -/
def Raises (m : StateM HostProvenanceScan PUnit) : Prop :=
  ∀ s : HostProvenanceScan, (m.run s).2.misplaced = true

theorem run_bind (m : StateM HostProvenanceScan PUnit) (f : PUnit → StateM HostProvenanceScan PUnit)
    (s : HostProvenanceScan) : (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := rfl

theorem keeps_pure : Keeps (pure ()) := fun _ h => h

theorem keeps_bind {m : StateM HostProvenanceScan PUnit} {f : PUnit → StateM HostProvenanceScan PUnit}
    (hm : Keeps m) (hf : ∀ u, Keeps (f u)) : Keeps (m >>= f) := by
  intro s h; rw [run_bind]; exact hf _ _ (hm s h)

theorem raises_bind_left {m : StateM HostProvenanceScan PUnit} {f : PUnit → StateM HostProvenanceScan PUnit}
    (hm : Raises m) (hf : ∀ u, Keeps (f u)) : Raises (m >>= f) := by
  intro s; rw [run_bind]; exact hf _ _ (hm s)

theorem raises_bind_right {m : StateM HostProvenanceScan PUnit} {f : PUnit → StateM HostProvenanceScan PUnit}
    (_hm : Keeps m) (hf : ∀ u, Raises (f u)) : Raises (m >>= f) := by
  intro s; rw [run_bind]; exact hf _ _

theorem keeps_forM {α : Type} (l : List α) (f : α → StateM HostProvenanceScan PUnit)
    (h : ∀ x ∈ l, Keeps (f x)) : Keeps (l.forM f) := by
  induction l with
  | nil => exact keeps_pure
  | cons x rest ih =>
    show Keeps (f x >>= fun _ => rest.forM f)
    exact keeps_bind (h x (by simp)) fun _ => ih fun y hy => h y (by simp [hy])

theorem raises_forM {α : Type} (l : List α) (f : α → StateM HostProvenanceScan PUnit)
    (h : ∀ x ∈ l, Keeps (f x)) (hr : ∃ x ∈ l, Raises (f x)) : Raises (l.forM f) := by
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := hr; cases hx
  | cons x rest ih =>
    show Raises (f x >>= fun _ => rest.forM f)
    obtain ⟨y, hy, hry⟩ := hr
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact raises_bind_left hry fun _ => keeps_forM rest f fun z hz => h z (by simp [hz])
    · exact raises_bind_right (h x (by simp)) fun _ =>
        ih (fun z hz => h z (by simp [hz])) ⟨y, hy', hry⟩

theorem keeps_modify_misplaced :
    Keeps (modify fun scan : HostProvenanceScan => { scan with misplaced := true }) := fun _ _ => rfl

theorem raises_modify_misplaced :
    Raises (modify fun scan : HostProvenanceScan => { scan with misplaced := true }) := fun _ => rfl

/-- Recording a host level keeps the flag. -/
theorem keeps_level (scope : ScopeCtx) (token : Nat) : Keeps (modify (HostProvenanceScan.level scope token)) := by
  intro s h
  show (HostProvenanceScan.level scope token s).misplaced = true
  cases scope with
  | mk parent params opens props output branches activation id =>
    simp only [HostProvenanceScan.level]
    split <;> (try split) <;> simp [h]

/-- Recording a host level that carries an activation raises the flag. -/
theorem raises_level (scope : ScopeCtx) (token : Nat) (h : scope.activation.isSome = true) :
    Raises (modify (HostProvenanceScan.level scope token)) := by
  intro s
  show (HostProvenanceScan.level scope token s).misplaced = true
  cases scope with
  | mk parent params opens props output branches activation id =>
    simp only [ScopeCtx.activation] at h
    simp only [HostProvenanceScan.level]
    split <;> (try split) <;> simp [h]

theorem keeps_forM_attach {α : Type} (l : List α) (f : {x // x ∈ l} → StateM HostProvenanceScan PUnit)
    (h : ∀ x (hx : x ∈ l), Keeps (f ⟨x, hx⟩)) : Keeps (l.attach.forM f) :=
  keeps_forM _ _ fun ⟨x, hx⟩ _ => h x hx

theorem raises_forM_attach {α : Type} (l : List α) (f : {x // x ∈ l} → StateM HostProvenanceScan PUnit)
    (h : ∀ x (hx : x ∈ l), Keeps (f ⟨x, hx⟩)) (hr : ∃ x, ∃ hx : x ∈ l, Raises (f ⟨x, hx⟩)) :
    Raises (l.attach.forM f) := by
  obtain ⟨x, hx, hrx⟩ := hr
  exact raises_forM _ _ (fun ⟨y, hy⟩ _ => h y hy) ⟨⟨x, hx⟩, List.mem_attach _ _, hrx⟩

/-- One step of a keeps proof: a `pure`, a flag write, a bind, a loop or a branch. -/
macro "keeps_step" : tactic => `(tactic| first
  | exact keeps_pure
  | exact keeps_modify_misplaced
  | exact keeps_level _ _
  | refine keeps_bind ?_ fun _ => ?_
  | refine keeps_forM_attach _ _ fun _ _ => ?_
  | split)

mutual
theorem keeps_expr (e : Expr) : Keeps (scanHostProvenanceExpr e) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf e) => keeps_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf e) => keeps_algorithm x
  rw [scanHostProvenanceExpr.eq_def]
  cases e
  all_goals (try cases ‹Option (List Expr)›)
  all_goals dsimp only
  all_goals repeat (first
    | keeps_step
    | exact ihE _ (by validation_decreasing)
    | exact ihA _ (by validation_decreasing))
termination_by sizeOf e
decreasing_by all_goals (simp_wf; assumption)

theorem keeps_algorithm (a : Algorithm) : Keeps (scanHostProvenanceAlgorithm a) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf a) => keeps_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf a) => keeps_algorithm x
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf a) => keeps_scope x
  have ihP := fun (x : PropDef) (_ : sizeOf x < sizeOf a) => keeps_property x
  rw [scanHostProvenanceAlgorithm.eq_def]
  cases a
  all_goals dsimp only
  all_goals repeat (first
    | keeps_step
    | exact ihE _ (by validation_decreasing)
    | exact ihA _ (by validation_decreasing)
    | exact ihS _ (by validation_decreasing)
    | exact ihP _ (by validation_decreasing))
termination_by sizeOf a
decreasing_by all_goals (simp_wf; assumption)

theorem keeps_scope (scope : ScopeCtx) : Keeps (scanHostProvenanceScope scope) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf scope) => keeps_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf scope) => keeps_algorithm x
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf scope) => keeps_scope x
  have ihP := fun (x : PropDef) (_ : sizeOf x < sizeOf scope) => keeps_property x
  rw [scanHostProvenanceScope.eq_def]
  cases scope
  all_goals dsimp only
  all_goals repeat (first
    | keeps_step
    | exact ihE _ (by validation_decreasing)
    | exact ihA _ (by validation_decreasing)
    | exact ihS _ (by validation_decreasing)
    | exact ihP _ (by validation_decreasing))
termination_by sizeOf scope
decreasing_by all_goals (simp_wf; assumption)

theorem keeps_property (p : PropDef) : Keeps (scanHostProvenanceProperty p) := by
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf p) => keeps_algorithm x
  rw [scanHostProvenanceProperty.eq_def]
  all_goals repeat (first
    | keeps_step
    | exact ihA _ (by validation_decreasing))
termination_by sizeOf p
decreasing_by all_goals (simp_wf; assumption)
end

/-! ## 2. The scan raises its flag on an activated host level -/

/-- A scan step keeps the flag, and raises it when `b` holds. -/
def RaisesIf (b : Bool) (m : StateM HostProvenanceScan PUnit) : Prop :=
  Keeps m ∧ (b = true → Raises m)

theorem raisesIf_forM_attach {α : Type} (l : List α) (f : {x // x ∈ l} → StateM HostProvenanceScan PUnit)
    (g : α → Bool) (h : ∀ x (hx : x ∈ l), RaisesIf (g x) (f ⟨x, hx⟩)) :
    RaisesIf ((l.map g).any id) (l.attach.forM f) := by
  refine ⟨keeps_forM_attach l f fun x hx => (h x hx).1, fun hany => ?_⟩
  simp only [List.any_map, List.any_eq_true, Function.comp_apply, id_eq] at hany
  obtain ⟨x, hx, hgx⟩ := hany
  exact raises_forM_attach l f (fun y hy => (h y hy).1) ⟨x, hx, (h x hx).2 hgx⟩

/-- A loop over a list raises the flag when one item's step does. -/
theorem raises_forM_attach_of {α : Type} (l : List α) (f : {x // x ∈ l} → StateM HostProvenanceScan PUnit)
    (g : α → Bool) (h : ∀ x (hx : x ∈ l), RaisesIf (g x) (f ⟨x, hx⟩)) (hany : ∃ x, x ∈ l ∧ g x = true) :
    Raises (l.attach.forM f) :=
  (raisesIf_forM_attach l f g h).2 (by simpa [List.any_map, List.any_eq_true] using hany)

/-- The identity check of an algorithm or a property: a flag write under a condition, then the rest,
    raises the flag when the rest does. -/
theorem raises_flag_then {c : Prop} [Decidable c] {f : PUnit → StateM HostProvenanceScan PUnit}
    (hk : Keeps (f ())) (h : Raises (f ())) :
    Raises (if c then (modify (fun scan : HostProvenanceScan => { scan with misplaced := true }) >>= f)
      else f ()) := by
  have hk' : ∀ u, Keeps (f u) := fun u => by cases u; exact hk
  split
  · exact raises_bind_left raises_modify_misplaced hk'
  · exact h

/-- Close a keeps goal of a scan body. -/
macro "keeps_all" : tactic => `(tactic| focus
  repeat (first
    | keeps_step
    | exact keeps_expr _
    | exact keeps_algorithm _
    | exact keeps_scope _
    | exact keeps_property _)
  done)

/-- A keeps goal, recognized without unfolding, closed by `keeps_all`. -/
macro "keeps_goal" : tactic => `(tactic| ((with_reducible show Keeps _); keeps_all))

/-- Find the step of a scan body that raises the flag, given the part of the predicate that holds
    (`hold`); every other step keeps it. -/
syntax "raise_search" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| raise_search) => `(tactic| first
    | ((refine Or.elim hold (fun hold => ?_) (fun hold => ?_)) <;> raise_search)
    | ((with_reducible show Raises (scanHostProvenanceExpr _)); exact (ihE _ (by validation_decreasing)).2 (by assumption))
    | ((with_reducible show Raises (scanHostProvenanceAlgorithm _)); exact (ihA _ (by validation_decreasing)).2 (by assumption))
    | ((with_reducible show Raises (scanHostProvenanceScope _)); exact (ihS _ (by validation_decreasing)).2 (by assumption))
    | ((with_reducible show Raises (scanHostProvenanceProperty _)); exact (ihP _ (by validation_decreasing)).2 (by assumption))
    | ((with_reducible show Raises (modify _)); exact raises_level _ _ (by assumption))
    | ((with_reducible show Raises (List.forM _ _)); exact raises_forM_attach_of _ _ _ (fun _ _ => ihE _ (by validation_decreasing)) (by assumption))
    | ((with_reducible show Raises (List.forM _ _)); exact raises_forM_attach_of _ _ _ (fun _ _ => ihA _ (by validation_decreasing)) (by assumption))
    | ((with_reducible show Raises (List.forM _ _)); exact raises_forM_attach_of _ _ _ (fun _ _ => ihP _ (by validation_decreasing)) (by assumption))
    | ((with_reducible refine raises_flag_then ?_ ?_) <;> first | keeps_goal | raise_search)
    | ((with_reducible refine raises_bind_left ?_ fun _ => ?_) <;> first | keeps_goal | raise_search)
    | ((with_reducible refine raises_bind_right ?_ fun _ => ?_) <;> first | keeps_goal | raise_search))

set_option hygiene false in
/-- Split the predicate (`hold`) into the parts that may hold. -/
macro "holds_parts" : tactic => `(tactic|
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_map, List.any_eq_true, Function.comp_apply,
    id_eq, ScopeCtx.activation, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
    and_true, and_false, false_or, or_false] at hold)

set_option maxHeartbeats 2000000 in
mutual
theorem raisesIf_expr (e : Expr) : RaisesIf e.holdsActivatedHostLevel (scanHostProvenanceExpr e) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf e) => raisesIf_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf e) => raisesIf_algorithm x
  refine ⟨keeps_expr e, fun hold => ?_⟩
  rw [scanHostProvenanceExpr.eq_def]
  rw [Expr.holdsActivatedHostLevel.eq_def] at hold
  cases e
  all_goals (try cases ‹Option (List Expr)›)
  all_goals dsimp only at hold ⊢
  all_goals (try holds_parts)
  all_goals raise_search
termination_by sizeOf e
decreasing_by all_goals (simp_wf; assumption)

theorem raisesIf_algorithm (a : Algorithm) :
    RaisesIf a.holdsActivatedHostLevel (scanHostProvenanceAlgorithm a) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf a) => raisesIf_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf a) => raisesIf_algorithm x
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf a) => raisesIf_scope x
  have ihP := fun (x : PropDef) (_ : sizeOf x < sizeOf a) => raisesIf_property x
  refine ⟨keeps_algorithm a, fun hold => ?_⟩
  rw [scanHostProvenanceAlgorithm.eq_def]
  rw [Algorithm.holdsActivatedHostLevel.eq_def] at hold
  cases a
  all_goals (try cases ‹Option ScopeCtx›)
  all_goals dsimp only at hold ⊢
  all_goals (try simp only [ScopeCtx.parentHoldsActivatedHostLevel.eq_1] at hold)
  all_goals (try holds_parts)
  all_goals raise_search
termination_by sizeOf a
decreasing_by all_goals (simp_wf; assumption)

theorem raisesIf_scope (scope : ScopeCtx) :
    RaisesIf (ScopeCtx.parentHoldsActivatedHostLevel (some scope)) (scanHostProvenanceScope scope) := by
  have ihE := fun (x : Expr) (_ : sizeOf x < sizeOf scope) => raisesIf_expr x
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf scope) => raisesIf_algorithm x
  have ihS := fun (x : ScopeCtx) (_ : sizeOf x < sizeOf scope) => raisesIf_scope x
  have ihP := fun (x : PropDef) (_ : sizeOf x < sizeOf scope) => raisesIf_property x
  refine ⟨keeps_scope scope, fun hold => ?_⟩
  rw [scanHostProvenanceScope.eq_def]
  rw [ScopeCtx.parentHoldsActivatedHostLevel.eq_def] at hold
  cases scope with
  | mk parent params opens props output branches activation id =>
    dsimp only at hold ⊢
    cases hid : PropertyIdentity.hostToken? id
    all_goals simp only [hid] at hold ⊢
    all_goals (cases parent)
    all_goals dsimp only at hold ⊢
    all_goals (try simp only [ScopeCtx.parentHoldsActivatedHostLevel.eq_1] at hold)
    all_goals (try holds_parts)
    all_goals raise_search
termination_by sizeOf scope
decreasing_by all_goals (simp_wf; assumption)

theorem raisesIf_property (p : PropDef) :
    RaisesIf p.alg.holdsActivatedHostLevel (scanHostProvenanceProperty p) := by
  have ihA := fun (x : Algorithm) (_ : sizeOf x < sizeOf p) => raisesIf_algorithm x
  refine ⟨keeps_property p, fun hold => ?_⟩
  rw [scanHostProvenanceProperty.eq_def]
  dsimp only
  raise_search
termination_by sizeOf p
decreasing_by all_goals (simp_wf; assumption)
end

/-! ## 3. The checks -/

/-- The host provenance scan of a tree that holds an activated host level ends misplaced. -/
theorem scan_misplaced_of_holds (e : Expr) (h : e.holdsActivatedHostLevel = true) :
    ((scanHostProvenanceExpr e).run {}).2.misplaced = true :=
  (raisesIf_expr e).2 h {}

/-- The host provenance check of a tree that holds an activated host level is `hostMisplaced`. -/
theorem hostProvenanceViolation_of_holds (e : Expr) (h : e.holdsActivatedHostLevel = true) :
    hostProvenanceViolation? e = some .hostMisplaced := by
  simp only [hostProvenanceViolation?, scan_misplaced_of_holds e h, ↓reduceIte]

/-- **THE RAW CLAIM.** The raw admission check refuses every tree that holds an activated host level
    with `hostMisplaced`, whatever other defects the tree has: the host provenance check is its first
    rule. -/
theorem checkProgramAdmission_of_holds (e : Expr) (h : e.holdsActivatedHostLevel = true) :
    checkProgramAdmission e = .error .hostMisplaced := by
  unfold checkProgramAdmission
  rw [hostProvenanceViolation_of_holds e h]
  rfl

/-- The algorithm-level check, whose first rule is the same host provenance check, refuses such an
    algorithm in the same way. -/
theorem checkAlgorithmAdmission_of_holds (a : Algorithm) (name : Ident)
    (h : a.holdsActivatedHostLevel = true) :
    checkAlgorithmAdmission a name = .error .hostMisplaced := by
  have he : (Expr.algorithmExpr a).holdsActivatedHostLevel = true := by
    rw [Expr.holdsActivatedHostLevel.eq_def]; exact h
  unfold checkAlgorithmAdmission
  rw [hostProvenanceViolation_of_holds _ he]
  rfl

/-- Every refusal of the incoming check is the raw check's refusal of the same tree. -/
theorem checkProgramAdmission_of_incoming (e : Expr) (v : AdmissionViolation)
    (h : checkIncomingProgram e = .error v) : checkProgramAdmission e = .error v := by
  unfold checkIncomingProgram at h
  cases hh : e.holdsActivatedHostLevel with
  | false =>
    rw [hh] at h
    cases h
  | true =>
    rw [hh] at h
    cases h
    exact checkProgramAdmission_of_holds e hh

/-! ## 4. Precedence on a tree with competing defects -/

/-- The host level of token `4` that carries the activation `3`. -/
def activatedLevel : ScopeCtx := .mk none [] [] [] [] [] (some 3) (some (.host 4))

/-- A block whose body is `1`, under the scope level `level`. -/
def blockUnder (level : ScopeCtx) : Expr := .algorithmExpr (.mk (some level) [] [] [] [num 1])

/-- Two host levels of token `0` that declare different properties: an incoherent token. -/
def tokenZeroWith : ScopeCtx := .mk none [] [] [privateProp "P" (alg [] [] [] [num 1])] [] [] none (some (.host 0))
def tokenZeroBare : ScopeCtx := .mk none [] [] [] [] [] none (some (.host 0))

/-- A program root that opens the blocks under the activated level (`activated`) and under the two
    levels of token `0` (`incoherent`), holds the internal materializer (`materializer`) and a
    property with an explicit parameter and no output (`walk`), and returns `7`. -/
def competing (activated incoherent materializer walk : Bool) : Expr :=
  .algorithmExpr (alg []
    ((if activated then [blockUnder activatedLevel] else [])
      ++ (if incoherent then [blockUnder tokenZeroWith, blockUnder tokenZeroBare] else []))
    ((if materializer then [privateProp "M" (.builtin .materializedBuiltin)] else [])
      ++ (if walk then [privateProp "Bad" (alg ["x"] [] [] [])] else []))
    [num 7])

/-- The raw admission check refuses `e` with exactly `expected`. -/
def rawRefuses (e : Expr) (expected : AdmissionViolation) : Bool :=
  match checkProgramAdmission e with
  | .error v => v == expected
  | .ok _ => false

/-- The raw admission check accepts `e`. -/
def rawAccepts (e : Expr) : Bool :=
  match checkProgramAdmission e with
  | .ok _ => true
  | .error _ => false

/-- The tree with all four defects holds an activated host level, so the theorem decides its raw
    check. -/
theorem competing_refused : checkProgramAdmission (competing true true true true) = .error .hostMisplaced :=
  checkProgramAdmission_of_holds _ (by decide +kernel)

-- The raw check by compiled evaluation: removing the defects one at a time exposes each later rule.
#guard (competing true true true true).holdsActivatedHostLevel
#guard rawRefuses (competing true true true true) .hostMisplaced
#guard !(competing false true true true).holdsActivatedHostLevel
#guard rawRefuses (competing false true true true) (.hostIncoherent 0)
#guard rawRefuses (competing false false true true) .internalMaterializer
#guard rawRefuses (competing false false false true) .explicitParamsRequireOutput
#guard rawAccepts (competing false false false false)
#guard rawRefuses (competing true false false false) .hostMisplaced

-- Identification gives every level no activation: the identified tree is refused for its incoherent
-- token, the next defect. The public run refuses the received tree as misplaced (the incoming check).
#guard !((identifyPropertyExpr (competing true true true true)).run' 0).holdsActivatedHostLevel
#guard rawRefuses ((identifyPropertyExpr (competing true true true true)).run' 0) (.hostIncoherent 0)
#guard match runResult (competing true true true true) with
  | .error (.illegalInEval message) => message == hostIdentityMisplacedMessage
  | _ => false
#guard match runResult (competing false false false false) with
  | .ok value => reprStr value == reprStr (Result.atom 7)
  | .error _ => false

/-- The converse does not hold: a host token on an algorithm is misplaced, with no activated host
    level. -/
def hostOnAlgorithm : Expr := .algorithmExpr ((alg [] [] [] [num 1]).withDeclarationId (some (.host 0)))

#guard !hostOnAlgorithm.holdsActivatedHostLevel && rawRefuses hostOnAlgorithm .hostMisplaced

/-! ## 5. Axioms -/

/-- info: 'KatLang.HostActivationRawCheck.checkProgramAdmission_of_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkProgramAdmission_of_holds

end KatLang.HostActivationRawCheck

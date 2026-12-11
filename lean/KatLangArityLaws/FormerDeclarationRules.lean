import KatLangArityLaws.AdmittedSet

open KatLang KatLang.EvaluatorCore KatLang.ValidationFrame KatLang.AdmittedSet

/-!
# The former declaration rules, kept for the frozen admission layers

The owner decision of 2026-12-10, option B-2, replaced six admission rules of `lean/KatLang.lean` by
the one declaration rule (`declarationViolation?`) and the four internal step violations by one
(`AdmissionViolation.internalOperation`). The frozen admission layers (`DuplicateNameAdmission`,
`DeclarationStructureAdmission`, `InternalStepAdmission`, `IdentityCoherenceAdmission`,
`HostActivationAdmission`, `AliasFieldAdmission`, `MaterializerAdmission`, `TypedAdmission`,
`PureAdmission`) and `AliasDeclarationConverse` state the former rules. This module keeps every
definition they refer to that the model no longer has, so the layers stay as they were. It proves
nothing about the current check: no statement here relates the one declaration rule to a former rule.

* § 1 keeps the former names of the merged violations. `AdmissionViolation` no longer has the ten
  constructors, so each former name is a definition: the declaration conflict of the corresponding
  part, or the internal operation violation of the corresponding step. `ownerViewConflict` and
  `ownerOpensConflict` carry the owner declaration's label in the two parts `DeclarationField` keeps
  for these layers (`ownerView`, `ownerOpens`), which the one declaration rule never reports. Every
  former name is injective in its payload as the constructor was, and translates to the former
  error, except that the two alias names report the current alias wording, which no longer says
  "in one declaring scope" (owner decision of 2026-12-11). The messages of the two owner names,
  `ownerViewConflictMessage` and `ownerOpensConflictMessage`, are in `lean/KatLang.lean`.
* § 2 keeps the former rule definitions, verbatim from `lean/KatLang.lean` at `70429f81`: the alias
  declaration rule and its field rule, the property identity and owner view rules, the owner view
  open rule and the algorithm body rule, the host provenance check that ended with the alias
  declaration rule, and the internal step rule. The messages of the two owner view rules are not
  copied: `lean/KatLang.lean` keeps them for the parts of § 1. Two things differ from that commit:
  the field rule's message is the current alias field message (`aliasFieldConflictMessage`), which
  `AliasFieldAdmission` compares with the current run, and the comments name the C# code that
  replaced each rule.
* § 3 keeps the former checks and runs of `70429f81` under the prefix `viewAdmitting`: the program
  and algorithm checks, their two entries, the admission prefix and the public run.
* § 4 states what those copies compute from their definitions alone, as `ValidationFrame` and
  `AdmittedSet` do for the current check: the entries return the translated check and the entry
  state, the prefix and the run split over the admission of the received program, and the former
  check succeeds exactly on the former admitted set (`ViewAdmitted`).
* § 5 keeps the statements `AdmittedSet` § 5 made about the former rules at `70429f81`, with their
  proofs, over the copies of § 3.
-/

namespace KatLang

/-! ## 1. The former names of the merged violations -/

/-- THE DECLARATION FIELDS OF AN ALIAS that one declaration identity must also agree on within one
    declaring scope (FWD-03, owner decision of 2026-12-07, option 2), checked in this order after the
    written target (`aliasFieldDifference?`): its kind — a transparent reference or a structural
    forwarding carrier (`reference`), carrying the FIRST occurrence's kind — its own `open` targets,
    and its own declarations. C#: `AliasDeclarationField`. -/
inductive AliasDeclarationField where
  /-- The kind differs; `firstIsReference` is the earlier occurrence's `reference`. -/
  | kind (firstIsReference : Bool)
  /-- The alias's own `open` targets differ. -/
  | opens
  /-- The alias's own declarations (its `properties`) differ. -/
  | declarations
  deriving Repr, BEq, DecidableEq

/-- THE PARTS OF A WRITTEN BODY that one standalone algorithm declaration must agree on within one
    program (owner decision of 2026-12-08, option 4), checked in this order (`algorithmBodyDifference?`):
    its kind — an algorithm with output rows or a clause family, carrying whether the FIRST occurrence
    is the family — then an algorithm's parameter patterns and its output rows, or a family's branches.
    C#: `AlgorithmBodyField`. -/
inductive AlgorithmBodyField where
  /-- The kind differs; `firstIsFamily` is whether the earlier algorithm is the clause family. -/
  | kind (firstIsFamily : Bool)
  /-- The parameter patterns differ. -/
  | parameters
  /-- The output rows differ. -/
  | output
  /-- The clause family's branches differ. -/
  | branches
  deriving Repr, BEq, DecidableEq

/-- The part of the one declaration rule a former alias declaration field is. -/
def AliasDeclarationField.toDeclarationField (target : String) : AliasDeclarationField → DeclarationField
  | .kind firstIsReference => .aliasKind target firstIsReference
  | .opens => .aliasOpens target
  | .declarations => .aliasDeclarations target

/-- The part of the one declaration rule a former algorithm body field is. -/
def AlgorithmBodyField.toDeclarationField : AlgorithmBodyField → DeclarationField
  | .kind false => .kind .algorithm .family
  | .kind true => .kind .family .algorithm
  | .parameters => .parameters
  | .output => .output
  | .branches => .branches

/-- The former `aliasDeclarationConflict`: a declaration conflict in the alias target. -/
@[match_pattern] def AdmissionViolation.aliasDeclarationConflict (first second : String) : AdmissionViolation :=
  .declarationConflict (.aliasTarget first second)

/-- The former `aliasDeclarationFieldConflict`: a declaration conflict in that alias field. -/
def AdmissionViolation.aliasDeclarationFieldConflict (target : String) (field : AliasDeclarationField) :
    AdmissionViolation :=
  .declarationConflict (field.toDeclarationField target)

/-- The former `propertyIdentityConflict`: a declaration conflict in a property identity. -/
@[match_pattern] def AdmissionViolation.propertyIdentityConflict (identity : Nat) (first second : Ident) :
    AdmissionViolation :=
  .declarationConflict (.property identity first second)

/-- The former `ownerViewConflict`: the owner view part kept for these layers, with the owner
    declaration's label. -/
@[match_pattern] def AdmissionViolation.ownerViewConflict (owner : String) : AdmissionViolation :=
  .declarationConflict (.ownerView owner)

/-- The former `ownerOpensConflict`: the owner view open part kept for these layers, with the owner
    declaration's label. -/
@[match_pattern] def AdmissionViolation.ownerOpensConflict (owner : String) : AdmissionViolation :=
  .declarationConflict (.ownerOpens owner)

/-- The former `algorithmBodyConflict`: a declaration conflict in that part of the body. -/
def AdmissionViolation.algorithmBodyConflict (field : AlgorithmBodyField) : AdmissionViolation :=
  .declarationConflict field.toDeclarationField

/-- The former `internalMaterializer`. -/
@[match_pattern] def AdmissionViolation.internalMaterializer : AdmissionViolation := .internalOperation .materializer

/-- The former `internalMapElement`. -/
@[match_pattern] def AdmissionViolation.internalMapElement : AdmissionViolation := .internalOperation .mapElement

/-- The former `internalFilterVerdict`. -/
@[match_pattern] def AdmissionViolation.internalFilterVerdict : AdmissionViolation := .internalOperation .filterVerdict

/-- The former `internalTakeVerdict`. -/
@[match_pattern] def AdmissionViolation.internalTakeVerdict : AdmissionViolation := .internalOperation .takeVerdict

/-! ## 2. The former rule definitions (`lean/KatLang.lean` at `70429f81`) -/

/-- `sameDeclaringScope` as it stood at `70429f81`: two identified levels compare their whole identity
    slots, view tokens included. The one declaration rule (owner decision of 2026-12-10, option B-2)
    made the production relation read every view of a declaration as that declaration
    (`PropertyIdentity.callableDeclaration`); the former rules below read this copy, and so does the
    frozen layer that states them (`AliasDeclarationConverse`). -/
def viewRetainingSameDeclaringScope (left right : ScopeCtx) : Bool :=
  match left, right with
  | .mk leftParent leftParams _ _ _ _ _ (some a), .mk rightParent rightParams _ _ _ _ _ (some b) =>
      a == b && leftParams == rightParams &&
      match leftParent, rightParent with
      | none, none => true
      | some p, some q => viewRetainingSameDeclaringScope p q
      | _, _ => false
  | _, _ => reprStr left.declaration == reprStr right.declaration

/-- The parent comparison of `viewRetainingSameRepeatedCallableIdentity` (`RepeatedNameLaws.sameParent`
    as it stood at `70429f81`). -/
def viewRetainingSameParent : Option ScopeCtx → Option ScopeCtx → Bool
  | none, none => true
  | some p, some q => viewRetainingSameDeclaringScope p q
  | _, _ => false

/-- `sameRepeatedCallableIdentity` as it stood at `70429f81`, over `viewRetainingSameDeclaringScope`. -/
def viewRetainingSameRepeatedCallableIdentity (left right : Algorithm) : Bool :=
  match left, right with
  | .builtin a, .builtin b => a == b
  | .builtin _, _ | _, .builtin _ => false
  | _, _ =>
      PropertyIdentity.callableDeclaration left.declarationId == PropertyIdentity.callableDeclaration right.declarationId &&
      (match left.parent, right.parent with
       | none, none => true
       | some a, some b => viewRetainingSameDeclaringScope a b
       | _, _ => false) &&
      compatibleActivations left.parent right.parent &&
      compatibleActivations right.parent left.parent

/-- An identified alias at the scope where this occurrence binds. Its own component view
    is erased by callable identity. The declaring chain retains its views and activations. -/
structure AliasDeclarationOccurrence where
  declaration : PropertyIdentity
  parent : Option ScopeCtx
  target : Expr

def AliasDeclarationOccurrence.binding (a : AliasDeclarationOccurrence) : Algorithm :=
  .alias a.parent [] [] a.target (some a.declaration)

def AliasDeclarationOccurrence.sameBinding (a b : AliasDeclarationOccurrence) : Bool :=
  viewRetainingSameRepeatedCallableIdentity a.binding b.binding

/-- An identified alias at the scope where this occurrence binds, with the declaration fields the
    alias declaration rule compares beyond its target (`aliasFieldDifference?`): its kind and its own
    `open` targets and declarations, as written. Its binding is its `AliasDeclarationOccurrence`'s. -/
structure AliasFieldOccurrence where
  declaration : PropertyIdentity
  parent : Option ScopeCtx
  target : Expr
  reference : Bool
  opens : List Expr
  props : List PropDef

/-- The occurrence the written-target rule records for the same alias. -/
def AliasFieldOccurrence.toOccurrence (a : AliasFieldOccurrence) : AliasDeclarationOccurrence :=
  ⟨a.declaration, a.parent, a.target⟩

/- All alias occurrences in declaration order. Visit written input children only. A scope
    constructed for a child supplies its identity and is never traversed as fresh input. -/
mutual
  def aliasFieldOccurrencesExpr (e : Expr) (parent : ScopeCtx) (openHead : Bool) : List AliasFieldOccurrence :=
    match e with
    | .algorithmExpr a => aliasFieldOccurrencesAlgorithm a parent openHead
    | .unary _ operand | .sequenceSpread operand => aliasFieldOccurrencesExpr operand parent false
    | .binary _ left right | .sequenceConstruct left right =>
        aliasFieldOccurrencesExpr left parent false ++ aliasFieldOccurrencesExpr right parent false
    | .comparison first links => aliasFieldOccurrencesExpr first parent false ++
        links.attach.flatMap (fun ⟨link, _⟩ => aliasFieldOccurrencesExpr link.operand parent false)
    | .index target selectors => aliasFieldOccurrencesExpr target parent false ++
        selectors.attach.flatMap (fun ⟨selector, _⟩ => aliasFieldOccurrencesExpr selector parent false)
    | .listLiteral rows | .capture rows =>
        rows.attach.flatMap (fun ⟨row, _⟩ => aliasFieldOccurrencesExpr row parent false)
    | .call fn args => aliasFieldOccurrencesExpr fn parent false ++
        args.attach.flatMap (fun ⟨arg, _⟩ => aliasFieldOccurrencesExpr arg parent false)
    | .dotMember target _ fallback args? =>
        aliasFieldOccurrencesExpr target parent (openHead && args?.isNone) ++
        aliasFieldOccurrencesExpr fallback parent false ++ (match args? with
          | none => []
          | some args => args.attach.flatMap (fun ⟨arg, _⟩ => aliasFieldOccurrencesExpr arg parent false))
    | _ => []
  termination_by sizeOf e
  decreasing_by validation_decreasing

  def aliasFieldOccurrencesAlgorithm (a : Algorithm) (parent : ScopeCtx) (openHead : Bool) :
      List AliasFieldOccurrence :=
    let wired := if openHead then wireOpenBlockToGlobalScope { callStack := [preludeAlg] } a
                 else a.withParent (some parent)
    let scope := wired.asScopeCtx
    match a with
    | .builtin _ => []
    | .mk host _ opens props output _ =>
        opens.attach.flatMap (fun ⟨e, _⟩ => aliasFieldOccurrencesExpr e scope true) ++
        props.attach.flatMap (fun ⟨p, _⟩ => aliasFieldOccurrencesAlgorithm p.alg scope false) ++
        output.attach.flatMap (fun ⟨e, _⟩ => aliasFieldOccurrencesExpr e scope false) ++
        (match host with | none => [] | some s => aliasFieldOccurrencesScope s)
    | .alias host opens props target id reference =>
        (id.map (fun d => AliasFieldOccurrence.mk d wired.parent target reference opens props)).toList ++
        opens.attach.flatMap (fun ⟨e, _⟩ => aliasFieldOccurrencesExpr e scope true) ++
        props.attach.flatMap (fun ⟨p, _⟩ => aliasFieldOccurrencesAlgorithm p.alg scope false) ++
        aliasFieldOccurrencesExpr target scope false ++
        (match host with | none => [] | some s => aliasFieldOccurrencesScope s)
    | .conditional host opens branches _ =>
        opens.attach.flatMap (fun ⟨e, _⟩ => aliasFieldOccurrencesExpr e scope true) ++
        branches.attach.flatMap (fun ⟨b, _⟩ =>
          let binders := ScopeCtx.mk wired.parent b.pattern.boundNames.eraseDups wired.opens wired.props
            wired.output wired.branches none wired.declarationId
          aliasFieldOccurrencesAlgorithm b.body binders false) ++
        (match host with | none => [] | some s => aliasFieldOccurrencesScope s)
  termination_by sizeOf a
  decreasing_by validation_decreasing

  def aliasFieldOccurrencesScope (s : ScopeCtx) : List AliasFieldOccurrence :=
    match s with
    | .mk parent _ opens props _ _ _ _ =>
        opens.attach.flatMap (fun ⟨e, _⟩ => aliasFieldOccurrencesExpr e s true) ++
        props.attach.flatMap (fun ⟨p, _⟩ => aliasFieldOccurrencesAlgorithm p.alg s false) ++
        (match parent with | none => [] | some outer => aliasFieldOccurrencesScope outer)
  termination_by sizeOf s
  decreasing_by validation_decreasing
end

/-- The target rule reads the binding and written target of each occurrence. Both admission rules
    obtain their order and declaring context from the same traversal. -/
def aliasOccurrencesExpr (e : Expr) (parent : ScopeCtx) (openHead : Bool) : List AliasDeclarationOccurrence :=
  (aliasFieldOccurrencesExpr e parent openHead).map AliasFieldOccurrence.toOccurrence

def aliasOccurrencesAlgorithm (a : Algorithm) (parent : ScopeCtx) (openHead : Bool) : List AliasDeclarationOccurrence :=
  (aliasFieldOccurrencesAlgorithm a parent openHead).map AliasFieldOccurrence.toOccurrence

def aliasOccurrencesScope (s : ScopeCtx) : List AliasDeclarationOccurrence :=
  (aliasFieldOccurrencesScope s).map AliasFieldOccurrence.toOccurrence

/-- Remember the first target of each declaration in its declaring context for this input. -/
def aliasDeclarationConflictIn? (occurrences : List AliasDeclarationOccurrence) : Option (Expr × Expr) :=
  go [] occurrences
where
  go (seen : List AliasDeclarationOccurrence) : List AliasDeclarationOccurrence → Option (Expr × Expr)
    | [] => none
    | b :: rest =>
        match seen.find? (fun a => a.sameBinding b) with
        | some a => if aliasTargetsAgree a.target b.target then go seen rest else some (a.target, b.target)
        | none => go (b :: seen) rest

def aliasDeclarationConflictExpr? (e : Expr) : Option (Expr × Expr) :=
  aliasDeclarationConflictIn? (aliasOccurrencesExpr e preludeAlg.asScopeCtx false)

/-- Report the first target that disagrees with an earlier occurrence of the same binding: the
    violation `aliasDeclarationConflict` with the two targets' names (`aliasDeclarationTargetName`).
    C# had the rule before the validation walk; the one declaration rule replaced it
    (`WrittenDeclarations.FindFirstConflict`). -/
def aliasDeclarationViolation? (e : Expr) : Option AdmissionViolation :=
  (aliasDeclarationConflictExpr? e).map fun (first, second) =>
    .aliasDeclarationConflict (aliasDeclarationTargetName first) (aliasDeclarationTargetName second)

def AliasFieldOccurrence.sameBinding (a b : AliasFieldOccurrence) : Bool :=
  a.toOccurrence.sameBinding b.toOccurrence

/-- The first declaration field in which a later occurrence `b` of a binding differs from its
    earlier occurrence `a`, in the rule's order: the kind, the own `open` targets, the own
    declarations. C# compares them now in the one declaration rule
    (`WrittenDeclarations.Difference`). -/
def aliasFieldDifference? (a b : AliasFieldOccurrence) : Option AliasDeclarationField :=
  if a.reference != b.reference then some (.kind a.reference)
  else if !aliasExprListsAgree a.opens b.opens then some .opens
  else if !aliasMemberListsAgree a.props b.props then some .declarations
  else none

/-- Remember the first occurrence of each binding, as the written-target rule does
    (`aliasDeclarationConflictIn?`), and report the first later occurrence whose declaration fields
    differ from it: that occurrence's target and the first differing field. -/
def aliasDeclarationFieldConflictIn? (occurrences : List AliasFieldOccurrence) :
    Option (Expr × AliasDeclarationField) :=
  go [] occurrences
where
  go (seen : List AliasFieldOccurrence) : List AliasFieldOccurrence → Option (Expr × AliasDeclarationField)
    | [] => none
    | b :: rest =>
        match seen.find? (fun a => a.sameBinding b) with
        | some a => match aliasFieldDifference? a b with
            | some field => some (b.target, field)
            | none => go seen rest
        | none => go (b :: seen) rest

def aliasDeclarationFieldConflictExpr? (e : Expr) : Option (Expr × AliasDeclarationField) :=
  aliasDeclarationFieldConflictIn? (aliasFieldOccurrencesExpr e preludeAlg.asScopeCtx false)

/-- The message of an alias declaration field conflict (`aliasDeclarationFieldViolation?`): the
    alias's written target, the field that differs and the correction. It is the current alias field
    message (`aliasFieldConflictMessage`), which no longer says "in one declaring scope" (owner
    decision of 2026-12-11), because the current run reports the same conflict with it and
    `AliasFieldAdmission.lean` compares the two. C#: `Evaluator.DeclarationConflictMessage`. -/
def aliasDeclarationFieldConflictMessage (target : String) (field : AliasDeclarationField) : String :=
  aliasFieldConflictMessage target (field.toDeclarationField target)

/-- THE ALIAS DECLARATION FIELD RULE (FWD-03, owner decision of 2026-12-07, option 2): report the
    first occurrence whose kind, own `open` targets or own declarations differ from an earlier
    occurrence of the same binding, as the violation `aliasDeclarationFieldConflict` with its target's
    name (`aliasDeclarationTargetName`) and that field. The public admission check
    (`checkProgramAdmission`) applies it after the host provenance check, whose written-target rule
    (`aliasDeclarationViolation?`) therefore reports a target conflict first.
    C# had the rule before the validation walk; the one declaration rule replaced it
    (`WrittenDeclarations.FindFirstConflict`). -/
def aliasDeclarationFieldViolation? (e : Expr) : Option AdmissionViolation :=
  (aliasDeclarationFieldConflictExpr? e).map fun (target, field) =>
    .aliasDeclarationFieldConflict (aliasDeclarationTargetName target) field

/-- An algorithm identity written by a host. Syntax numbers are local to the traversal that
    identified the input. They carry no information about a difference as written. -/
def PropertyIdentity.writtenAlgorithmId : Option PropertyIdentity → Option PropertyIdentity
  | some (.syntax _) => none
  | id => id

/-- Only explicit slot identities are declaration data. An encoder slot number is local to the
    declaring context. Across contexts its shared marking survives comparison. -/
def PropDef.declarationSlot (p : PropDef) (compareSlotIds : Bool) : Option PropertyIdentity :=
  match p.identity with
  | some (.shared n) => some (.shared (if compareSlotIds then n else 0))
  | _ => none

/- The data of a declared algorithm, including its body, written parent and nested declarations.
   An owned slot's numeric property identity is qualified by its declaring context in the encoder.
   Compare explicit slot numbers inside a value when the enclosing context is shared. Across
   contexts the encoder can renumber the same owned slots. Their markings and definitions remain. -/
mutual
  def declarationExprData (compareSlotIds : Bool) : Expr -> Expr
    | .param n => .param n
    | .resolve n => .resolve n
    | .num n => .num n
    | .stringLiteral text => .stringLiteral text
    | .boolLiteral b => .boolLiteral b
    | .emptySequence depth => .emptySequence depth
    | .unary op e => .unary op (declarationExprData compareSlotIds e)
    | .binary op a b => .binary op (declarationExprData compareSlotIds a) (declarationExprData compareSlotIds b)
    | .comparison first links =>
        .comparison (declarationExprData compareSlotIds first)
          (links.map (fun link => { link with operand := declarationExprData compareSlotIds link.operand }))
    | .index a bs => .index (declarationExprData compareSlotIds a) (bs.map (declarationExprData compareSlotIds))
    | .sequenceConstruct a b => .sequenceConstruct (declarationExprData compareSlotIds a) (declarationExprData compareSlotIds b)
    | .sequenceSpread e => .sequenceSpread (declarationExprData compareSlotIds e)
    | .listLiteral es => .listLiteral (es.map (declarationExprData compareSlotIds))
    | .capture es => .capture (es.map (declarationExprData compareSlotIds))
    | .algorithmExpr a => .algorithmExpr (declarationAlgorithmData compareSlotIds a)
    | .call f args => .call (declarationExprData compareSlotIds f) (args.map (declarationExprData compareSlotIds))
    | .dotMember target name fallback args => .dotMember (declarationExprData compareSlotIds target) name
        (declarationExprData compareSlotIds fallback) (match args with
          | none => none
          | some args => some (args.map (declarationExprData compareSlotIds)))
  termination_by e => sizeOf e
  decreasing_by validation_decreasing

  def declarationAlgorithmData (compareSlotIds : Bool) : Algorithm → Algorithm
    | .builtin b => .builtin b
    | .mk parent parameters opens props output id =>
        .mk (declarationParentData compareSlotIds parent) parameters (opens.map (declarationExprData compareSlotIds))
          (props.map (declarationPropertyData compareSlotIds)) (output.map (declarationExprData compareSlotIds)) (PropertyIdentity.writtenAlgorithmId id)
    | .conditional parent opens branches id =>
        .conditional (declarationParentData compareSlotIds parent) (opens.map (declarationExprData compareSlotIds))
          (branches.map fun b => { b with body := declarationAlgorithmData compareSlotIds b.body }) (PropertyIdentity.writtenAlgorithmId id)
    | .alias parent opens props target id reference =>
        .alias (declarationParentData compareSlotIds parent) (opens.map (declarationExprData compareSlotIds))
          (props.map (declarationPropertyData compareSlotIds)) (declarationExprData compareSlotIds target) (PropertyIdentity.writtenAlgorithmId id) reference
  termination_by a => sizeOf a
  decreasing_by validation_decreasing

  def declarationParentData (compareSlotIds : Bool) : Option ScopeCtx → Option ScopeCtx
    | none => none
    | some scope => some (declarationScopeData compareSlotIds scope)
  termination_by p => sizeOf p
  decreasing_by validation_decreasing

  def declarationScopeData (compareSlotIds : Bool) : ScopeCtx → ScopeCtx
    | .mk parent params opens props output branches activation id =>
        .mk (declarationParentData compareSlotIds parent) params (opens.map (declarationExprData compareSlotIds))
          (props.map (declarationPropertyData compareSlotIds)) (output.map (declarationExprData compareSlotIds))
          (branches.map fun b => { b with body := declarationAlgorithmData compareSlotIds b.body }) activation id
  termination_by scope => sizeOf scope
  decreasing_by validation_decreasing

  def declarationPropertyData (compareSlotIds : Bool) (p : PropDef) : PropDef :=
    { p with
      alg := declarationAlgorithmData compareSlotIds p.alg
      identity := p.declarationSlot compareSlotIds
      requiredOwnerDepths := p.aliasMemberOwnerDepths }
  termination_by sizeOf p
  decreasing_by validation_decreasing
end

/-- Compare the written algorithms, including explicit declaration identities and bodies. -/
def sameDeclaredAlgorithm (a b : Algorithm) (compareSlotIds : Bool := true) : Bool :=
  reprStr (declarationAlgorithmData compareSlotIds a) == reprStr (declarationAlgorithmData compareSlotIds b)

/-- Whether two property definitions are ONE PROPERTY DEFINITION: the same name, visibility,
    exposure (with its required names) and owner metadata (`PropDef.aliasMemberOwnerDepths`), and
    one declared algorithm (`sameDeclaredAlgorithm`). The property's own identity takes no part. -/
def propertyDefinitionsAgree (p q : PropDef) (compareSlotIds : Bool := true) : Bool :=
  p.name == q.name && p.isPublic == q.isPublic && p.exposure == q.exposure &&
    p.aliasMemberOwnerDepths == q.aliasMemberOwnerDepths && sameDeclaredAlgorithm p.alg q.alg compareSlotIds

/-- The encoder numbers owned property slots relative to the enclosing scope. In one scope their
    explicit identities distinguish slots; across scopes the ordered definitions distinguish lists. -/
def OwnerViewOccurrence.sameParent (a b : OwnerViewOccurrence) : Bool :=
  match a.parent, b.parent with
  | none, none => true
  | some p, some q => viewRetainingSameDeclaringScope p q
  | _, _ => false

structure DeclaredPropertyOccurrence where
  owner : OwnerViewOccurrence
  prop : PropDef

/-- Two occurrences compare their nested slot numbers in the same declaring context. The same
    property object can also be supplied by two host levels with distinct ancestry. -/
def DeclaredPropertyOccurrence.agrees (a b : DeclaredPropertyOccurrence) : Bool :=
  let sameContext := a.owner.declaration == b.owner.declaration && a.owner.sameParent b.owner
  propertyDefinitionsAgree a.prop b.prop sameContext

/-- Report the first later occurrence whose definition disagrees with an earlier one under its
    explicit shared identity. Keep all occurrences, since slot numbers are context-qualified. -/
def propertyIdentityConflictIn? (decls : List DeclaredPropertyOccurrence) :
    Option (Nat × DeclaredPropertyOccurrence × DeclaredPropertyOccurrence) :=
  go [] decls
where
  go (seen : List DeclaredPropertyOccurrence) :
      List DeclaredPropertyOccurrence → Option (Nat × DeclaredPropertyOccurrence × DeclaredPropertyOccurrence)
    | [] => none
    | q :: rest =>
        match q.prop.sharedIdentity? with
        | none => go seen rest
        | some n =>
            match seen.find? (fun p => p.prop.sharedIdentity? == some n && !p.agrees q) with
            | some p => some (n, p, q)
            | none => go (q :: seen) rest

/-- Every property with its declaring occurrence, in the order of its declaration level. -/
def declaredPropertiesExpr (e : Expr) : List DeclaredPropertyOccurrence :=
  (ownerViewOccurrencesExpr e none).flatMap fun owner =>
    owner.props.map fun p => ⟨owner, p⟩

def propertyIdentityConflictExpr? (e : Expr) : Option (Nat × PropDef × PropDef) :=
  (propertyIdentityConflictIn? (declaredPropertiesExpr e)).map fun (n, a, b) => (n, a.prop, b.prop)

/-- THE PROPERTY IDENTITY RULE (owner decision of 2026-12-07, option D; Lean-only): report the first
    declaration whose shared property identity an earlier declaration of the program already carries
    with another definition (`propertyDefinitionsAgree`), as the violation `propertyIdentityConflict`
    with the identity and the two definitions' names. -/
def propertyIdentityViolation? (e : Expr) : Option AdmissionViolation :=
  (propertyIdentityConflictExpr? e).map fun (identity, first, second) =>
    .propertyIdentityConflict identity first.name second.name

/-- Two occurrences of one declaration require the same list unless both supply distinct view
    tokens. The encoder supplies tokens for every view once it encounters a list variant. -/
def OwnerViewOccurrence.sameOwnerView (a b : OwnerViewOccurrence) : Bool :=
  match PropertyIdentity.ownerDeclaration? a.declaration, PropertyIdentity.ownerDeclaration? b.declaration with
  | some x, some y =>
      let base := PropertyIdentity.callableDeclaration (some x)
      base == PropertyIdentity.callableDeclaration (some y) &&
        (x == y || some x == base || some y == base)
  | _, _ => false

def propertyListsAgree (compareSlotIds : Bool) : List PropDef → List PropDef → Bool
  | [], [] => true
  | p :: ps, q :: qs =>
      p.declarationSlot compareSlotIds == q.declarationSlot compareSlotIds &&
        propertyDefinitionsAgree p q compareSlotIds && propertyListsAgree compareSlotIds ps qs
  | _, _ => false

def OwnerViewOccurrence.listsAgree (a b : OwnerViewOccurrence) : Bool :=
  propertyListsAgree (a.sameParent b) a.props b.props

/-- Check each earlier occurrence. An unmarked occurrence must agree with every marked view
    of the same declaration, including views whose tokens distinguish them from one another. -/
def ownerViewConflictIn? (occurrences : List OwnerViewOccurrence) :
    Option (PropertyIdentity × OwnerViewOccurrence × OwnerViewOccurrence) :=
  go [] occurrences
where
  go (seen : List OwnerViewOccurrence) :
      List OwnerViewOccurrence → Option (PropertyIdentity × OwnerViewOccurrence × OwnerViewOccurrence)
    | [] => none
    | b :: rest =>
        match PropertyIdentity.ownerDeclaration? b.declaration with
        | none => go seen rest
        | some owner =>
            match seen.find? (fun a => a.sameOwnerView b && !a.listsAgree b) with
            | some a => some (owner, a, b)
            | none => go (b :: seen) rest

def ownerViewConflictExpr? (e : Expr) : Option (PropertyIdentity × OwnerViewOccurrence × OwnerViewOccurrence) :=
  ownerViewConflictIn? (ownerViewOccurrencesExpr e none)

/- The message of an owner view conflict (`ownerViewViolation?`), `ownerViewConflictMessage`, is in
   `lean/KatLang.lean`, where the kept part `DeclarationField.ownerView` translates to it. -/

/-- THE OWNER VIEW RULE (owner decision of 2026-12-07, option D; Lean-only): report the first view of
    an owner declaration that presents another property list than an earlier view of the same owner
    without distinguishing view tokens (`propertyListsAgree`), as the violation `ownerViewConflict` with the
    owner declaration (`PropertyIdentity.label`). -/
def ownerViewViolation? (e : Expr) : Option AdmissionViolation :=
  (ownerViewConflictExpr? e).map fun (owner, _, _) => .ownerViewConflict owner.label

/-- THE DECLARATION IDENTITY RULES (owner decision of 2026-12-07, option D; Lean-only): the property
    identity rule, then the owner view rule. The public admission check (`checkProgramAdmission`)
    applies them after the alias declaration field rule (`aliasDeclarationFieldViolation?`) and before
    the refusal of the internal materializer, so in an input that breaks both rules the property
    identity conflict is reported. -/
def declarationIdentityViolation? (e : Expr) : Option AdmissionViolation :=
  match propertyIdentityViolation? e with
  | some violation => some violation
  | none => ownerViewViolation? e

/-- A declaration level as the declaration structure rules read it: its declaration identity, its own
    `open` targets as written, and the level itself when it is a standalone algorithm (an algorithm
    with output rows or a clause family); an alias and a scope level have none. -/
structure StructureOccurrence where
  declaration : Option PropertyIdentity
  opens : List Expr
  algorithm : Option Algorithm

/- Visit the declaration levels in preorder, in the order of the owner view rule's traversal
   (`ownerViewOccurrencesExpr`): a level, its opens, its declarations, its rows (an alias's target, a
   family's branch bodies), then its parent scope. The C# rule is now part of the one declaration rule
   (`WrittenDeclarations.FindFirstConflict`). -/
mutual
  def structureOccurrencesExpr (e : Expr) : List StructureOccurrence :=
    match e with
    | .algorithmExpr a => structureOccurrencesAlgorithm a
    | .unary _ operand | .sequenceSpread operand => structureOccurrencesExpr operand
    | .binary _ left right | .sequenceConstruct left right =>
        structureOccurrencesExpr left ++ structureOccurrencesExpr right
    | .comparison first links => structureOccurrencesExpr first ++
        links.attach.flatMap (fun ⟨link, _⟩ => structureOccurrencesExpr link.operand)
    | .index target selectors => structureOccurrencesExpr target ++
        selectors.attach.flatMap (fun ⟨selector, _⟩ => structureOccurrencesExpr selector)
    | .listLiteral rows | .capture rows =>
        rows.attach.flatMap (fun ⟨row, _⟩ => structureOccurrencesExpr row)
    | .call fn args => structureOccurrencesExpr fn ++
        args.attach.flatMap (fun ⟨arg, _⟩ => structureOccurrencesExpr arg)
    | .dotMember target _ fallback args? =>
        structureOccurrencesExpr target ++
        structureOccurrencesExpr fallback ++ (match args? with
          | none => []
          | some args => args.attach.flatMap (fun ⟨arg, _⟩ => structureOccurrencesExpr arg))
    | _ => []
  termination_by sizeOf e
  decreasing_by validation_decreasing

  def structureOccurrencesAlgorithm (a : Algorithm) : List StructureOccurrence :=
    match a with
    | .builtin _ => []
    | .mk host parameters opens props output id =>
        StructureOccurrence.mk id opens (some (.mk host parameters opens props output id)) ::
        (opens.attach.flatMap (fun ⟨e, _⟩ => structureOccurrencesExpr e) ++
        props.attach.flatMap (fun ⟨p, _⟩ => structureOccurrencesAlgorithm p.alg) ++
        output.attach.flatMap (fun ⟨e, _⟩ => structureOccurrencesExpr e) ++
        (match host with | none => [] | some s => structureOccurrencesScope s))
    | .alias host opens props target id _ =>
        StructureOccurrence.mk id opens none ::
        (opens.attach.flatMap (fun ⟨e, _⟩ => structureOccurrencesExpr e) ++
        props.attach.flatMap (fun ⟨p, _⟩ => structureOccurrencesAlgorithm p.alg) ++
        structureOccurrencesExpr target ++
        (match host with | none => [] | some s => structureOccurrencesScope s))
    | .conditional host opens branches id =>
        StructureOccurrence.mk id opens (some (.conditional host opens branches id)) ::
        (opens.attach.flatMap (fun ⟨e, _⟩ => structureOccurrencesExpr e) ++
        branches.attach.flatMap (fun ⟨b, _⟩ => structureOccurrencesAlgorithm b.body) ++
        (match host with | none => [] | some s => structureOccurrencesScope s))
  termination_by sizeOf a
  decreasing_by validation_decreasing

  def structureOccurrencesScope (s : ScopeCtx) : List StructureOccurrence :=
    match s with
    | .mk parent _ opens props output branches _ id =>
        StructureOccurrence.mk id opens none ::
        (opens.attach.flatMap (fun ⟨e, _⟩ => structureOccurrencesExpr e) ++
        props.attach.flatMap (fun ⟨p, _⟩ => structureOccurrencesAlgorithm p.alg) ++
        output.attach.flatMap (fun ⟨e, _⟩ => structureOccurrencesExpr e) ++
        branches.attach.flatMap (fun ⟨b, _⟩ => structureOccurrencesAlgorithm b.body) ++
        (match parent with | none => [] | some outer => structureOccurrencesScope outer))
  termination_by sizeOf s
  decreasing_by validation_decreasing
end

/-- Whether two declaration identities name one owner view for the owner view rules: the same owner
    declaration (`PropertyIdentity.ownerDeclaration?`), unless both carry distinct view tokens. An
    unmarked occurrence is a view of every marked one (`OwnerViewOccurrence.sameOwnerView`). -/
def PropertyIdentity.sameOwnerView (a b : Option PropertyIdentity) : Bool :=
  match PropertyIdentity.ownerDeclaration? a, PropertyIdentity.ownerDeclaration? b with
  | some x, some y =>
      let base := PropertyIdentity.callableDeclaration (some x)
      base == PropertyIdentity.callableDeclaration (some y) &&
        (x == y || some x == base || some y == base)
  | _, _ => false

/-- Compare ordered written open targets with each literal block represented by its owner identity,
    including any explicit view token. A different view of a literal block can select different members. -/
def ownerOpensAgree (a b : List Expr) : Bool :=
  reprStr (a.map (Expr.writtenTargetViewUsing id)) == reprStr (b.map (Expr.writtenTargetViewUsing id))

/-- Report the first later occurrence of an owner view whose open list differs from an earlier one of
    the same view (`ownerOpensAgree`), with its owner declaration. An unmarked occurrence must agree
    with every marked view of its declaration, as in the owner view rule (`ownerViewConflictIn?`). -/
def ownerOpensConflictIn? (occurrences : List StructureOccurrence) : Option PropertyIdentity :=
  go [] occurrences
where
  go (seen : List StructureOccurrence) : List StructureOccurrence → Option PropertyIdentity
    | [] => none
    | b :: rest =>
        match PropertyIdentity.ownerDeclaration? b.declaration with
        | none => go seen rest
        | some owner =>
            match seen.find? (fun a => PropertyIdentity.sameOwnerView a.declaration b.declaration &&
                !ownerOpensAgree a.opens b.opens) with
            | some _ => some owner
            | none => go (b :: seen) rest

/- The message of an owner view open conflict (`ownerOpensViolation?`), `ownerOpensConflictMessage`,
   is in `lean/KatLang.lean`, where the kept part `DeclarationField.ownerOpens` translates to it. -/

/-- THE OWNER VIEW OPEN RULE (owner decision of 2026-12-08, option 4; Lean-only): report the first view
    of an owner declaration that presents another ordered list of written `open` targets than an
    earlier view of the same owner without distinguishing view tokens, as the violation
    `ownerOpensConflict` with the owner declaration (`PropertyIdentity.label`). -/
def ownerOpensViolation? (e : Expr) : Option AdmissionViolation :=
  (ownerOpensConflictIn? (structureOccurrencesExpr e)).map fun owner => .ownerOpensConflict owner.label

/-- The first part of the written body in which a later standalone algorithm `b` of a declaration
    differs from its first one `a`, in the rule's order: the kind, the parameter patterns (`reprStr`),
    the output rows (`aliasExprListsAgree`), the branches (`branchListsAgree`).
    C# compares them now in the one declaration rule (`WrittenDeclarations.Difference`). -/
def algorithmBodyDifference? (a b : Algorithm) : Option AlgorithmBodyField :=
  match a, b with
  | .mk _ ps _ _ rows _, .mk _ qs _ _ rows' _ =>
      if reprStr ps != reprStr qs then some .parameters
      else if !aliasExprListsAgree rows rows' then some .output
      else none
  | .conditional _ _ bs _, .conditional _ _ cs _ =>
      if branchListsAgree bs cs then none else some .branches
  | .mk .., .conditional .. => some (.kind false)
  | .conditional .., .mk .. => some (.kind true)
  | _, _ => none

/-- The declaration an occurrence's written body is held to: its explicit shared or module declaration
    with the view token erased, for a standalone algorithm only. -/
def StructureOccurrence.bodyDeclaration? (o : StructureOccurrence) : Option (PropertyIdentity × Algorithm) :=
  match o.algorithm, PropertyIdentity.callableDeclaration (PropertyIdentity.ownerDeclaration? o.declaration) with
  | some a, some declaration => some (declaration, a)
  | _, _ => none

/-- Remember the first standalone algorithm of each declaration and report the first later one whose
    written body differs from it, with the first differing part (`algorithmBodyDifference?`). -/
def algorithmBodyConflictIn? (occurrences : List StructureOccurrence) : Option AlgorithmBodyField :=
  go [] occurrences
where
  go (seen : List (PropertyIdentity × Algorithm)) : List StructureOccurrence → Option AlgorithmBodyField
    | [] => none
    | o :: rest =>
        match o.bodyDeclaration? with
        | none => go seen rest
        | some (declaration, b) =>
            match seen.find? (fun entry => entry.1 == declaration) with
            | some (_, a) => match algorithmBodyDifference? a b with
                | some field => some field
                | none => go seen rest
            | none => go ((declaration, b) :: seen) rest

/-- What the two algorithms' differing part is, in the message (`algorithmBodyConflictMessage`). -/
def AlgorithmBodyField.difference : AlgorithmBodyField → String
  | .kind false => "kind (the first is an algorithm with output rows, the other a clause family)"
  | .kind true => "kind (the first is a clause family, the other an algorithm with output rows)"
  | .parameters => "their parameters"
  | .output => "their output rows"
  | .branches => "their branches"

/-- What the host changed on its copy, in the message's correction. -/
def AlgorithmBodyField.change : AlgorithmBodyField → String
  | .kind _ => "its kind"
  | .parameters => "its parameters"
  | .output => "its output rows"
  | .branches => "its branches"

/-- The message of an algorithm body conflict (`algorithmBodyViolation?`): the part that differs and the
    correction. C#: `Evaluator.DeclarationConflictMessage`, the same text for these parts. -/
def algorithmBodyConflictMessage (field : AlgorithmBodyField) : String :=
  s!"algorithms that share one declaration identity differ in {field.difference}; one algorithm declaration must " ++
    "denote one written body: give the changed copy a fresh declaration identity (construct a new algorithm " ++
    s!"instead of copying one and changing {field.change})"

/-- THE ALGORITHM BODY RULE (owner decision of 2026-12-08, option 4): report the first standalone
    algorithm whose written body differs from the first algorithm of its declaration, as the violation
    `algorithmBodyConflict` with the first differing part. C# had the rule after the alias
    declaration scan and before the validation walk; the one declaration rule replaced both
    (`WrittenDeclarations.FindFirstConflict`). -/
def algorithmBodyViolation? (e : Expr) : Option AdmissionViolation :=
  (algorithmBodyConflictIn? (structureOccurrencesExpr e)).map AdmissionViolation.algorithmBodyConflict

/-- THE DECLARATION STRUCTURE RULES (owner decision of 2026-12-08, option 4): the owner view open rule,
    then the algorithm body rule. The public admission check (`checkProgramAdmission`) applies them
    after the declaration identity rules (`declarationIdentityViolation?`) and the internal step rule
    (`internalStepViolation?`) and before the walk (`validateExprTree`), so in an input that breaks
    both the open list conflict is reported. -/
def declarationStructureViolation? (e : Expr) : Option AdmissionViolation :=
  match ownerOpensViolation? e with
  | some violation => some violation
  | none => algorithmBodyViolation? e

/-- THE HOST PROVENANCE CHECK (HOST-LEAN-O6) of a prepared program: the enforceable part of the
    host input contract on identities. First the host-token contract (`PropertyIdentity.host`): a
    host token may mark only an ownerless host level's identity slot (no activation, owner body or
    branches), never an algorithm or a property; and one token must denote ONE level description and
    ancestry wherever it occurs after identification — so a reused host level whose declarations do
    not carry their shared identities, which identification would split per occurrence, is refused
    rather than evaluated as two owners. What Lean cannot check is the external half of that
    contract: that one token was given to exactly one original host object (two equal C# objects
    with one token are indistinguishable here); the C# encoder's reference map owns it
    (`LeanAstEncoder`). Then the alias declaration rule (`aliasDeclarationViolation?`, FWD-03): one
    declaration identity in one declaring scope names one written alias target. A misplaced token
    is `hostMisplaced` and an incoherent one `hostIncoherent` with that token. The public run applies
    this check to the IDENTIFIED program, where every scope level has no activation
    (`identifyPropertyScope`); a host level that carries an activation is refused with
    `hostMisplaced` on the tree as received, before identification (`checkIncomingProgram`). -/
def hostProvenanceViolation? (e : Expr) : Option AdmissionViolation :=
  let scan := ((scanHostProvenanceExpr e).run {}).2
  if scan.misplaced then some .hostMisplaced
  else match scan.conflict with
    | some token => some (.hostIncoherent token)
    | none => aliasDeclarationViolation? e

/-- THE INTERNAL STEP RULE (owner decision of 2026-12-08, option 4), shared by both admission checks
    (`checkProgramAdmission`, `checkAlgorithmAdmission`): a tree that holds an internal pipeline step
    anywhere (`Expr.holdsBuiltin`), called or not, is refused with that step's violation. The steps
    are read in a fixed order, each over the whole tree: the materializer first
    (`Expr.holdsInternalMaterializer`, `internalMaterializer`, the refusal the program check made
    before), then the map element step (`internalMapElement`), the filter verdict step
    (`internalFilterVerdict`) and the take verdict step (`internalTakeVerdict`). The evaluator still
    allocates and applies all four after admission (`LazyList`, `materializeVia`). -/
def internalStepViolation? (e : Expr) : Option AdmissionViolation :=
  if e.holdsInternalMaterializer then some .internalMaterializer
  else if e.holdsBuiltin .mappedBuiltin then some .internalMapElement
  else if e.holdsBuiltin .keptBuiltin then some .internalFilterVerdict
  else if e.holdsBuiltin .takenBuiltin then some .internalTakeVerdict
  else none


end KatLang

namespace KatLang.FormerDeclarationRules

/-! ## 3. The former checks and runs (`lean/KatLang.lean` at `70429f81`) -/

/-- The former admission check of an algorithm tree. -/
def viewAdmittingCheckAlgorithmAdmission (a : Algorithm) (name : Ident := "conditional") : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := declarationIdentityViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := internalStepViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := declarationStructureViolation? (.algorithmExpr a) then
    .error violation
  if let some violation := duplicateNameViolation? (.algorithmExpr a) then
    .error violation
  validateAlgorithmTree a name [] a.aliasCount

/-- The former algorithm admission entry. -/
def viewAdmittingValidateExplicitParamOutputInvariant (a : Algorithm) (name : Ident := "conditional") : EvalM Unit :=
  monadLift ((viewAdmittingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError)

/-- The former `checkProgramAdmission`. -/
def viewAdmittingCheckProgramAdmission (e : Expr) : Except AdmissionViolation Unit := do
  if let some violation := hostProvenanceViolation? e then
    .error violation
  if let some violation := aliasDeclarationFieldViolation? e then
    .error violation
  if let some violation := declarationIdentityViolation? e then
    .error violation
  if let some violation := internalStepViolation? e then
    .error violation
  if let some violation := declarationStructureViolation? e then
    .error violation
  if let some violation := duplicateNameViolation? e then
    .error violation
  validateExprTree e [] e.aliasCount

/-- The former `validateExplicitParamOutputInvariantExpr`. -/
def viewAdmittingValidateExplicitParamOutputInvariantExpr (e : Expr) : EvalM Unit :=
  monadLift ((viewAdmittingCheckProgramAdmission e).mapError AdmissionViolation.toError)

/-- The former `withAdmittedProgram`. -/
def viewAdmittingWithAdmittedProgram {α : Type} (e : Expr) (run : Expr → EvalM α) : EvalM α := do
  validateIncomingProgram e
  let e := (identifyPropertyExpr e).run' 0
  viewAdmittingValidateExplicitParamOutputInvariantExpr e
  run e

/-- The former `runResultM`. -/
def viewAdmittingRunResultM (e : Expr) (rootRows : RootRowInputs := []) : EvalM Result :=
  viewAdmittingWithAdmittedProgram e fun e => do
    let ctx := { callStack := [preludeAlg] }
    match e with
    | .algorithmExpr a =>
        let wired := wireToCaller ctx a
        -- The program root is demanded for its value with nothing supplied, so the
        -- ONE zero-supply rule decides: a root that accepts an empty supply (no
        -- parameter, or a collecting-only host-built root) binds it through the
        -- shared demand funnel (`evalProgramOutput`), while a root whose parameter
        -- list still REQUIRES a supplied argument has unresolved implicit parameters,
        -- reported where its rows require them (`missingRootInputs`, Q-42).
        if Algorithm.acceptsZeroSuppliedArguments wired then
          exportRunValue (<- evalRunValue e ctx [])
        else
          missingRootInputs wired rootRows ctx
    | _ => exportRunValue (<- evalRunValue e ctx [])

/-! ## 4. What the copies compute -/

/-- The former entry returned its check's translated outcome and its entry state. -/
theorem viewAdmittingValidate_runState (e : Expr) (s : EvalState) :
    (viewAdmittingValidateExplicitParamOutputInvariantExpr e).runState s =
      ((viewAdmittingCheckProgramAdmission e).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- The former algorithm entry returned its check's translated outcome and its entry state. -/
theorem viewAdmittingValidateAlgorithm_runState (a : Algorithm) (name : Ident) (s : EvalState) :
    (viewAdmittingValidateExplicitParamOutputInvariant a name).runState s =
      ((viewAdmittingCheckAlgorithmAdmission a name).mapError AdmissionViolation.toError, s) :=
  lift_runState _ _

/-- The former admission of a received program: the incoming check of the tree as received, then the
    former public admission check of the identified tree. -/
def viewAdmittingAdmitReceived (e : Expr) : Except AdmissionViolation Unit := do
  checkIncomingProgram e
  viewAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0)

theorem viewAdmittingAdmitReceived_of_clean {e : Expr} (h : e.holdsActivatedHostLevel = false) :
    viewAdmittingAdmitReceived e = viewAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) := by
  unfold viewAdmittingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

theorem viewAdmittingAdmitReceived_of_activated {e : Expr} (h : e.holdsActivatedHostLevel = true) :
    viewAdmittingAdmitReceived e = .error .hostMisplaced := by
  unfold viewAdmittingAdmitReceived checkIncomingProgram
  rw [h]
  rfl

theorem viewAdmittingAdmitReceived_ok_iff (e : Expr) :
    viewAdmittingAdmitReceived e = .ok () ↔
      e.holdsActivatedHostLevel = false ∧
        viewAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) = .ok () := by
  cases h : e.holdsActivatedHostLevel with
  | false => rw [viewAdmittingAdmitReceived_of_clean h]; exact ⟨fun hc => ⟨rfl, hc⟩, fun hc => hc.2⟩
  | true => rw [viewAdmittingAdmitReceived_of_activated h]; exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc.1)⟩

/-- The former prefix applied the incoming entry to the program as received and the former entry to
    the identified program, then passed it on. -/
theorem viewAdmittingWithAdmittedProgram_split {α : Type} (e : Expr) (run : Expr → EvalM α) :
    viewAdmittingWithAdmittedProgram e run =
      validateIncomingProgram e >>= fun _ =>
        viewAdmittingValidateExplicitParamOutputInvariantExpr ((identifyPropertyExpr e).run' 0) >>= fun _ =>
          run ((identifyPropertyExpr e).run' 0) := rfl

/-- The former prefix over the former admission of the received program, for every run it starts and
    every entry state. -/
theorem viewAdmittingWithAdmittedProgram_runState {α : Type} (e : Expr) (run : Expr → EvalM α)
    (s : EvalState) :
    (viewAdmittingWithAdmittedProgram e run).runState s =
      match viewAdmittingAdmitReceived e with
      | .ok () => (run ((identifyPropertyExpr e).run' 0)).runState s
      | .error v => (.error v.toError, s) := by
  rw [viewAdmittingWithAdmittedProgram_split, EvalM.bind_runState, validateIncoming_runState]
  unfold viewAdmittingAdmitReceived
  cases checkIncomingProgram e with
  | error v => rfl
  | ok u =>
    cases u
    show (viewAdmittingValidateExplicitParamOutputInvariantExpr _ >>= _).runState s = _
    rw [EvalM.bind_runState, viewAdmittingValidate_runState]
    cases viewAdmittingCheckProgramAdmission ((identifyPropertyExpr e).run' 0) <;> rfl

open KatLang.PublicRunBridge

/-- The former public run is the former prefix before the root step of production. -/
theorem viewAdmittingRunResultM_split (e : Expr) (rootRows : RootRowInputs) :
    viewAdmittingRunResultM e rootRows =
      viewAdmittingWithAdmittedProgram e (fun e' => rootRun evalUnbounded e' rootRows) := rfl

/-- THE FORMER ADMITTED SET: the conditions of the former check, in its order. -/
def ViewAdmitted (e : Expr) : Prop :=
  hostProvenanceViolation? e = none ∧ aliasDeclarationFieldViolation? e = none ∧
    declarationIdentityViolation? e = none ∧ internalStepViolation? e = none ∧
    declarationStructureViolation? e = none ∧ duplicateNameViolation? e = none ∧
    AdmittedExpr e [] e.aliasCount

/-- The former admitted set of one algorithm tree. -/
def ViewAdmittedRoot (a : Algorithm) (name : Ident) : Prop :=
  hostProvenanceViolation? (.algorithmExpr a) = none ∧ aliasDeclarationFieldViolation? (.algorithmExpr a) = none ∧
    declarationIdentityViolation? (.algorithmExpr a) = none ∧ internalStepViolation? (.algorithmExpr a) = none ∧
    declarationStructureViolation? (.algorithmExpr a) = none ∧ duplicateNameViolation? (.algorithmExpr a) = none ∧
    AdmittedAlgorithm a name [] a.aliasCount

/-- The former public admission check of `e` succeeded exactly on the former admitted set. -/
theorem viewAdmittingCheckProgramAdmission_ok_iff (e : Expr) :
    viewAdmittingCheckProgramAdmission e = .ok () ↔ ViewAdmitted e := by
  unfold viewAdmittingCheckProgramAdmission ViewAdmitted
  cases hv : hostProvenanceViolation? e with
  | some violation =>
    dsimp only
    simp only [ok_error_bind, reduceCtorEq, false_and]
  | none =>
    dsimp only
    cases hf : aliasDeclarationFieldViolation? e with
    | some violation =>
      dsimp only
      simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
    | none =>
      dsimp only
      cases hd : declarationIdentityViolation? e with
      | some violation =>
        dsimp only
        simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
      | none =>
        dsimp only
        cases hs : internalStepViolation? e with
        | some violation =>
          dsimp only
          simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
        | none =>
          dsimp only
          cases hstructure : declarationStructureViolation? e with
          | some violation =>
            dsimp only
            simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
          | none =>
            dsimp only
            cases hduplicate : duplicateNameViolation? e with
            | some violation =>
              dsimp only
              simp only [ok_error_bind, reduceCtorEq, false_and, and_false]
            | none =>
              dsimp only
              simp only [true_and]
              exact validateExprTree_passes e [] e.aliasCount

/-- The former admission check of one algorithm tree succeeded exactly on `ViewAdmittedRoot`. -/
theorem viewAdmittingCheckAlgorithmAdmission_ok_iff (a : Algorithm) (name : Ident) :
    viewAdmittingCheckAlgorithmAdmission a name = .ok () ↔ ViewAdmittedRoot a name := by
  unfold viewAdmittingCheckAlgorithmAdmission ViewAdmittedRoot
  cases hostProvenanceViolation? (.algorithmExpr a) <;> cases aliasDeclarationFieldViolation? (.algorithmExpr a) <;>
    cases declarationIdentityViolation? (.algorithmExpr a) <;> cases internalStepViolation? (.algorithmExpr a) <;>
    cases declarationStructureViolation? (.algorithmExpr a) <;> cases duplicateNameViolation? (.algorithmExpr a) <;>
    simp [ok_error_bind, validateAlgorithmTree_passes]

/-- The former admission of a received program. -/
def ViewAdmittedReceived (e : Expr) : Prop := e.holdsActivatedHostLevel = false ∧ ViewAdmitted (identified e)

theorem viewAdmittingAdmitReceived_ok_iff_admitted (e : Expr) :
    viewAdmittingAdmitReceived e = .ok () ↔ ViewAdmittedReceived e := by
  rw [viewAdmittingAdmitReceived_ok_iff, viewAdmittingCheckProgramAdmission_ok_iff]
  exact Iff.rfl

/-- The former public run over the former pure check. -/
theorem public_split_pure (e : Expr) (rootRows : RootRowInputs) (s : EvalState) :
    (viewAdmittingRunResultM e rootRows).runState s =
      match viewAdmittingAdmitReceived e with
      | .ok () => (rootRun evalUnbounded (identified e) rootRows).runState s
      | .error v => (.error v.toError, s) := by
  rw [viewAdmittingRunResultM_split]
  exact viewAdmittingWithAdmittedProgram_runState e (fun e' => rootRun evalUnbounded e' rootRows) s

/-- On a program that holds no activated host level, the former check of the identified tree alone
    decided the former public run. -/
theorem public_split_clean (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (incoming : e.holdsActivatedHostLevel = false) :
    (viewAdmittingRunResultM e rootRows).runState s =
      match viewAdmittingCheckProgramAdmission (identified e) with
      | .ok () => (rootRun evalUnbounded (identified e) rootRows).runState s
      | .error v => (.error v.toError, s) := by
  rw [public_split_pure, viewAdmittingAdmitReceived_of_clean incoming]

/-- Outside `ViewAdmittedReceived` the former public run failed with a validator error and returned
    its entry state. -/
theorem public_refused_received (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (h : ¬ ViewAdmittedReceived e) :
    ∃ err, (viewAdmittingRunResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err := by
  rw [public_split_pure]
  cases hc : viewAdmittingAdmitReceived e with
  | ok u => cases u; exact absurd ((viewAdmittingAdmitReceived_ok_iff_admitted _).1 hc) h
  | error v => exact ⟨v.toError, rfl, v.validatorError⟩

/-- Outside the former admitted set the former public run failed with a validator error and returned
    its entry state. -/
theorem public_refused (e : Expr) (rootRows : RootRowInputs) (s : EvalState) (h : ¬ ViewAdmitted (identified e)) :
    ∃ err, (viewAdmittingRunResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused_received e rootRows s fun hr => h hr.2

/-! ## 5. The former rules over the former run (`AdmittedSet.lean` § 5 at `70429f81`)

### The alias declaration rule (FWD-03, owner decision of 2026-12-04)

The host-provenance check ends with the alias declaration rule (`aliasDeclarationViolation?`):
a declaring level holding two aliases of one declaration identity whose written targets disagree
is refused. `hostProvenanceViolation_none_iff` splits the clean check into the host-token scan and
the rule; `hostProvenanceViolation_tokens_clean` — with a clean token scan, the check IS the rule.
`aliasDeclarationConflictIn_sound` — a refusal is never spurious: the two reported targets disagree
and belong to two aliases of the level that carry one declaration identity (no spelling, source
position or target alone makes a conflict). `public_refused_aliasDeclaration` and its exact form —
a conflicting identified tree is refused at admission with the entry state, before evaluation or
publication. The converse of soundness (a disagreeing pair in one declaring context is found, and
which pair the scan reports) is `AliasDeclarationConverse`; the guards of `ValidationFrameGuards`
and `CoreTests/AliasDeclarationIdentity` exercise the rule executably. -/

/-- A reported pair comes from one binding in the scanned occurrences. The first occurrence
    can already be in the prefix the scan remembered. -/
theorem aliasDeclarationConflictGo_sound {seen l : List AliasDeclarationOccurrence}
    {f t : Expr} (h : aliasDeclarationConflictIn?.go seen l = some (f, t)) :
    aliasTargetsAgree f t = false ∧ ∃ a ∈ seen ++ l, ∃ b ∈ l,
      a.sameBinding b = true ∧ a.target = f ∧ b.target = t := by
  induction l generalizing seen with
  | nil => simp [aliasDeclarationConflictIn?.go] at h
  | cons b rest ih =>
    cases hf : seen.find? (fun a => a.sameBinding b) with
    | none =>
      simp only [aliasDeclarationConflictIn?.go, hf] at h
      obtain ⟨hne, x, hx, y, hy, heq⟩ := ih h
      refine ⟨hne, x, ?_, y, List.mem_cons_of_mem _ hy, heq⟩
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (he | hseen) | hrest
      · exact Or.inr (Or.inl he)
      · exact Or.inl hseen
      · exact Or.inr (Or.inr hrest)
    | some a =>
      simp only [aliasDeclarationConflictIn?.go, hf] at h
      split at h
      · obtain ⟨hne, x, hx, y, hy, heq⟩ := ih h
        refine ⟨hne, x, ?_, y, List.mem_cons_of_mem _ hy, heq⟩
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        exact hx.elim Or.inl (fun hrest => Or.inr (Or.inr hrest))
      · next hne =>
        cases h
        have agreed := List.find?_some hf
        exact ⟨by simpa using hne, a, List.mem_append_left _ (List.mem_of_find?_eq_some hf),
          b, List.mem_cons_self .., agreed, rfl, rfl⟩

/-- Both targets belong to input occurrences of one declaration in the same declaring context,
    as judged by the evaluator's callable identity relation. -/
theorem aliasDeclarationConflictIn_sound {l : List AliasDeclarationOccurrence} {f t : Expr}
    (h : aliasDeclarationConflictIn? l = some (f, t)) :
    aliasTargetsAgree f t = false ∧ ∃ a ∈ l, ∃ b ∈ l,
      a.sameBinding b = true ∧ a.target = f ∧ b.target = t := by
  simpa using aliasDeclarationConflictGo_sound h

/-- The host-provenance check passes exactly when the host-token scan is clean and no declaring
    level holds an alias declaration conflict. -/
theorem hostProvenanceViolation_none_iff (e : Expr) :
    hostProvenanceViolation? e = none ↔
      ((scanHostProvenanceExpr e).run {}).2.misplaced = false ∧
      ((scanHostProvenanceExpr e).run {}).2.conflict = none ∧
      aliasDeclarationConflictExpr? e = none := by
  unfold hostProvenanceViolation? aliasDeclarationViolation?
  generalize ((scanHostProvenanceExpr e).run {}).2 = scan
  obtain ⟨levels, misplaced, conflict⟩ := scan
  cases misplaced <;> cases conflict <;> simp

/-- With a clean host-token scan, the host-provenance check is the alias declaration rule: a host
    token violation outranks an alias declaration conflict. -/
theorem hostProvenanceViolation_tokens_clean (e : Expr)
    (hm : ((scanHostProvenanceExpr e).run {}).2.misplaced = false)
    (hc : ((scanHostProvenanceExpr e).run {}).2.conflict = none) :
    hostProvenanceViolation? e = aliasDeclarationViolation? e := by
  unfold hostProvenanceViolation?
  simp only [hm, hc]
  rfl

/-- **A CONFLICTING ALIAS DECLARATION IS REFUSED AT ADMISSION.** If a declaring level of the
    identified tree holds an alias declaration conflict, the public run fails with a validator error
    and returns its entry state: nothing is evaluated or published. -/
theorem public_refused_aliasDeclaration (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : aliasDeclarationConflictExpr? (identified e) ≠ none) :
    ∃ err, (viewAdmittingRunResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused e rootRows s fun ⟨hv, _⟩ => h ((hostProvenanceViolation_none_iff _).1 hv).2.2

/-- The refusal's exact error: for a received program with no activated host level (`incoming`) and a
    clean host-token scan, the alias declaration conflict found first, reported with its earlier and
    its conflicting target, before any walk violation. -/
theorem public_refused_aliasDeclaration_exact (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (first second : Expr)
    (incoming : e.holdsActivatedHostLevel = false)
    (hm : ((scanHostProvenanceExpr (identified e)).run {}).2.misplaced = false)
    (hc : ((scanHostProvenanceExpr (identified e)).run {}).2.conflict = none)
    (h : aliasDeclarationConflictExpr? (identified e) = some (first, second)) :
    (viewAdmittingRunResultM e rootRows).runState s =
      (.error (.illegalInEval (aliasDeclarationConflictMessage (aliasDeclarationTargetName first) (aliasDeclarationTargetName second))), s) := by
  rw [public_split_clean e rootRows s incoming]
  have hv : hostProvenanceViolation? (identified e) =
      some (.aliasDeclarationConflict (aliasDeclarationTargetName first) (aliasDeclarationTargetName second)) := by
    rw [hostProvenanceViolation_tokens_clean _ hm hc]
    unfold aliasDeclarationViolation?
    rw [h]; rfl
  unfold viewAdmittingCheckProgramAdmission
  rw [hv]
  rfl

/-- **A HELD INTERNAL PIPELINE STEP IS REFUSED** (owner decision of 2026-12-08, option 4). For a
    received program with no activated host level, a clean host provenance check, a clean alias
    declaration field rule and coherent declaration identities, an identified tree that holds an
    internal pipeline step — called or not — is refused at admission, before the walk, with the error
    of the internal step rule's violation (`internalStepViolation?`) and the entry state, for every
    root-row input: nothing is evaluated. -/
theorem public_refused_internalStep (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (h : internalStepViolation? (identified e) = some v) :
    (viewAdmittingRunResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, hd, h]
  rfl

/-- **A HELD INTERNAL MATERIALIZER IS REFUSED**. For a received program with no activated host level,
    a clean host provenance check, a clean alias declaration field rule and coherent declaration
    identities, an identified tree that holds the internal materializer
    (`Expr.holdsInternalMaterializer`) is refused at admission, before the walk, with the exact
    error of `AdmissionViolation.internalMaterializer` and the entry state, for every root-row input:
    nothing is evaluated. The internal step rule reads the materializer first, whatever other step
    the tree holds. -/
theorem public_refused_internalMaterializer (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (h : (identified e).holdsInternalMaterializer = true) :
    (viewAdmittingRunResultM e rootRows).runState s = (.error (.illegalInEval internalMaterializerMessage), s) := by
  have hs : internalStepViolation? (identified e) = some .internalMaterializer := by
    unfold internalStepViolation?
    rw [h]
    rfl
  exact public_refused_internalStep e rootRows s incoming hv hf hd hs

/-- **A DECLARATION STRUCTURE CONFLICT IS REFUSED** (the owner decision of 2026-12-08 on declaration
    structure, option 4). For a received program with no activated host level whose identified tree
    passes the host provenance check, the alias declaration field rule, the declaration identity rules and
    the internal step rule, a declaration structure violation of that tree is refused at admission, before
    the walk, with the violation's error and the entry state, for every root-row input: nothing is looked
    up, evaluated or published. -/
theorem public_refused_declarationStructure (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (hs : internalStepViolation? (identified e) = none)
    (h : declarationStructureViolation? (identified e) = some v) :
    (viewAdmittingRunResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, hd, hs, h]
  rfl

/-- **ONE VIEW, TWO OPEN LISTS.** Under the conditions of `public_refused_declarationStructure`, an
    owner view open conflict (`ownerOpensViolation?`) is refused with its error and the entry state;
    it is reported before any algorithm body conflict. -/
theorem public_refused_ownerOpens (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (hs : internalStepViolation? (identified e) = none)
    (h : ownerOpensViolation? (identified e) = some v) :
    (viewAdmittingRunResultM e rootRows).runState s = (.error v.toError, s) :=
  public_refused_declarationStructure e rootRows s incoming hv hf hd hs (by unfold declarationStructureViolation?; rw [h])

/-- **ONE DECLARATION, TWO BODIES.** Under the conditions of `public_refused_declarationStructure`, a
    tree with no owner view open conflict whose algorithm body rule reports a conflict
    (`algorithmBodyViolation?`) is refused with its error and the entry state. -/
theorem public_refused_algorithmBody (e : Expr) (rootRows : RootRowInputs) (s : EvalState) {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (hs : internalStepViolation? (identified e) = none)
    (ho : ownerOpensViolation? (identified e) = none)
    (h : algorithmBodyViolation? (identified e) = some v) :
    (viewAdmittingRunResultM e rootRows).runState s = (.error v.toError, s) :=
  public_refused_declarationStructure e rootRows s incoming hv hf hd hs (by unfold declarationStructureViolation?; rw [ho, h])

/-- **A NAME DECLARED TWICE IS REFUSED** (owner decision of 2026-12-10, option A-1). For a received
    program with no activated host level whose identified tree passes the host provenance check, the
    alias declaration field rule, the declaration identity rules, the internal step rule and the
    declaration structure rules, a duplicate name violation of that tree (`duplicateNameViolation?`: a
    declaration level, read or not, that declares a name more than once) is refused at admission, before
    the walk, with the violation's error and the entry state, for every root-row input: nothing is
    looked up, evaluated or published. -/
theorem public_refused_duplicateName (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    {v : AdmissionViolation}
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hd : declarationIdentityViolation? (identified e) = none)
    (hs : internalStepViolation? (identified e) = none)
    (ht : declarationStructureViolation? (identified e) = none)
    (h : duplicateNameViolation? (identified e) = some v) :
    (viewAdmittingRunResultM e rootRows).runState s = (.error v.toError, s) := by
  rw [public_split_clean e rootRows s incoming]
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, hd, hs, ht, h]
  rfl

/-! ### The alias declaration field rule (FWD-03, owner decision of 2026-12-07, option 2)

Aliases of one declaration in one declaring scope that agree on their written target must also
agree on their kind, their own `open` targets and their own declarations
(`aliasDeclarationFieldViolation?`). The public admission check applies the rule right after the
host provenance check. `aliasFieldOccurrencesExpr_toOccurrence` — the rule scans exactly the occurrences
the written-target rule scans, in its order and under its declaring scopes, so the two rules read one
binding relation; `aliasDeclarationFieldConflictIn_sound` — a refusal is never spurious: the
reported field differs between two occurrences of one binding, the later of which carries the
reported target; `public_refused_aliasDeclarationField` and its exact form — such a tree is refused at
admission with the entry state, before the materializer refusal and the walk. -/

theorem aliasFieldOccurrencesExpr_toOccurrence (e : Expr) (parent : ScopeCtx) (openHead : Bool) :
    (aliasFieldOccurrencesExpr e parent openHead).map AliasFieldOccurrence.toOccurrence =
      aliasOccurrencesExpr e parent openHead := rfl

theorem aliasFieldOccurrencesAlgorithm_toOccurrence (a : Algorithm) (parent : ScopeCtx) (openHead : Bool) :
    (aliasFieldOccurrencesAlgorithm a parent openHead).map AliasFieldOccurrence.toOccurrence =
      aliasOccurrencesAlgorithm a parent openHead := rfl

theorem aliasFieldOccurrencesScope_toOccurrence (s : ScopeCtx) :
    (aliasFieldOccurrencesScope s).map AliasFieldOccurrence.toOccurrence = aliasOccurrencesScope s := rfl

/-- A reported field conflict comes from two occurrences of one binding in the scanned occurrences
    that differ in the reported field; the later one carries the reported target. The earlier one
    can already be in the prefix the scan remembered. -/
theorem aliasDeclarationFieldConflictGo_sound {seen l : List AliasFieldOccurrence}
    {t : Expr} {field : AliasDeclarationField}
    (h : aliasDeclarationFieldConflictIn?.go seen l = some (t, field)) :
    ∃ a ∈ seen ++ l, ∃ b ∈ l,
      a.sameBinding b = true ∧ aliasFieldDifference? a b = some field ∧ b.target = t := by
  induction l generalizing seen with
  | nil => simp [aliasDeclarationFieldConflictIn?.go] at h
  | cons b rest ih =>
    cases hf : seen.find? (fun a => a.sameBinding b) with
    | none =>
      simp only [aliasDeclarationFieldConflictIn?.go, hf] at h
      obtain ⟨x, hx, y, hy, heq⟩ := ih h
      refine ⟨x, ?_, y, List.mem_cons_of_mem _ hy, heq⟩
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (he | hseen) | hrest
      · exact Or.inr (Or.inl he)
      · exact Or.inl hseen
      · exact Or.inr (Or.inr hrest)
    | some a =>
      simp only [aliasDeclarationFieldConflictIn?.go, hf] at h
      cases hd : aliasFieldDifference? a b with
      | some found =>
        rw [hd] at h
        cases h
        have agreed := List.find?_some hf
        exact ⟨a, List.mem_append_left _ (List.mem_of_find?_eq_some hf),
          b, List.mem_cons_self .., agreed, hd, rfl⟩
      | none =>
        rw [hd] at h
        obtain ⟨x, hx, y, hy, heq⟩ := ih h
        refine ⟨x, ?_, y, List.mem_cons_of_mem _ hy, heq⟩
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        exact hx.elim Or.inl (fun hrest => Or.inr (Or.inr hrest))

/-- **A FIELD REFUSAL IS NEVER SPURIOUS.** The reported field differs between two occurrences of one
    declaration in one declaring context, as judged by the written-target rule's binding relation
    (`AliasFieldOccurrence.sameBinding`); the later occurrence carries the reported target. -/
theorem aliasDeclarationFieldConflictIn_sound {l : List AliasFieldOccurrence} {t : Expr}
    {field : AliasDeclarationField} (h : aliasDeclarationFieldConflictIn? l = some (t, field)) :
    ∃ a ∈ l, ∃ b ∈ l,
      a.sameBinding b = true ∧ aliasFieldDifference? a b = some field ∧ b.target = t := by
  simpa using aliasDeclarationFieldConflictGo_sound h

/-- **A CONFLICTING ALIAS DECLARATION FIELD IS REFUSED AT ADMISSION.** If a declaring scope of the
    identified tree holds two aliases of one declaration that differ in a declaration field, the
    public run fails with a validator error and returns its entry state: nothing is evaluated or
    published. -/
theorem public_refused_aliasDeclarationField (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : aliasDeclarationFieldConflictExpr? (identified e) ≠ none) :
    ∃ err, (viewAdmittingRunResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused e rootRows s fun ⟨_, hf, _⟩ => h (by
    unfold aliasDeclarationFieldViolation? at hf
    exact Option.map_eq_none_iff.1 hf)

/-- The refusal's exact error: for a received program with no activated host level and a clean host
    provenance check, the field conflict found first, reported with its alias's target and the first
    differing field, before the materializer refusal and the walk. -/
theorem public_refused_aliasDeclarationField_exact (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (target : Expr) (field : AliasDeclarationField)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (h : aliasDeclarationFieldConflictExpr? (identified e) = some (target, field)) :
    (viewAdmittingRunResultM e rootRows).runState s =
      (.error (.illegalInEval
        (aliasDeclarationFieldConflictMessage (aliasDeclarationTargetName target) field)), s) := by
  rw [public_split_clean e rootRows s incoming]
  have hf : aliasDeclarationFieldViolation? (identified e) =
      some (.aliasDeclarationFieldConflict (aliasDeclarationTargetName target) field) := by
    unfold aliasDeclarationFieldViolation?
    rw [h]; rfl
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf]
  cases field <;> first | rfl | (rename_i firstIsReference; cases firstIsReference <;> rfl)

/-! ### The declaration identity rules (owner decision of 2026-12-07, option D)

An explicit shared property identity must denote one property definition, and one owner
declaration must give distinguishably different property lists distinct view tokens
(`declarationIdentityViolation?`). The public admission check applies the property identity rule,
then the owner view rule, right after the alias declaration field rule and before the materializer
refusal and the walk. Both read declaration data only (`propertyDefinitionsAgree`,
`propertyListsAgree`): no property is evaluated. `propertyIdentityConflictIn_sound` — a property
identity refusal is never spurious: the two reported definitions are declarations of the scanned
program, both carry the reported shared identity, and they are not one definition.
`ownerViewConflictIn_sound` — an owner view refusal is never spurious: the two reported views are
declaration levels of the scanned program, views of one owner (`OwnerViewOccurrence.sameOwnerView`:
one owner declaration without two distinguishing tokens), the later one names the
reported owner, and their property lists differ. `public_refused_declarationIdentity` and the exact
forms — such a tree is refused at admission with the entry state, before evaluation or publication;
in a tree that breaks both rules the property identity conflict is the reported error. -/

/-- The first conflicting occurrence has the reported identity and disagrees with a prior definition
    under that identity. The prior occurrence can already be in the remembered prefix. -/
theorem propertyIdentityConflictGo_sound {seen l : List DeclaredPropertyOccurrence} {n : Nat}
    {a b : DeclaredPropertyOccurrence} (h : propertyIdentityConflictIn?.go seen l = some (n, a, b)) :
    a.prop.sharedIdentity? = some n ∧ b.prop.sharedIdentity? = some n ∧ a.agrees b = false ∧
      (a ∈ seen ∨ a ∈ l) ∧ b ∈ l := by
  induction l generalizing seen with
  | nil => simp [propertyIdentityConflictIn?.go] at h
  | cons c rest ih =>
    cases hc : c.prop.sharedIdentity? with
    | none =>
      simp only [propertyIdentityConflictIn?.go, hc] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨h1, h2, h3, h4.imp_right (List.mem_cons_of_mem _), List.mem_cons_of_mem _ h5⟩
    | some m =>
      cases hf : seen.find? (fun x => x.prop.sharedIdentity? == some m && !x.agrees c) with
      | some x =>
        simp only [propertyIdentityConflictIn?.go, hc, hf] at h
        cases h
        have both := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at both
        exact ⟨both.1, hc, both.2, Or.inl (List.mem_of_find?_eq_some hf), List.mem_cons_self ..⟩
      | none =>
        simp only [propertyIdentityConflictIn?.go, hc, hf] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
        refine ⟨h1, h2, h3, ?_, List.mem_cons_of_mem _ h5⟩
        rcases h4 with hs | hr
        · rcases List.mem_cons.1 hs with he | hs
          · subst he
            exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hs
        · exact Or.inr (List.mem_cons_of_mem _ hr)

/-- A property identity refusal reports two occurrences from the scanned program. They carry the
    reported shared identity and disagree on their written definitions. -/
theorem propertyIdentityConflictIn_sound {l : List DeclaredPropertyOccurrence} {n : Nat}
    {a b : DeclaredPropertyOccurrence} (h : propertyIdentityConflictIn? l = some (n, a, b)) :
    a.prop.sharedIdentity? = some n ∧ b.prop.sharedIdentity? = some n ∧ a.agrees b = false ∧
      a ∈ l ∧ b ∈ l := by
  unfold propertyIdentityConflictIn? at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := propertyIdentityConflictGo_sound h
  exact ⟨h1, h2, h3, h4.resolve_left (by simp), h5⟩

/-- A reported owner view conflict comes from two views of one owner whose property lists differ.
    The later one is in the scanned list and names the reported owner; the earlier one can already
    be in the prefix the scan remembered. -/
theorem ownerViewConflictGo_sound {seen l : List OwnerViewOccurrence} {owner : PropertyIdentity}
    {a b : OwnerViewOccurrence} (h : ownerViewConflictIn?.go seen l = some (owner, a, b)) :
    PropertyIdentity.ownerDeclaration? b.declaration = some owner ∧ a.sameOwnerView b = true ∧
      a.listsAgree b = false ∧ (a ∈ seen ∨ a ∈ l) ∧ b ∈ l := by
  induction l generalizing seen with
  | nil => simp [ownerViewConflictIn?.go] at h
  | cons c rest ih =>
    cases hc : PropertyIdentity.ownerDeclaration? c.declaration with
    | none =>
      simp only [ownerViewConflictIn?.go, hc] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨h1, h2, h3, h4.imp_right (List.mem_cons_of_mem _), List.mem_cons_of_mem _ h5⟩
    | some o =>
      cases hf : seen.find? (fun x => x.sameOwnerView c && !x.listsAgree c) with
      | some x =>
        simp only [ownerViewConflictIn?.go, hc, hf] at h
        cases h
        have both := List.find?_some hf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
        exact ⟨hc, both.1, both.2, Or.inl (List.mem_of_find?_eq_some hf), List.mem_cons_self ..⟩
      | none =>
        simp only [ownerViewConflictIn?.go, hc, hf] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
        refine ⟨h1, h2, h3, ?_, List.mem_cons_of_mem _ h5⟩
        rcases h4 with hs | hr
        · rcases List.mem_cons.1 hs with he | hs
          · subst he
            exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hs
        · exact Or.inr (List.mem_cons_of_mem _ hr)

/-- **AN OWNER VIEW REFUSAL IS NEVER SPURIOUS.** The two reported views are among the scanned
    declaration levels, they are views of one owner (one owner declaration without two distinguishing tokens, `OwnerViewOccurrence.sameOwnerView`), the later one names the reported owner,
    and their property lists differ (`propertyListsAgree`). -/
theorem ownerViewConflictIn_sound {l : List OwnerViewOccurrence} {owner : PropertyIdentity}
    {a b : OwnerViewOccurrence} (h : ownerViewConflictIn? l = some (owner, a, b)) :
    PropertyIdentity.ownerDeclaration? b.declaration = some owner ∧ a.sameOwnerView b = true ∧
      a.listsAgree b = false ∧ a ∈ l ∧ b ∈ l := by
  unfold ownerViewConflictIn? at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := ownerViewConflictGo_sound h
  exact ⟨h1, h2, h3, h4.resolve_left (by simp), h5⟩

/-- **INCOHERENT DECLARATION IDENTITIES ARE REFUSED AT ADMISSION.** If the identified tree breaks a
    declaration identity rule, the public run fails with a validator error and returns its entry
    state: nothing is evaluated or published. -/
theorem public_refused_declarationIdentity (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : declarationIdentityViolation? (identified e) ≠ none) :
    ∃ err, (viewAdmittingRunResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused e rootRows s fun ⟨_, _, hd, _⟩ => h hd

/-- A property identity conflict in the identified tree is refused at admission. -/
theorem public_refused_propertyIdentity (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : propertyIdentityConflictExpr? (identified e) ≠ none) :
    ∃ err, (viewAdmittingRunResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused_declarationIdentity e rootRows s (by
    unfold declarationIdentityViolation? propertyIdentityViolation?
    cases hc : propertyIdentityConflictExpr? (identified e) with
    | none => exact absurd hc h
    | some t => simp)

/-- An owner view conflict in the identified tree is refused at admission (with the property identity
    error when the tree breaks that rule too). -/
theorem public_refused_ownerView (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (h : ownerViewConflictExpr? (identified e) ≠ none) :
    ∃ err, (viewAdmittingRunResultM e rootRows).runState s = (.error err, s) ∧ ValidatorError err :=
  public_refused_declarationIdentity e rootRows s (by
    unfold declarationIdentityViolation? propertyIdentityViolation? ownerViewViolation?
    cases hp : propertyIdentityConflictExpr? (identified e) with
    | some t => simp
    | none =>
      cases hc : ownerViewConflictExpr? (identified e) with
      | none => exact absurd hc h
      | some t => simp)

/-- The exact error of a property identity conflict: for a received program with no activated host
    level, a clean host provenance check and a clean alias declaration field rule, the conflict found
    first, reported with its identity and the names of the remembered and the conflicting
    definition, before the owner view rule, the materializer refusal and the walk. -/
theorem public_refused_propertyIdentity_exact (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (identity : Nat) (first second : PropDef)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (h : propertyIdentityConflictExpr? (identified e) = some (identity, first, second)) :
    (viewAdmittingRunResultM e rootRows).runState s =
      (.error (.illegalInEval (propertyIdentityConflictMessage identity first.name second.name)), s) := by
  rw [public_split_clean e rootRows s incoming]
  have hd : declarationIdentityViolation? (identified e) =
      some (.propertyIdentityConflict identity first.name second.name) := by
    unfold declarationIdentityViolation? propertyIdentityViolation?
    rw [h]; rfl
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, hd]
  rfl

/-- The exact error of an owner view conflict: for a received program with no activated host level,
    a clean host provenance check, a clean alias declaration field rule and no property identity
    conflict, the owner view conflict found first, reported with its owner declaration, before the
    materializer refusal and the walk. -/
theorem public_refused_ownerView_exact (e : Expr) (rootRows : RootRowInputs) (s : EvalState)
    (owner : PropertyIdentity) (first second : OwnerViewOccurrence)
    (incoming : e.holdsActivatedHostLevel = false)
    (hv : hostProvenanceViolation? (identified e) = none)
    (hf : aliasDeclarationFieldViolation? (identified e) = none)
    (hp : propertyIdentityConflictExpr? (identified e) = none)
    (h : ownerViewConflictExpr? (identified e) = some (owner, first, second)) :
    (viewAdmittingRunResultM e rootRows).runState s =
      (.error (.illegalInEval (ownerViewConflictMessage owner.label)), s) := by
  rw [public_split_clean e rootRows s incoming]
  have hd : declarationIdentityViolation? (identified e) = some (.ownerViewConflict owner.label) := by
    unfold declarationIdentityViolation? propertyIdentityViolation? ownerViewViolation?
    rw [hp, h]; rfl
  unfold viewAdmittingCheckProgramAdmission
  rw [hv, hf, hd]
  rfl

end KatLang.FormerDeclarationRules

import Proofs.Witnesses
import Proofs.Examples
import Proofs.EarlyExit
import Proofs.Bytes
import Proofs.ExecutionCases
import Proofs.MetaDuplicate
import Proofs.ProductionWitness
import Proofs.ClauseWitness
import Proofs.ProjectionWitness
import Proofs.FromSource
import Proofs.TraceReports
import Proofs.RunCoverage
import Proofs.Host
import Proofs.LiteralOrigin
import Lean

/-! Inspect transitive dependencies of each public claim, including the loop. -/

#print axioms RustBinder.total
#print axioms RustBinder.none_fixed
#print axioms RustBinder.some_collects
#print axioms RustBinder.validate
#print axioms RustBinder.every_slice
#print axioms RustBinder.signature_bridge
#print axioms RustBinder.parameter_level
#print axioms RustBinder.fixed_gate
#print axioms RustBinder.collecting_gate
#print axioms RustBinder.accepts_eq
#print axioms RustBinder.level_count
#print axioms RustBinder.signature_gate
#print axioms RustBinder.signature_count
#print axioms RustBinder.parameter_count
#print axioms RustBinder.allocate_eq
#print axioms RustBinder.plan_checked
#print axioms RustBinder.plan_total
#print axioms RustBinder.plan_valid
#print axioms RustBinder.gate_eq
#print axioms RustBinder.production_gate
#print axioms RustBinder.rejected
#print axioms RustBinder.outside
#print axioms RustBinder.source_at
#print axioms RustBinder.source_agrees
#print axioms RustBinder.level_sources
#print axioms RustBinder.accepted_plan
#print axioms RustBinder.allocation
#print axioms RustBinder.gate_and_sources
#print axioms RustBinder.bind_level
#print axioms RustBinder.structural_heads
#print axioms RustBinder.collecting_minimum_arity
#print axioms RustBinder.zero_rejections
#print axioms RustBinder.invalid_layout
#print axioms RustBinder.lone_collector

/-! The historical outside-domain dichotomy is false once syntax is mandatory before the execution limit. Its counterexample and the positive M2 guarantee are both kernel-checked at this root. -/

example : RustM3.Total RustM3.Grammar.language := RustM3.source_parser
example : RustM3.Complete RustM3.Grammar.language := RustM3.source_complete
example : RustM3.Acceptance RustM3.Grammar.language := RustM3.source_acceptance
example : RustM3.Rejection RustM3.Grammar.language := RustM3.source_rejection
example : RustM3.Location.ReportPositions := RustM3.Provenance.report_positions
example : RustM3.RunCoverage := RustM3.run_coverage
example : RustM3.Host.HostReports := RustM3.Host.reports
example : RustM3.Origin.LiteralSources := RustM3.Origin.origins
example : RustM2.SupplyBinding := RustM2.supply_binding
example : RustM2.InvalidLayout := RustM2.invalid_layout
example : RustM2.Coordinates := RustM2.coordinates
example : RustM2.SourceObservation := RustM2.source_observation
example : RustM3.Fragment.Preservation := RustM3.Fragment.preservation
example : RustM3.Projection.Exact := RustM3.Projection.exact_view
example : RustM3.Projection.Classified := RustM3.Projection.classification
example : ¬ RustM2.ExactDomain := RustM3.Fragment.retired_dichotomy

#print axioms RustM2.supply_binding
#print axioms RustM2.invalid_layout
#print axioms RustM2.coordinates
#print axioms RustM2.source_positions
example : RustM3.ByteMap := RustM3.byte_map
#print axioms RustM3.byte_map
#print axioms RustM3.byte_boundary
#print axioms RustM3.interior
#print axioms RustM3.half_open
#print axioms RustM3.adjacency
#print axioms RustM3.Lex.tokenize
#print axioms RustM3.Lex.unique
#print axioms RustM3.Decimal.conversion
#print axioms RustM3.Decimal.equality
#print axioms RustM3.Layout.prepared
#print axioms RustM3.Names.intern
#print axioms RustM3.Recovery.expect
#print axioms RustM3.Recovery.finish
#print axioms RustM3.no_execution
#print axioms RustM3.omitted
#print axioms RustM3.Fragment.prepared
#print axioms RustM3.Fragment.readApplication
#print axioms RustM3.Fragment.admittedCall
#print axioms RustM3.Fragment.preservation
#print axioms RustM3.Fragment.retired_dichotomy
#print axioms RustM3.Fragment.overSourceLimit
#print axioms RustM3.Projection.exact_view
#print axioms RustM3.Projection.sound
#print axioms RustM3.Projection.classification
#print axioms RustM3.source_limit
#print axioms RustM3.accepts_iff
#print axioms RustM3.rejection
#print axioms RustM3.source_parser
#print axioms RustM3.source_complete
#print axioms RustM3.source_acceptance
#print axioms RustM3.source_rejection
#print axioms RustM3.source_refusal
#print axioms RustM3.source_execution
#print axioms RustM3.Grammar.sameOut
#print axioms RustM3.Clauses.authority
#print axioms RustM3.Clauses.production
#print axioms RustM3.Clauses.fromSource
#print axioms RustM3.Location.aligned
#print axioms RustM3.Location.lexical
#print axioms RustM3.Location.source_positions
#print axioms RustM3.Location.exact_location
#print axioms RustM3.Location.at_eof
#print axioms RustM3.Location.partitioned
#print axioms RustM3.Provenance.report_positions
#print axioms RustM3.Depth.preflight
#print axioms RustM3.Driver.capturedCount
#print axioms RustM3.Driver.metaThenDuplicate
#print axioms RustM3.Witness.acceptedList
#print axioms RustM3.Witness.multipliedFirst
#print axioms RustM3.Witness.closerAndRefusal
#print axioms RustM3.Witness.starPair
#print axioms RustM3.Witness.carriagePair
#print axioms RustM3.Witness.explicitZero
#print axioms RustM3.Witness.oneEmptyPattern
#print axioms RustM3.Witness.emptyStringPattern
#print axioms RustM3.Witness.commentedExecution
#print axioms RustM3.Witness.pendingExecution
#print axioms RustM3.run_coverage
#print axioms RustM3.Host.reports
#print axioms RustM3.Host.terminal
#print axioms RustM3.Origin.origins
#print axioms RustM3.Origin.recovered
#print axioms RustM3.Projection.project_total
#print axioms RustM3.Safety.paidRoot
#print axioms RustM3.Safety.enterTotal
#print axioms RustM3.Safety.executionTotal
#print axioms RustM2.Front.front
#print axioms RustM2.Front.refused
#print axioms RustM2.execution
#print axioms RustM2.source_observation
#print axioms RustM2.integrated
#print axioms RustM2.limit_outside
#print axioms RustM2.malformed_source
#print axioms RustM2.admitted_source
#print axioms RustM2.literal_source
#print axioms RustM2.Application.minimum
#print axioms RustM2.Application.once
#print axioms RustM2.Application.early_rejection
#print axioms RustM2.Application.successful
#print axioms RustM2.Application.ordinary_rejection
#print axioms RustM2.Application.failed_spread
#print axioms RustM2.Application.failed_demand
#print axioms RustM2.Locations.reported
#print axioms RustM2.Encoding.overlength
#print axioms RustM2.Encoding.worksheet
#print axioms RustM2.Encoding.spelling_roundtrip
#print axioms RustM2.Encoding.beyond_source
#print axioms RustM2.Encoding.limit_outside

/-! Use the same transitive dependency computation as #print axioms on
every imported declaration in the three local libraries, private proofs
included. Report each named public claim with its source line for the
independent discovery check in Verify.ps1. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut audited : Nat := 0
  let mut obligations : Array Name := #[]
  let mut witnesses : NameMap Name := {}
  let mut specifications : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`Proofs,`Relations,`Generated].any (·.isPrefixOf mod) do continue
    for ci in data.constants do
      let n := ci.name
      let axs ← collectAxioms n
      audited := audited + 1
      for ax in axs do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "Unreviewed axiom {ax} in {n}"
      -- Follow both the actual entry points and the declarative vocabulary,
      -- including relations that are parameterized by a grammar or a tree.
      if isPrivateName n || n.isInternal then continue
      if (`Relations).isPrefixOf mod then specifications := specifications.push n
      if ci.type == .sort .zero && (`Relations).isPrefixOf mod then
        obligations := obligations.push n
      if !ci.isTheorem || env.isProjectionFn n then continue
      let some loc ← findDeclarationRanges? n | continue
      if let .const goal _ := ci.type then
        if (`Proofs).isPrefixOf mod then witnesses := witnesses.insert goal n
      if n == ``RustM3.Fragment.retired_dichotomy then
        unless ci.type.isAppOf ``Not && ci.type.appArg!.isConstOf ``RustM2.ExactDomain do
          throwError "Changed counterexample conclusion"
        witnesses := witnesses.insert ``RustM2.ExactDomain n
      count := count + 1
      let names := String.intercalate "," (axs.toList.map Name.toString)
      logInfo m!"Claim {mod} {n} at {loc.selectionRange.pos.line} axioms [{names}]"
  for goal in obligations do
    let some witness := witnesses.find? goal | throwError "No public theorem for {goal}"
    if goal == ``RustM2.ExactDomain then
      logInfo m!"Historical proposition {goal} refuted by {witness}"
    else
      logInfo m!"Observation {goal} proved by {witness}"
  logInfo m!"Public claims {count}, declarations audited {audited}"

  -- These judgements describe inputs and observations. Every local
  -- dependency must be a relation or data. In particular also inspect
  -- constructor premises of inductive judgements, which are absent from
  -- the type of the inductive declaration itself. ProofInventory checks
  -- the resulting names against the pinned file of generated definitions.
  let mut inspect := #[
    ``RustM2.Input, ``RustM3.BoundaryAt, ``RustM3.Lex.Document, ``RustM3.Spec,
    ``RustM3.Grammar.language, ``RustM3.Grammar.syntaxRules, ``RustM3.Accepts,
    ``RustM3.Storage.Corresponds, ``RustM3.Storage.History, ``RustM3.Projection.View,
    ``RustM3.Host.Decision, ``RustM3.Clauses.Branch, ``RustM3.Decimal.literal]
  let mut localSeen : NameSet := {}
  let mut generation : Nat := 0
  while !inspect.isEmpty do
    let key := inspect.back!
    inspect := inspect.pop
    if localSeen.contains key then continue
    localSeen := localSeen.insert key
    let some idx := env.getModuleIdxFor? key | continue
    let origin := env.header.moduleNames[idx.toNat]!
    if (`Proofs).isPrefixOf origin then throwError "Specification depends on proof module at {key}"
    let model := (`Generated).isPrefixOf origin
    unless model || (`Relations).isPrefixOf origin do continue
    let some info := env.find? key | throwError "Missing specification dependency {key}"
    if model && (info matches .defnInfo _) then
      generation := generation + 1
      logInfo m!"Specification data dependency {key}"
    inspect := inspect ++ info.type.getUsedConstants
    match info with
    | .defnInfo d => inspect := inspect ++ d.value.getUsedConstants
    | .opaqueInfo d => inspect := inspect ++ d.value.getUsedConstants
    | .inductInfo d => inspect := inspect ++ d.ctors.toArray
    | _ => pure ()
  logInfo m!"Specification model definitions {generation}"

  -- Walk computational definitions, types and opaque values separately.
  -- Include every obligation, the generated code and the live admission
  -- and evaluator. This is conservative. For example, the dictionary for
  -- get? also carries the panic-message path of get!. Check the compiler
  -- replacements separately. The proofs do not use native evaluation.
  let mut work := obligations ++ specifications ++ #[
    ``katlang_kernel.parser.parse, ``katlang_kernel.lexer.tokenize,
    ``katlang_kernel.source.byte_offset, ``katlang_kernel.syntax.project,
    ``RustM3.Lex.Document, ``RustM3.Spec, ``RustM3.Total, ``RustM3.Complete,
    ``RustM3.Grammar.language, ``RustM3.Clauses.Branch, ``KatLang.Algorithm.elaborateClauseGroup,
    ``RustM3.Fragment.Preservation, ``RustM3.Fragment.Image, ``RustM3.Fragment.ParsedRoot,
    ``katlang_kernel.run, ``katlang_kernel.source.position,
    ``katlang_kernel.evaluation.enter, ``katlang_kernel.elaboration.elaborate,
    ``RustM2.Input, ``RustM2.Locations.Safe,
    ``RustM2.Encoding.read, ``RustM2.Encoding.Source, ``RustM2.Trace, ``RustM2.Live,
    ``KatLang.withAdmittedProgram, ``KatLang.runResultM, ``RustM2.countedRoot,
    ``katlang_kernel.binder.Layout.new, ``katlang_kernel.binder.Layout.minimum,
    ``katlang_kernel.binder.Layout.accepts, ``katlang_kernel.binder.Layout.allocate,
    ``katlang_kernel.binder.plan_level, ``katlang_kernel.binder.Plan.source,
    ``RustBinder.classify, ``RustBinder.signatureKind, ``RustBinder.interpret,
    ``RustBinder.observe, ``RustBinder.withSources,
    ``KatLang.NeedPattern.ofParameter, ``KatLang.needClauseHead,
    ``KatLang.CallableSignature.acceptsItemCount, ``KatLang.needCardinalityGate,
    ``KatLang.needLevelSources, ``RustBinder.Located, ``RustBinder.Ordered,
    ``RustBinder.Decides, ``RustBinder.Validation, ``KatLang.ParameterPattern.minimumSuppliedSlots]
  let reviewed := [`Nat.add, `Nat.sub, `Nat.pred, `Nat.decLt, `Nat.decLe, `Nat.ble, `Nat.decEq,
    `Nat.beq, `Nat.div, `Nat.mod, `Nat.modCore, `Nat.pow, `Nat.mul, `Nat.shiftRight, `Nat.land,
    `UInt32.ofBitVec, `UInt32.toNat, `UInt32.toBitVec, `Char.ofNatAux, `String.ofList,
    `UInt8.ofNat, `UInt8.ofBitVec, `ByteArray.emptyWithCapacity, `Array.emptyWithCapacity,
    `Array.mk, `ByteArray.mk, `ByteArray.push, `Array.push, `Array.toList, `String.ofByteArray,
    `String.Internal.append, `panicCore, `System.Platform.getNumBits,
    `Int.negSucc, `Int.ofNat, `Int.decLt, `Int.add, `Int.sub, `Int.neg, `Int.decNonneg,
    `Int.decLe, `Int.decEq, `Int.mul, `Int.tmod, `Int.tdiv, `Int.emod, `Int.natAbs,
    `Nat.shiftLeft, `Nat.lor, `Array.set, `Array.get!Internal, `Array.getInternal, `Array.size,
    `ByteArray.size, `ByteArray.get, `ByteArray.compare, `ByteArray.data, `ByteArray.decidableLT,
    `String.append, `String.push, `String.compare, `String.decidableLT, `String.decEq,
    `String.toByteArray, `String.utf8ByteSize, `String.Internal.length, `String.Internal.foldl,
    `String.Internal.isEmpty, `String.Internal.pushn, `UInt8.decEq, `UInt8.toBitVec, `UInt8.decLt,
    `UInt8.toNat, `UInt8.toUInt32, `UInt8.land, `UInt32.decEq, `UInt32.decLe, `UInt32.decLt,
    `UInt32.ofNatLT, `UInt32.ofNat, `UInt32.shiftLeft, `UInt32.mod, `UInt32.lor]
  -- Pinned Aeneas uses irreducible_def for the width and bound of each used scalar.
  -- Follow their equality wrappers, including the opaque values themselves.
  let mut wrappers : NameSet := {}
  for key in [``Aeneas.Std.UScalar.max, ``Aeneas.Std.Usize.max, ``Aeneas.Std.Usize.numBits,
              ``Aeneas.Std.U8.max, ``Aeneas.Std.U8.numBits,
              ``Aeneas.Std.U16.max, ``Aeneas.Std.U16.numBits,
              ``Aeneas.Std.U32.max, ``Aeneas.Std.U32.numBits,
              ``Aeneas.Std.U128.max, ``Aeneas.Std.U128.numBits] do
    let some (.defnInfo d) := env.find? key | throwError "Missing scalar constant {key}"
    for dep in d.value.getUsedConstants do
      if dep.eraseMacroScopes == `Aeneas.Std.wrapped then
        wrappers := wrappers.insert dep
        logInfo m!"Reviewed scalar {key} via {dep}"
  let mut seen : NameSet := {}
  let mut stepCount : Nat := 0
  while !work.isEmpty do
    let decl := work.back!
    work := work.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := env.find? decl | throwError "Unresolved {decl}"
    work := work ++ info.type.getUsedConstants
    if let some origin := Compiler.getImplementedBy? env decl then
      let ctor := decl.toString.endsWith ".ctorIdx" && origin == decl ++ `_impl
      unless ctor || [(`Nat.repr, `Nat.reprFast), (`Array.modifyM, `Array.modifyMUnsafe),
          (`List.attachWith, `List.attachWithImpl), (`Lean.Name.str, `Lean.Name.str._override),
          (`Lean.Name.anonymous, `Lean.Name.anonymous._override)].contains
          (decl, privateToUserName origin) do
        throwError "Unreviewed implementation of {decl} by {origin}"
    if isExtern env decl && !reviewed.contains decl then throwError "Unreviewed extern {decl}"
    if info.isUnsafe then throwError "Unsafe definition {decl}"
    match info with
    | .defnInfo d =>
      stepCount := stepCount + 1
      work := work ++ d.value.getUsedConstants
    | .opaqueInfo d =>
      work := work ++ d.value.getUsedConstants
      unless wrappers.contains decl || [`System.Platform.getNumBits, `String.Internal.append,
          `String.Internal.length, `String.Internal.foldl, `String.Internal.isEmpty,
          `String.Internal.pushn, `Std.Format.be].contains (privateToUserName decl) do
        throwError "Unreviewed opaque definition {decl}"
      logInfo m!"Reviewed opaque declaration {decl}"
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains decl do
        throwError "Unreviewed axiom {decl}"
    | _ => pure ()
  logInfo m!"Definition bodies visited {stepCount}"

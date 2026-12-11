# Run from any directory with the repository's Lean toolchain installed.
[CmdletBinding()]
param(
    [string]$LedgerPath = (Join-Path $PSScriptRoot '../docs/design/formal-correspondence-ledger.md'),
    # Also prints every pin as computed, in the format of $statementPins, for reviewing a re-pin.
    [switch]$ShowPins
)

$ErrorActionPreference = 'Stop'

# The retention rule's section, whose citations are checked like a row's.
$retentionSection = 'Retaining frozen proof layers'

function New-FrozenClaim($Row, $Module, $Namespace, [string[]]$Names, [switch]$QualifiedCitationOnly) {
    [pscustomobject]@{
        Row = $Row
        Module = $Module
        Namespace = $Namespace
        Names = $Names
        # The heap-insertion claims cite their qualified names without naming a .lean file.
        CitesFile = !$QualifiedCitationOnly
    }
}

# A declaration named in the retention section. The section may cite the module, but need not.
function New-SectionClaim($Module, $Namespace, [string[]]$Names) {
    New-FrozenClaim $retentionSection $Module $Namespace $Names -QualifiedCitationOnly
}

# The module `KatLang` is the model itself; every other module is a laws module.
function Get-LeanImport($Module) {
    if ($Module -ceq 'KatLang') { 'KatLang' } else { "KatLangArityLaws.$Module" }
}

# The names here are the spellings used in the ledger. A supported import can re-export
# a declaration from another module, so exercise each import in a separate Lean consumer.
$claims = @(
    New-FrozenClaim 'E-6' 'PureAdmission' 'KatLang.PureAdmission' @(
        'legacyBranchArities_eq', 'legacyAlgorithmTree_eq', 'legacyScopeTree_eq', 'legacyExprTree_eq'
        'legacyValidate_eq', 'legacyValidateAlgorithm_eq', 'legacyValidate_runState'
        'legacyValidateAlgorithm_runState', 'legacyRunResultM_eq'
    )
    New-FrozenClaim 'E-6' 'TypedAdmission' 'KatLang.TypedAdmission' @(
        'untypedBranchArities_eq', 'untypedAlgorithmTree_eq', 'untypedScopeTree_eq', 'untypedExprTree_eq'
        'untypedAliasDeclarationViolation_eq', 'untypedHostProvenanceViolation_eq'
        'untypedCheckProgramAdmission_eq', 'untypedCheckAlgorithmAdmission_eq', 'untypedValidate_eq'
        'untypedValidateAlgorithm_eq', 'untypedValidate_runState', 'untypedValidateAlgorithm_runState'
        'untypedRunResultM_eq'
    )
    New-FrozenClaim 'E-6' 'MaterializerAdmission' 'KatLang.MaterializerAdmission' @(
        'historicalCheckProgramAdmission', 'historicalValidateExplicitParamOutputInvariantExpr'
        'historicalWithAdmittedProgram', 'historicalRunResultM', 'newlyRefused'
        'checkProgramAdmission_eq_historical', 'historicalCheckProgramAdmission_eq'
        'checkProgramAdmission_internalMaterializer', 'historicalValidate_runState', 'historicalValidate_eq'
        'historicalWithAdmittedProgram_runState', 'withAdmittedProgram_runState_historical'
        'historicalWithAdmittedProgram_eq', 'historicalRunResultM_eq', 'runResultM_runState_historical'
        'Witness.checks_differ'
    )
    New-FrozenClaim 'E-6' 'AliasFieldAdmission' 'KatLang.AliasFieldAdmission' @(
        'targetOnlyCheckAlgorithmAdmission', 'targetOnlyValidateAlgorithm'
        'checkAlgorithmAdmission_eq_targetOnly', 'validateAlgorithm_runState_targetOnly'
        'targetOnlyCheckProgramAdmission', 'targetOnlyValidateExplicitParamOutputInvariantExpr'
        'targetOnlyWithAdmittedProgram', 'targetOnlyRunResultM', 'fieldRefusal?', 'checkProgramAdmission_eq_targetOnly'
        'targetOnlyCheckProgramAdmission_eq', 'checkProgramAdmission_fieldConflict', 'fieldRefusal?_eq_none'
        'fieldRefusal?_some', 'targetOnlyValidate_runState', 'targetOnlyValidate_eq'
        'targetOnlyWithAdmittedProgram_runState', 'withAdmittedProgram_runState_targetOnly'
        'targetOnlyWithAdmittedProgram_eq', 'targetOnlyRunResultM_eq', 'runResultM_runState_targetOnly'
        'Witness.program'
    )
    New-FrozenClaim 'E-6' 'HostActivationAdmission' 'KatLang.HostActivationAdmission' @(
        'identifiedOnlyWithAdmittedProgram', 'identifiedOnlyRunResultM'
        'identifiedOnlyWithAdmittedProgram_runState', 'withAdmittedProgram_runState_identifiedOnly'
        'identifiedOnlyWithAdmittedProgram_eq', 'identifiedOnlyRunResultM_eq', 'runResultM_runState_identifiedOnly'
        'Witness.refused'
    )
    New-FrozenClaim 'E-6' 'IdentityCoherenceAdmission' 'KatLang.IdentityCoherenceAdmission' @(
        'identityTrustingCheckProgramAdmission', 'identityTrustingCheckAlgorithmAdmission'
        'identityTrustingValidateAlgorithm', 'identityTrustingValidateExplicitParamOutputInvariantExpr'
        'identityTrustingWithAdmittedProgram', 'identityTrustingRunResultM', 'identityRefusal?'
        'checkProgramAdmission_eq_identityTrusting', 'identityTrustingCheckProgramAdmission_eq'
        'checkProgramAdmission_declarationIdentity', 'identityRefusal?_eq_none', 'identityRefusal?_some'
        'checkAlgorithmAdmission_eq_identityTrusting', 'validateAlgorithm_runState_identityTrusting'
        'receivedIdentityRefusal?', 'identityTrustingValidate_runState', 'identityTrustingValidate_eq'
        'identityTrustingWithAdmittedProgram_runState', 'withAdmittedProgram_runState_identityTrusting'
        'identityTrustingWithAdmittedProgram_eq', 'identityTrustingRunResultM_eq', 'runResultM_runState_identityTrusting'
        'Witness.program'
    )
    New-FrozenClaim 'E-6' 'InternalStepAdmission' 'KatLang.InternalStepAdmission' @(
        'stepAdmittingCheckProgramAdmission', 'stepAdmittingCheckAlgorithmAdmission'
        'stepAdmittingValidateExplicitParamOutputInvariantExpr', 'stepAdmittingValidateAlgorithm'
        'stepAdmittingWithAdmittedProgram', 'stepAdmittingRunResultM', 'stepRefusal?'
        'checkProgramAdmission_eq_stepAdmitting', 'stepAdmittingCheckProgramAdmission_eq'
        'checkProgramAdmission_internalStep', 'stepRefusal?_eq_none', 'stepRefusal?_some'
        'stepAdmittingCheckProgramAdmission_internalMaterializer', 'checkAlgorithmAdmission_eq_stepAdmitting'
        'checkAlgorithmAdmission_internalStep', 'validateAlgorithm_runState_stepAdmitting', 'receivedStepRefusal?'
        'stepAdmittingValidate_runState', 'stepAdmittingValidate_eq', 'stepAdmittingWithAdmittedProgram_runState'
        'withAdmittedProgram_runState_stepAdmitting', 'stepAdmittingWithAdmittedProgram_eq'
        'stepAdmittingRunResultM_eq', 'runResultM_runState_stepAdmitting', 'Witness.program'
        'Witness.programs_differ', 'Witness.algorithms_differ', 'Witness.refused'
    )
    New-FrozenClaim 'E-6' 'DeclarationStructureAdmission' 'KatLang.DeclarationStructureAdmission' @(
        'structureTrustingCheckProgramAdmission', 'structureTrustingCheckAlgorithmAdmission'
        'structureTrustingValidateExplicitParamOutputInvariantExpr', 'structureTrustingValidateAlgorithm'
        'structureTrustingWithAdmittedProgram', 'structureTrustingRunResultM', 'structureRefusal?'
        'checkProgramAdmission_eq_structureTrusting', 'structureTrustingCheckProgramAdmission_eq'
        'checkProgramAdmission_declarationStructure', 'structureRefusal?_eq_none', 'structureRefusal?_some'
        'declarationStructureViolation?_some', 'checkAlgorithmAdmission_eq_structureTrusting'
        'checkAlgorithmAdmission_declarationStructure', 'validateAlgorithm_runState_structureTrusting'
        'receivedStructureRefusal?', 'structureTrustingValidate_runState', 'structureTrustingValidate_eq'
        'structureTrustingWithAdmittedProgram_runState', 'withAdmittedProgram_runState_structureTrusting'
        'structureTrustingWithAdmittedProgram_eq', 'structureTrustingRunResultM_eq', 'runResultM_runState_structureTrusting'
        'Witness.opensProgram', 'Witness.bodyProgram'
    )
    New-FrozenClaim 'E-6' 'DuplicateNameAdmission' 'KatLang.DuplicateNameAdmission' @(
        'duplicateAdmittingCheckProgramAdmission', 'duplicateAdmittingCheckAlgorithmAdmission'
        'duplicateAdmittingValidateExplicitParamOutputInvariantExpr', 'duplicateAdmittingValidateAlgorithm'
        'duplicateAdmittingWithAdmittedProgram', 'duplicateAdmittingRunResultM', 'duplicateRefusal?'
        'checkProgramAdmission_eq_duplicateAdmitting', 'duplicateAdmittingCheckProgramAdmission_eq'
        'checkProgramAdmission_duplicateName', 'duplicateRefusal?_eq_none', 'duplicateRefusal?_some'
        'duplicateNameViolation?_some', 'duplicateNameViolation?_eq_none_iff', 'duplicateNameViolation?_of_admitted'
        'checkAlgorithmAdmission_eq_duplicateAdmitting', 'checkAlgorithmAdmission_duplicateName'
        'validateAlgorithm_runState_duplicateAdmitting', 'receivedDuplicateRefusal?'
        'duplicateAdmittingValidate_runState', 'duplicateAdmittingValidate_eq'
        'duplicateAdmittingWithAdmittedProgram_runState', 'withAdmittedProgram_runState_duplicateAdmitting'
        'duplicateAdmittingWithAdmittedProgram_eq', 'duplicateAdmittingRunResultM_eq'
        'runResultM_runState_duplicateAdmitting', 'Witness.unread', 'Witness.failingRowFirst', 'Witness.hostLevel'
        'Witness.shadowedHostLevel', 'Witness.family', 'Witness.aliasOwn', 'Witness.openedProvider'
    )
    New-FrozenClaim 'E-27' 'BodyAdmission' 'KatLang.BodyAdmission' @(
        'legacyReadRows_eq', 'legacyPreparedCore_eq', 'legacyExplicitItems_eq', 'step_eq_legacy'
        'fuel_eq_legacy'
    )
    New-FrozenClaim 'E-28' 'SelectionLoop' 'KatLang.SelectionLoop' @(
        'legacySelectPosition_eq', 'legacySelectWith_eq', 'legacySelectPositionsWith_eq'
        'legacySelectViewWith_eq', 'step_eq_legacy', 'fuel_eq_legacy', 'production_eq_legacy'
    )
    New-FrozenClaim 'E-29' 'ParentPropertyLookup' 'KatLang.ParentPropertyLookup' @(
        'lookupInParentsDirect_eq_legacy', 'lookupInParentsStructuralProperty_eq_legacy'
        'legacy_direct_is_structural'
    )
    New-FrozenClaim 'E-29' 'TotalLeaves' 'KatLang.TotalLeaves' @(
        'lookupInParentsDirect_equation'
    )
    New-FrozenClaim 'E-30' 'MemberAdmission' 'KatLang.MemberAdmission' @(
        'admitMember?_eq_legacy', 'memberAccessible?_eq_legacy'
    )
    New-FrozenClaim 'E-30' 'MemberAdmissionSites' 'KatLang.MemberAdmissionSites' @(
        'selectDotEdge_eq_legacy', 'openNavigateWith_eq_legacy', 'resolveAlgForOpen_eq_legacy'
        'lookupOpenProperties_eq_legacy', 'noteOpenAccess_eq_legacy', 'lookupLexicalPropertyNoted_eq_legacy'
        'aliasStepNavigateWith_eq_legacy', 'classifyPlanRouteWith_eq_legacy'
        'projectNeedStructuralMember_eq_legacy', 'resolveDotReceiver_eq_legacy'
        'evalDotCallCounted_eq_legacy', 'step_eq_legacy', 'fuel_eq_legacy', 'historicalSelectDotEdge_member_evidence'
    )
    New-FrozenClaim 'E-31' 'CellInputsErasure' 'KatLang.CellInputsErasure' @(
        'withLeast', 'consistent_iff_derived', 'note_consistent', 'admit_consistent'
        'dependsBelow_agree_iff_consistent', 'refusalFor_agree_iff_consistent', 'legacy_dependsBelow_default'
        'legacy_refusalFor_default', 'legacy_dependsBelow_note', 'legacy_answers_foldl'
        'reuseRetainedCell_corresponds', 'reuseRetainedCell_enters_channel', 'erase_cellAddresses'
        'reuseRetainedCell_soundI', 'Corresponds.derived', 'synthetic_least_without_reads'
        'synthetic_reads_without_least', 'erase_aliasCells', 'erase_aliasCells_text', 'withLeastState_erase'
        'erase_withLeastState', 'consistent_state_iff_derived'
    )
    New-FrozenClaim 'E-31' 'CellInputsErasureReplay' 'KatLang.CellInputsErasure' @(
        'legacyHistory_agrees', 'legacyReplay_answer', 'legacyHistory_evalFuel'
    )
    New-FrozenClaim 'E-32' 'BoundCollectionAlternatives' 'KatLang.BoundCollectionAlternatives' @(
        'ProductBoundSequenceBuiltinArguments.iterationItems'
    )
    New-FrozenClaim 'E-32' 'IterationItemsErasure' 'KatLang.IterationItemsErasure' @(
        'prepare_items', 'legacyBind_eq', 'legacyBind_consistent', 'legacyApply_eq', 'legacyStep_translate'
        'legacyFuel_eq', 'legacyBreakAt_eq', 'LegacyOracle.consistent_iff', 'legacyStep_of_consistent'
        'legacyStep_congr', 'syntheticOracle_step', 'legacyBoundV_iff', 'legacyCanon_iff'
        'erase_legacyShiftBound', 'legacyStep_translate_current', 'legacyFuel_current'
        'legacyBreakAt_current', 'legacyFuel_other', 'legacyFuel_bind', 'legacyBoundV_current'
        'legacyCanon_current', 'legacyShiftBound_current'
    )
    New-FrozenClaim 'E-32' 'IterationItemsErasureContracts' 'KatLang.IterationItemsErasure' @(
        'legacyApply_bind_then_resume', 'legacyApply_resume_sequential', 'apply_bind_then_resume'
        'apply_bind_then_resume_current'
    )
    New-FrozenClaim 'E-32' 'HeapInsertionCalls' 'KatLang' @(
        'HeapInsertion.historicalShiftBound'
    ) -QualifiedCitationOnly
    New-FrozenClaim 'E-32' 'HeapInsertionPendingCandidates' 'KatLang' @(
        'HeapInsertionPendingCandidates.legacyShiftBound_current_candidates'
    ) -QualifiedCitationOnly
    New-FrozenClaim 'E-32' 'HandBuiltCallbackStages' 'KatLang' @(
        'HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence'
    ) -QualifiedCitationOnly
    New-FrozenClaim 'E-32' 'HandBuiltCallbackStages' 'KatLang.HandBuiltCallbackStages' @(
        'historicalEvalStep', 'historicalEvalFuel', 'historicalOpenBreakAt'
    ) -QualifiedCitationOnly
    New-FrozenClaim 'E-33' 'BoundCollectionAlternatives' 'KatLang.BoundCollectionAlternatives' @(
        'toProduct', 'ofProduct', 'ofProduct_toProduct', 'wellFormed_iff', 'WellFormed', 'productBind_eq'
        'productBind_ofProduct', 'productBind_wellFormed', 'productApply_eq', 'productApply_translate'
        'productStep_eq', 'productStep_translate', 'productFuel_eq', 'productFuel_other', 'productFuel_bind'
        'productBreakAt_eq', 'ProductOracle.wellFormed_iff', 'translate_erased_iff'
        'contradictoryOracle_bind', 'contradictoryOracle_step', 'productBoundV_toProduct'
        'productCanon_toProduct', 'productBoundV_ofProduct', 'productCanon_ofProduct'
        'productBoundV_iff_of_wellFormed', 'productCanon_iff_of_wellFormed', 'contradictory_boundV'
        'contradictory_canon', 'toProduct_shiftBound', 'shiftBound_ofProduct', 'productApply_translate_current'
        'productStep_eq_current', 'contradictoryOracle_cellCallbacks', 'productStep_translate_differs'
        'productApply_translate_checked', 'productStep_eq_checked', 'contradictoryOracle_checkedCallbacks'
    )
    New-FrozenClaim 'E-33' 'BoundCollectionAlternativesContracts' 'KatLang.BoundCollectionAlternatives' @(
        'productApply_sound', 'productApply_canon', 'productApply_pres', 'productApply_disciplined'
        'productApply_linkDisc', 'productApply_actDisc', 'productApply_pubDisc'
        'productApply_bind_then_resume', 'productApply_resume_sequential', 'apply_bind_then_resume'
        'productStep_sound', 'productStep_canon', 'historicalStep_sound', 'historicalStep_canon'
        'count_application_value_former', 'count_one_count_value_former'
    )
    New-FrozenClaim 'E-33' 'HandBuiltCallbackStages' 'KatLang' @(
        'HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence'
    )
    New-FrozenClaim 'E-33' 'HandBuiltCallbackStages' 'KatLang.HandBuiltCallbackStages' @(
        'historicalEvalStep', 'historicalEvalFuel', 'historicalOpenBreakAt', 'CellCallback'
        'historicalApply_eq_current', 'historicalEvalStep_eq_current', 'historicalEvalStep_other'
        'Witness.consumers_differ', 'Witness.steps_differ', 'callbackCell_needAlgorithm'
        'callbackCell_algorithm', 'directCallback_read', 'historicalAccessor_on_original_heap'
        'historicalApply_eq_checked', 'historicalEvalStep_eq_checked', 'checkWitness_consumers_differ'
    )
    New-FrozenClaim 'E-33' 'StageControlCheck' 'KatLang' @(
        'StageControlCheck.uncheckedApplyBuiltinCountedSequence', 'StageControlCheck.uncheckedEvalStep'
        'StageControlCheck.Witness.consumers_differ', 'StageControlCheck.Witness.steps_differ'
        'StageControlCheck.Witness.adapters_differ'
    )
    New-FrozenClaim 'E-33' 'StageControlCheck' 'KatLang.StageControlCheck' @(
        'uncheckedStageCallback', 'uncheckedApplyBuiltinCountedSequence', 'uncheckedEvalStep', 'StageControls'
        'check_ok', 'check_refused', 'check_stateless', 'CheckedCallback', 'uncheckedApply_eq_current'
        'uncheckedEvalStep_eq_current', 'current_refuses'
    )
    New-FrozenClaim 'E-33' 'HeapInsertionCalls' 'KatLang' @(
        'HeapInsertion.historicalShiftBound'
    ) -QualifiedCitationOnly
    New-FrozenClaim 'E-33' 'HeapInsertionPendingCandidates' 'KatLang' @(
        'HeapInsertionPendingCandidates.toProduct_shiftBound_current'
    ) -QualifiedCitationOnly
    New-FrozenClaim 'E-33' 'HeapInsertionPendingCandidates' 'KatLang.HeapInsertionPendingCandidates' @(
        'shiftBound_ofProduct_current'
    ) -QualifiedCitationOnly
    New-FrozenClaim 'E-34' 'BodyAdmissionDecision' 'KatLang.BodyAdmissionDecision' @(
        'legacyCheck', 'legacyCheck_eq', 'legacyCheck_funext', 'legacyCheck_bind_runState'
    )
    New-FrozenClaim 'E-39' 'DotMemberDuplicateRefusal' 'KatLang.DotMemberDuplicateRefusal' @(
        'historicalSelectDotEdge', 'historicalAliasStepNavigateWith', 'historicalClassifyPlanRouteWith'
        'historicalProjectNeedStructuralMember', 'historicalResolveDotReceiver?', 'historicalEvalDotCallCounted'
        'historicalEvalStep', 'historicalEvalFuel', 'historicalEvalFuel_succ', 'selectDotEdge_refuses'
        'historicalSelectDotEdge_error', 'selectDotEdge_eq_historical', 'aliasStepNavigateWith_eq_historical'
        'classifyPlanRouteWith_eq_historical', 'projectNeedStructuralMember_eq_historical'
        'resolveDotReceiver_eq_historical', 'evalDotCallCounted_eq_historical', 'historicalEvalStep_other'
        'Witness.current_refuses', 'Witness.historical_selects', 'Witness.decisions_differ', 'Witness.walk_refuses'
        'Witness.historical_walk_selects', 'Witness.walks_differ'
    )
    New-FrozenClaim 'E-39' 'OpenStepDuplicateRefusal' 'KatLang.OpenStepDuplicateRefusal' @(
        'historicalOpenNavigateWith', 'historicalResolveAlgForOpen', 'openNavigateWith_refuses', 'resolveAlgForOpen_refuses'
        'openNavigateWith_eq_historical', 'openNavigateWith_run', 'resolveAlgForOpen_run'
    )
    New-FrozenClaim 'E-39' 'OpenStepDuplicateRefusal' 'KatLang' @(
        'OpenStepDuplicateRefusal.Witness.walk_refuses', 'OpenStepDuplicateRefusal.Witness.historical_walk_selects'
        'OpenStepDuplicateRefusal.Witness.walks_differ', 'OpenStepDuplicateRefusal.Witness.resolution_refuses'
        'OpenStepDuplicateRefusal.Witness.historical_resolution_selects', 'OpenStepDuplicateRefusal.Witness.resolutions_differ'
    )

    # Every declaration the retention section names: the witnesses that separate a retained
    # statement from its successor, the restated statements, and the current forms they name.
    New-SectionClaim 'IterationItemsErasure' 'KatLang.IterationItemsErasure' @(
        'legacyStep_of_consistent', 'legacyStep_translate_current', 'syntheticOracle', 'syntheticRecord'
        'syntheticOracle_differs', 'legacyShiftBound_current', 'legacyFuel_current', 'legacyBreakAt_current'
        'legacyFuel_other', 'legacyFuel_bind'
    )
    New-SectionClaim 'IterationItemsErasureContracts' 'KatLang.IterationItemsErasure' @(
        'apply_bind_then_resume_current'
    )
    New-SectionClaim 'BoundCollectionAlternatives' 'KatLang.BoundCollectionAlternatives' @(
        'productStep_eq', 'productStep_translate', 'contradictoryRecord', 'contradictoryOracle_bind'
        'contradictoryOracle_step', 'toProduct_shiftBound', 'shiftBound_ofProduct', 'productApply_eq'
        'productApply_translate', 'productFuel_eq', 'productFuel_other', 'productFuel_bind', 'productBreakAt_eq'
        'contradictoryOracle_cellCallbacks', 'productApply_translate_current', 'productStep_eq_current'
        'productApply_translate_checked', 'productStep_eq_checked', 'contradictoryOracle_checkedCallbacks'
    )
    New-SectionClaim 'BoundCollectionAlternatives' 'KatLang' @(
        'BoundCollectionAlternatives.productStep_translate_differs'
    )
    New-SectionClaim 'BoundCollectionAlternativesContracts' 'KatLang.BoundCollectionAlternatives' @(
        'productStep_sound', 'productStep_canon', 'apply_bind_then_resume', 'historicalStep_sound'
        'historicalStep_canon'
    )
    New-SectionClaim 'HeapInsertionCalls' 'KatLang' @(
        'HeapInsertion.shiftBound', 'HeapInsertion.historicalShiftBound'
    )
    New-SectionClaim 'HeapInsertionCalls' 'KatLang.HeapInsertion' @(
        'shiftBound', 'shiftRet'
    )
    New-SectionClaim 'HeapInsertion' 'KatLang.HeapInsertion' @(
        'shiftResult', 'shiftCandidates', 'shiftResult_fix'
    )
    New-SectionClaim 'HeapInsertionPendingCandidates' 'KatLang' @(
        'HeapInsertionPendingCandidates.Witness.tables_differ'
    )
    New-SectionClaim 'HeapInsertionPendingCandidates' 'KatLang.HeapInsertionPendingCandidates' @(
        'legacyShiftBound_current_candidates', 'shiftBound_ofProduct_current', 'toProduct_shiftBound_current'
        'shiftBound_eq_historicalShiftBound_iff'
    )
    New-SectionClaim 'PlanAlgorithmBridge' 'KatLang.PlanAlgorithmBridge' @(
        'BodyInserted', 'inserted_production', 'inserted_receiver_read', 'inserted_tail'
        'algorithm_bridge_dot_of_bodies', 'algorithm_bridge_grouped_of_bodies'
    )
    New-SectionClaim 'KatLang' 'KatLang' @(
        'AdmissionViolation', 'AdmissionViolation.declarationConflict', 'AdmissionViolation.internalOperation'
        'DeclarationField', 'declarationViolation?', 'AdmissionViolation.duplicateProperty', 'duplicateNameViolation?'
        'DeclarationField.ownerView', 'DeclarationField.ownerOpens', 'ownerViewConflictMessage', 'ownerOpensConflictMessage'
        'AdmissionViolation.precedesInternalOperations', 'Expr.heldInternalOperations', 'PropertyIdentity'
        'checkProgramAdmission'
        'checkAlgorithmAdmission', 'LazyList.callbackCell', 'LazyList.checkStageCallback', 'LazyList.stageCallback'
        'withAdmittedProgram', 'checkIncomingProgram', 'Expr.holdsActivatedHostLevel', 'memberDuplicate?'
        'resolveAlgForOpen', 'openNavigateWith', 'openStructure'
    )
    # The rules and violations that the one declaration rule replaced (owner decision of 2026-12-10, option B-2)
    # are definitions of the module that keeps them for the frozen layers; the section cites their former spellings.
    New-SectionClaim 'FormerDeclarationRules' 'KatLang' @(
        'AdmissionViolation.internalMaterializer', 'AdmissionViolation.aliasDeclarationFieldConflict'
        'AdmissionViolation.propertyIdentityConflict', 'AdmissionViolation.ownerViewConflict'
        'AdmissionViolation.internalMapElement', 'AdmissionViolation.internalFilterVerdict'
        'AdmissionViolation.internalTakeVerdict', 'AdmissionViolation.ownerOpensConflict'
        'AdmissionViolation.algorithmBodyConflict', 'hostProvenanceViolation?', 'aliasDeclarationViolation?'
        'aliasDeclarationFieldViolation?', 'declarationIdentityViolation?', 'internalStepViolation?'
        'declarationStructureViolation?', 'viewRetainingSameDeclaringScope'
        'FormerDeclarationRules.viewAdmittingCheckProgramAdmission'
        'FormerDeclarationRules.viewAdmittingCheckAlgorithmAdmission'
        'FormerDeclarationRules.viewAdmittingValidateExplicitParamOutputInvariant'
        'FormerDeclarationRules.viewAdmittingValidateExplicitParamOutputInvariantExpr'
        'FormerDeclarationRules.viewAdmittingWithAdmittedProgram', 'FormerDeclarationRules.viewAdmittingRunResultM'
        'FormerDeclarationRules.ViewAdmitted', 'FormerDeclarationRules.viewAdmittingCheckProgramAdmission_ok_iff'
        'FormerDeclarationRules.public_refused_aliasDeclaration'
        'FormerDeclarationRules.public_refused_aliasDeclarationField'
        'FormerDeclarationRules.public_refused_declarationIdentity'
        'FormerDeclarationRules.public_refused_internalStep'
        'FormerDeclarationRules.public_refused_declarationStructure', 'FormerDeclarationRules.public_refused_ownerOpens'
        'FormerDeclarationRules.public_refused_algorithmBody', 'FormerDeclarationRules.public_refused_ownerView_exact'
    )
    New-SectionClaim 'ValidationFrameGuards' 'KatLang' @(
        'ValidationFrameGuards.declarationCases'
    )
    New-SectionClaim 'AliasDeclarationConverse' 'KatLang' @(
        'AliasDeclarationConverse.public_refused_context', 'AliasDeclarationConverse.public_refused_first_conflict'
    )
    New-SectionClaim 'PureAdmission' 'KatLang.PureAdmission' @(
        'legacyBranchArities_eq', 'legacyAlgorithmTree_eq', 'legacyScopeTree_eq', 'legacyExprTree_eq'
        'legacyValidate_runState', 'legacyValidateAlgorithm_runState', 'legacyValidate_eq'
        'legacyValidateAlgorithm_eq', 'legacyRunResultM_eq'
    )
    New-SectionClaim 'TypedAdmission' 'KatLang.TypedAdmission' @(
        'untypedCheckAlgorithmAdmission_eq', 'untypedValidateAlgorithm_eq', 'untypedValidateAlgorithm_runState'
        'untypedHostProvenanceViolation?', 'untypedCheckProgramAdmission', 'untypedCheckAlgorithmAdmission'
        'untypedValidate_runState', 'untypedCheckProgramAdmission_eq', 'untypedValidate_eq', 'untypedRunResultM_eq'
    )
    New-SectionClaim 'HandBuiltCallbackStages' 'KatLang' @(
        'HandBuiltCallbackStages.Witness.steps_differ', 'HandBuiltCallbackStages.CellCallback'
        'HandBuiltCallbackStages.checkWitness_consumers_differ'
    )
    New-SectionClaim 'HandBuiltCallbackStages' 'KatLang.HandBuiltCallbackStages' @(
        'historicalApplyBuiltinCountedSequence', 'historicalEvalStep', 'historicalEvalFuel', 'historicalOpenBreakAt'
        'historicalAccessor_on_original_heap', 'historicalApply_eq_current', 'historicalEvalStep_eq_current'
        'historicalApply_eq_checked', 'historicalEvalStep_eq_checked'
    )
    New-SectionClaim 'StageControlCheck' 'KatLang' @(
        'StageControlCheck.Witness.consumers_differ', 'StageControlCheck.Witness.steps_differ'
        'StageControlCheck.Witness.adapters_differ', 'StageControlCheck.CheckedCallback'
    )
    New-SectionClaim 'StageControlCheck' 'KatLang.StageControlCheck' @(
        'uncheckedStageCallback', 'uncheckedApplyBuiltinCountedSequence', 'uncheckedEvalStep'
        'uncheckedApply_eq_current', 'uncheckedEvalStep_eq_current', 'current_refuses'
    )
    New-SectionClaim 'HeapInsertionPendingStages' 'KatLang.HeapInsertionPendingStages' @(
        'pendingExit_total', 'pendingExitAt_iff', 'map_pending_run', 'filter_pending_run', 'map_step_appends'
        'filter_step_appends', 'stageCallback_cell_appends'
    )
    New-SectionClaim 'SuppliedCallbackCells' 'KatLang.SuppliedCallbackCells' @(
        'bind_suppliedCell', 'suppliedCallback', 'historicalApply_eq_current_of_binder', 'historicalEvalStep_eq_on'
        'replay_eq_of', 'replay_eq', 'fuel_agree', 'fuel_agree_from', 'callbackSupplyDomain', 'evalStep_congr_source'
        'sourceFuel_agree', 'sourceRoot_agree', 'checkedCallback_of_controlsFrom', 'bind_checkedCallback'
        'EmptyPending.map_supplied', 'EmptyPending.filter_supplied'
    )
    New-SectionClaim 'MaterializerAdmission' 'KatLang' @(
        'MaterializerAdmission.Witness.checks_differ', 'MaterializerAdmission.newlyRefused'
    )
    New-SectionClaim 'MaterializerAdmission' 'KatLang.MaterializerAdmission' @(
        'historicalCheckProgramAdmission', 'historicalValidateExplicitParamOutputInvariantExpr'
        'historicalWithAdmittedProgram', 'historicalRunResultM', 'historicalCheckProgramAdmission_eq'
        'historicalValidate_eq', 'historicalWithAdmittedProgram_eq', 'historicalRunResultM_eq'
        'checkProgramAdmission_eq_historical', 'withAdmittedProgram_runState_historical'
        'runResultM_runState_historical', 'checkProgramAdmission_internalMaterializer'
    )
    New-SectionClaim 'AliasFieldAdmission' 'KatLang' @(
        'AliasFieldAdmission.Witness.program', 'AliasFieldAdmission.fieldRefusal?'
        'AliasFieldAdmission.checkProgramAdmission_fieldConflict'
    )
    New-SectionClaim 'AliasFieldAdmission' 'KatLang.AliasFieldAdmission' @(
        'targetOnlyCheckAlgorithmAdmission', 'targetOnlyValidateAlgorithm'
        'checkAlgorithmAdmission_eq_targetOnly', 'validateAlgorithm_runState_targetOnly'
        'targetOnlyCheckProgramAdmission', 'targetOnlyValidateExplicitParamOutputInvariantExpr'
        'targetOnlyWithAdmittedProgram', 'targetOnlyRunResultM', 'targetOnlyCheckProgramAdmission_eq'
        'targetOnlyValidate_eq', 'targetOnlyWithAdmittedProgram_eq', 'targetOnlyRunResultM_eq'
        'checkProgramAdmission_eq_targetOnly', 'withAdmittedProgram_runState_targetOnly', 'runResultM_runState_targetOnly'
    )
    New-SectionClaim 'HostActivationAdmission' 'KatLang' @(
        'HostActivationAdmission.Witness.refused'
    )
    New-SectionClaim 'HostActivationAdmission' 'KatLang.HostActivationAdmission' @(
        'identifiedOnlyWithAdmittedProgram', 'identifiedOnlyRunResultM', 'identifiedOnlyWithAdmittedProgram_eq'
        'identifiedOnlyRunResultM_eq', 'withAdmittedProgram_runState_identifiedOnly', 'runResultM_runState_identifiedOnly'
        'identifiedOnlyWithAdmittedProgram_split', 'identifiedOnlyWithAdmittedProgram_runState'
    )
    New-SectionClaim 'IdentityCoherenceAdmission' 'KatLang' @(
        'IdentityCoherenceAdmission.Witness.program'
        'IdentityCoherenceAdmission.checkProgramAdmission_declarationIdentity'
    )
    New-SectionClaim 'IdentityCoherenceAdmission' 'KatLang.IdentityCoherenceAdmission' @(
        'identityTrustingCheckProgramAdmission', 'identityTrustingCheckAlgorithmAdmission'
        'identityTrustingValidateAlgorithm', 'identityTrustingValidateExplicitParamOutputInvariantExpr'
        'identityTrustingWithAdmittedProgram', 'identityTrustingRunResultM', 'identityTrustingCheckProgramAdmission_eq'
        'identityTrustingValidate_eq', 'identityTrustingWithAdmittedProgram_eq', 'identityTrustingRunResultM_eq'
        'checkProgramAdmission_eq_identityTrusting', 'checkAlgorithmAdmission_eq_identityTrusting'
        'validateAlgorithm_runState_identityTrusting', 'withAdmittedProgram_runState_identityTrusting'
        'runResultM_runState_identityTrusting', 'checkProgramAdmission_declarationIdentity'
    )
    New-SectionClaim 'InternalStepAdmission' 'KatLang' @(
        'InternalStepAdmission.Witness.program', 'InternalStepAdmission.stepRefusal?'
        'InternalStepAdmission.receivedStepRefusal?', 'InternalStepAdmission.Witness.refused'
        'InternalStepAdmission.checkProgramAdmission_internalStep'
        'InternalStepAdmission.checkAlgorithmAdmission_internalStep'
        'InternalStepAdmission.Witness.programs_differ', 'InternalStepAdmission.Witness.algorithms_differ'
    )
    New-SectionClaim 'InternalStepAdmission' 'KatLang.InternalStepAdmission' @(
        'stepAdmittingCheckProgramAdmission', 'stepAdmittingCheckAlgorithmAdmission', 'stepAdmittingValidateAlgorithm'
        'stepAdmittingValidateExplicitParamOutputInvariantExpr', 'stepAdmittingWithAdmittedProgram'
        'stepAdmittingRunResultM', 'stepAdmittingCheckProgramAdmission_eq', 'stepAdmittingValidate_eq'
        'stepAdmittingWithAdmittedProgram_eq', 'stepAdmittingRunResultM_eq', 'checkProgramAdmission_eq_stepAdmitting'
        'checkAlgorithmAdmission_eq_stepAdmitting', 'validateAlgorithm_runState_stepAdmitting'
        'withAdmittedProgram_runState_stepAdmitting', 'runResultM_runState_stepAdmitting'
    )
    New-SectionClaim 'DeclarationStructureAdmission' 'KatLang' @(
        'DeclarationStructureAdmission.Witness.opensProgram', 'DeclarationStructureAdmission.structureRefusal?'
        'DeclarationStructureAdmission.receivedStructureRefusal?'
        'DeclarationStructureAdmission.checkProgramAdmission_declarationStructure'
        'DeclarationStructureAdmission.checkAlgorithmAdmission_declarationStructure'
    )
    New-SectionClaim 'DeclarationStructureAdmission' 'KatLang.DeclarationStructureAdmission' @(
        'structureTrustingCheckProgramAdmission', 'structureTrustingCheckAlgorithmAdmission'
        'structureTrustingValidateAlgorithm', 'structureTrustingValidateExplicitParamOutputInvariantExpr'
        'structureTrustingWithAdmittedProgram', 'structureTrustingRunResultM', 'structureTrustingCheckProgramAdmission_eq'
        'structureTrustingValidate_eq', 'structureTrustingWithAdmittedProgram_eq', 'structureTrustingRunResultM_eq'
        'checkProgramAdmission_eq_structureTrusting', 'checkAlgorithmAdmission_eq_structureTrusting'
        'validateAlgorithm_runState_structureTrusting', 'withAdmittedProgram_runState_structureTrusting'
        'runResultM_runState_structureTrusting'
    )
    New-SectionClaim 'DuplicateNameAdmission' 'KatLang' @(
        'DuplicateNameAdmission.Witness.unread', 'DuplicateNameAdmission.duplicateRefusal?'
        'DuplicateNameAdmission.receivedDuplicateRefusal?'
        'DuplicateNameAdmission.checkProgramAdmission_duplicateName'
        'DuplicateNameAdmission.duplicateNameViolation?_of_admitted'
        'DuplicateNameAdmission.checkAlgorithmAdmission_duplicateName'
    )
    New-SectionClaim 'DuplicateNameAdmission' 'KatLang.DuplicateNameAdmission' @(
        'duplicateAdmittingCheckProgramAdmission', 'duplicateAdmittingCheckAlgorithmAdmission'
        'duplicateAdmittingValidateAlgorithm', 'duplicateAdmittingValidateExplicitParamOutputInvariantExpr'
        'duplicateAdmittingWithAdmittedProgram', 'duplicateAdmittingRunResultM', 'duplicateAdmittingCheckProgramAdmission_eq'
        'duplicateAdmittingValidate_eq', 'duplicateAdmittingWithAdmittedProgram_eq', 'duplicateAdmittingRunResultM_eq'
        'checkProgramAdmission_eq_duplicateAdmitting', 'checkAlgorithmAdmission_eq_duplicateAdmitting'
        'validateAlgorithm_runState_duplicateAdmitting', 'withAdmittedProgram_runState_duplicateAdmitting'
        'runResultM_runState_duplicateAdmitting'
    )
    New-SectionClaim 'AdmittedSet' 'KatLang' @(
        'AdmittedSet.Admitted', 'AdmittedSet.AdmittedReceived', 'AdmittedSet.AdmittedRoot'
        'AdmittedSet.public_refused_internalMaterializer', 'AdmittedSet.public_refused_declaration'
        'AdmittedSet.public_refused_internalOperation', 'AdmittedSet.public_refused_duplicateName'
        'AdmittedSet.internalOperationViolation?_eq_scans'
    )
    New-SectionClaim 'BodyAdmissionDecision' 'KatLang.BodyAdmissionDecision' @(
        'legacyCheck'
    )
    New-SectionClaim 'DotMemberDuplicateRefusal' 'KatLang' @(
        'DotMemberDuplicateRefusal.Witness.decisions_differ', 'DotMemberDuplicateRefusal.Witness.walks_differ'
    )
    New-SectionClaim 'DotMemberDuplicateRefusal' 'KatLang.DotMemberDuplicateRefusal' @(
        'historicalSelectDotEdge', 'historicalAliasStepNavigateWith', 'historicalClassifyPlanRouteWith'
        'historicalProjectNeedStructuralMember', 'historicalResolveDotReceiver?', 'historicalEvalDotCallCounted'
        'historicalEvalStep', 'historicalEvalFuel', 'selectDotEdge_eq_historical', 'aliasStepNavigateWith_eq_historical'
        'classifyPlanRouteWith_eq_historical', 'projectNeedStructuralMember_eq_historical'
        'resolveDotReceiver_eq_historical', 'evalDotCallCounted_eq_historical', 'historicalEvalStep_other'
    )
    New-SectionClaim 'MemberAdmissionSites' 'KatLang.MemberAdmissionSites' @(
        'selectDotEdge_eq_legacy', 'aliasStepNavigateWith_eq_legacy', 'classifyPlanRouteWith_eq_legacy'
        'projectNeedStructuralMember_eq_legacy', 'resolveDotReceiver_eq_legacy', 'evalDotCallCounted_eq_legacy'
        'step_eq_legacy', 'fuel_eq_legacy', 'selectDotEdge_member_evidence', 'historicalSelectDotEdge_member_evidence'
        'openNavigateWith_eq_legacy', 'resolveAlgForOpen_eq_legacy'
    )
    New-SectionClaim 'OpenStepDuplicateRefusal' 'KatLang' @(
        'OpenStepDuplicateRefusal.Witness.walks_differ', 'OpenStepDuplicateRefusal.Witness.resolutions_differ'
        'OpenStepDuplicateRefusal.openNavigateWith_eq_historical', 'OpenStepDuplicateRefusal.openNavigateWith_run'
        'OpenStepDuplicateRefusal.resolveAlgForOpen_run'
    )
    New-SectionClaim 'OpenStepDuplicateRefusal' 'KatLang.OpenStepDuplicateRefusal' @(
        'historicalOpenNavigateWith', 'historicalResolveAlgForOpen'
    )
    New-SectionClaim 'OpenTargetHeadPrecheck' 'KatLang' @(
        'OpenTargetHeadPrecheck.resolveAlgForOpenArmChecked', 'OpenTargetHeadPrecheck.resolveOpen_eq_armChecked'
    )
)

# The retention section's other code spans: they name no KatLang declaration. Besides these, the
# section may cite a listed module, with or without `.lean`, and a commit, which is not checked here.
$sectionProse = @(
    'Except Error Unit', 'untyped', 'untyped*_eq', 'map', 'filter', 'List.map', 'M([tick()], [3])', 'propext'
    'Classical.choice', 'Quot.sound', 'G', 'open'
)

# The owner retained the E-32 and E-33 layers, including public theorems the ledger describes
# collectively. Pin each through its supported import, along with the cited definitions and witnesses.
# A pin records the declaration kind and the shape of the type, independently of term binder names.
# A definition's pin also records the shape of its value, so a body replaced under the same type fails.
# Every definition of the layers' modules that a pinned type or value names is pinned too, cited or not.
# Change a pin only under the retention rule, in the change that restates the declaration, or after the
# toolchain review in docs/testing-and-validation.md; -ShowPins prints the pins as computed.
$frozenModules = @('IterationItemsErasure', 'IterationItemsErasureContracts',
                   'BoundCollectionAlternatives', 'BoundCollectionAlternativesContracts')
$pinnedRows = @('E-32', 'E-33')
$witnessModules = $frozenModules + @('HeapInsertionPendingCandidates', 'HandBuiltCallbackStages', 'StageControlCheck')
# The modules of the two layers, the consumers frozen after 2026-12-03 included.
$layerModules = $frozenModules + @('HandBuiltCallbackStages', 'StageControlCheck')
$statementPins = @{
    BoundCollectionAlternatives = @'
KatLang.BoundCollectionAlternatives.contradictory_boundV theorem 6ac7365185f4f0a9
KatLang.BoundCollectionAlternatives.contradictory_canon theorem ac2416365f65acd8
KatLang.BoundCollectionAlternatives.contradictory_not_wellFormed theorem 13bbef6cd9efddc7
KatLang.BoundCollectionAlternatives.contradictory_ofProduct theorem 66bf11d4aa847b16
KatLang.BoundCollectionAlternatives.contradictory_roundTrip theorem 6f3a1494c2d452ec
KatLang.BoundCollectionAlternatives.contradictoryOracle def f27091220ef3b7c4 6b533f8cd1e605ab
KatLang.BoundCollectionAlternatives.contradictoryOracle_bind theorem c6659070902e6d87
KatLang.BoundCollectionAlternatives.contradictoryOracle_cellCallbacks theorem 5b74a69d2d85c829
KatLang.BoundCollectionAlternatives.contradictoryOracle_checkedCallbacks theorem 9c2af4c01a9c6f92
KatLang.BoundCollectionAlternatives.contradictoryOracle_not_wellFormed theorem 03f5d75bceea892b
KatLang.BoundCollectionAlternatives.contradictoryOracle_step theorem b2d7a2abbf7b49e9
KatLang.BoundCollectionAlternatives.contradictoryRecord def a4e47f87c68ae7fc 4e6fff7bbfe7b2bf
KatLang.BoundCollectionAlternatives.error_bind' theorem 997d0c5e80a059ae
KatLang.BoundCollectionAlternatives.id_map' theorem 4e1a0e9940c98624
KatLang.BoundCollectionAlternatives.map_bind' theorem 012461e0e2ef93b2
KatLang.BoundCollectionAlternatives.map_bind_left theorem 575c375e05cadfb6
KatLang.BoundCollectionAlternatives.map_error' theorem bdf199f65b47af75
KatLang.BoundCollectionAlternatives.map_incomplete theorem d22e3d3a68e1659a
KatLang.BoundCollectionAlternatives.map_map' theorem 4f4d54a810a4b706
KatLang.BoundCollectionAlternatives.map_normalizeIncomplete theorem dbb1f918a88bc7cf
KatLang.BoundCollectionAlternatives.map_pure' theorem a73ecfb87e841359
KatLang.BoundCollectionAlternatives.map_runState_ok theorem eacf3c4d9c1429b3
KatLang.BoundCollectionAlternatives.map_runState_ok_inv theorem ec0d9dc211acb3ef
KatLang.BoundCollectionAlternatives.ofProduct def db13eda0c8146d8b 8bbba5a6ef3dfbdd
KatLang.BoundCollectionAlternatives.ofProduct_map_toProduct theorem 9747aab29f63fb89
KatLang.BoundCollectionAlternatives.ofProduct_toProduct theorem 03ad15ca7c7bad4a
KatLang.BoundCollectionAlternatives.oneCell def 29775634ba2375e6 8cb4a48437e84e02
KatLang.BoundCollectionAlternatives.ordinary_eq theorem e233f3a50bb90834
KatLang.BoundCollectionAlternatives.product_prepareControls_eq theorem 2709da1292a9dcf5
KatLang.BoundCollectionAlternatives.productApply_eq theorem 462433ca76d2cd0b
KatLang.BoundCollectionAlternatives.productApply_translate theorem 36c6d2acd296ba64
KatLang.BoundCollectionAlternatives.productApply_translate_checked theorem 90682c286dffbb9f
KatLang.BoundCollectionAlternatives.productApply_translate_current theorem f948f2d6621306ca
KatLang.BoundCollectionAlternatives.productApplyBuiltinCountedSequence def d45e8ee9f277b64e 35b11222124e9c3a
KatLang.BoundCollectionAlternatives.productBind_eq theorem 2119567db8184769
KatLang.BoundCollectionAlternatives.productBind_ofProduct theorem 241e591d6e77c88b
KatLang.BoundCollectionAlternatives.productBind_wellFormed theorem 528cb6c2243b41fe
KatLang.BoundCollectionAlternatives.ProductBindOracle def 8231b9e2fe95fe6a dfd51447aa170e43
KatLang.BoundCollectionAlternatives.productBindSequenceBuiltinArguments def 80aa0910d8a2d877 a8baa4857e06e28b
KatLang.BoundCollectionAlternatives.productBindSequenceBuiltinArguments.prepareControls def b5d47eabed822a74 50f7132fb6129d9c
KatLang.BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments.iterationItems def 71b5b1370f90e2b6 8098110c013a1861
KatLang.BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments.pending? def 47782328e4ab5dd5 74ab6f33a6e2cd1a
KatLang.BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments.preparedInput def be13cd725adf7cae 41c64831ee1cec32
KatLang.BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments.slice? def 36bf53c7a1a18a41 ee9d87c7bfc5b69b
KatLang.BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments.suffixArgs def 06e61575cbd80f04 70007de38c3d30b3
KatLang.BoundCollectionAlternatives.ProductBoundSequenceBuiltinArguments.view? def 61304871d4c28524 ad4f81c830c2382c
KatLang.BoundCollectionAlternatives.ProductBoundV def 02e9737cef6e37e9 bff76293620e735b
KatLang.BoundCollectionAlternatives.ProductBoundV.iteration theorem 23d71d4da9379215
KatLang.BoundCollectionAlternatives.ProductBoundV.mk' theorem ba084b7ca0bec09f
KatLang.BoundCollectionAlternatives.ProductBoundV.mono theorem 70f8a7d4e67095be
KatLang.BoundCollectionAlternatives.productBreakAt def 8c8390bab65ebcb7 31fe3f5a9dbf6e19
KatLang.BoundCollectionAlternatives.productBoundV_iff_of_wellFormed theorem 9f6669069ecc9c49
KatLang.BoundCollectionAlternatives.productBoundV_ofProduct theorem e1b23ca1b1ef7733
KatLang.BoundCollectionAlternatives.productBoundV_toProduct theorem 4fe212b96bc083d2
KatLang.BoundCollectionAlternatives.productBreakAt_eq theorem 0c9c94257301d294
KatLang.BoundCollectionAlternatives.ProductCanon def 604f6858c74334dc c3867be99e574f17
KatLang.BoundCollectionAlternatives.productCanon_iff_of_wellFormed theorem 9df014a83a1f6eb8
KatLang.BoundCollectionAlternatives.productCanon_iterationItems theorem b96e98246296b356
KatLang.BoundCollectionAlternatives.productCanon_ofProduct theorem 70179e6e4e422d39
KatLang.BoundCollectionAlternatives.productCanon_toProduct theorem 51252b1f581f0895
KatLang.BoundCollectionAlternatives.productFuel def 11fa790d8c321cde 1c10763d83e8dd70
KatLang.BoundCollectionAlternatives.productFuel_bind theorem d541fbea902ec96f
KatLang.BoundCollectionAlternatives.productFuel_eq theorem 4b5994f06eec9dfc
KatLang.BoundCollectionAlternatives.productFuel_other theorem 969a32d2ef469187
KatLang.BoundCollectionAlternatives.ProductOracle.bind def aab4068eb3bf8c06 e5bef28e3c21e3dc
KatLang.BoundCollectionAlternatives.ProductOracle.erased def 06d2debc22b388aa 4b873ffb3167cb12
KatLang.BoundCollectionAlternatives.ProductOracle.other def 06d2debc22b388aa 6e1c5fa5ea7bedb1
KatLang.BoundCollectionAlternatives.ProductOracle.WellFormed def ec0c450e62fd885f 331f946dd20ceff5
KatLang.BoundCollectionAlternatives.ProductOracle.wellFormed_iff theorem 38b7b37e13659955
KatLang.BoundCollectionAlternatives.productShiftBound def 4d699c4190bf73f6 bbbd054738c403cd
KatLang.BoundCollectionAlternatives.productShiftBound_iterationItems theorem f4b80931b690c13e
KatLang.BoundCollectionAlternatives.productStep def 6853148fcab30a4d 16041fdcca62a91b
KatLang.BoundCollectionAlternatives.productStep_eq theorem 2dc7afda66ab4359
KatLang.BoundCollectionAlternatives.productStep_eq_checked theorem 6448c79d2616be4d
KatLang.BoundCollectionAlternatives.productStep_eq_current theorem 734b31d1a7455763
KatLang.BoundCollectionAlternatives.productStep_translate theorem a81cafed88bd429d
KatLang.BoundCollectionAlternatives.productStep_translate_differs theorem 51bc4fda2660f324
KatLang.BoundCollectionAlternatives.shiftBound_ofProduct theorem 75f6ac23b00d70a1
KatLang.BoundCollectionAlternatives.toProduct def 26a30a5479bc4296 786bbfb1227e065e
KatLang.BoundCollectionAlternatives.toProduct_injective theorem d972edeb9a98a4c6
KatLang.BoundCollectionAlternatives.toProduct_iterationItems theorem bc54d9e6d3a106c6
KatLang.BoundCollectionAlternatives.toProduct_ofProduct theorem 343ef780aedcc89d
KatLang.BoundCollectionAlternatives.toProduct_shiftBound theorem d8a5e6b9af579619
KatLang.BoundCollectionAlternatives.translate def 0f597dc52bbf4d01 bec54388c192aa3f
KatLang.BoundCollectionAlternatives.translate_erased theorem ee3f7b5146fbc490
KatLang.BoundCollectionAlternatives.translate_erased_iff theorem 69449d9390caa2bf
KatLang.BoundCollectionAlternatives.translate_wellFormed theorem a0a6e5a5a3cea1e3
KatLang.BoundCollectionAlternatives.translateBind def 1c13f9b6751b209a 7ce2794c1b53f4e5
KatLang.BoundCollectionAlternatives.WellFormed def 604f6858c74334dc fc18cd2508753fbc
KatLang.BoundCollectionAlternatives.wellFormed_iff theorem 19dc717a188fd25e
KatLang.BoundCollectionAlternatives.wellFormed_toProduct theorem b46b41b4881ed63f
'@
    BoundCollectionAlternativesContracts = @'
KatLang.BoundCollectionAlternatives.apply_bind_then_resume theorem 1dc1130a258bf99d
KatLang.BoundCollectionAlternatives.count_application_value_former theorem d466d69bee56c630
KatLang.BoundCollectionAlternatives.count_one_count_value_former theorem e6beb2ec705518a7
KatLang.BoundCollectionAlternatives.historicalStep_canon theorem 77413946b086bb05
KatLang.BoundCollectionAlternatives.historicalStep_sound theorem 911bdce4a26e3f90
KatLang.BoundCollectionAlternatives.productApply_actDisc theorem 7e95c42aa966a871
KatLang.BoundCollectionAlternatives.productApply_bind_then_resume theorem 793532d980a9f528
KatLang.BoundCollectionAlternatives.productApply_canon theorem eb56800df33678d2
KatLang.BoundCollectionAlternatives.productApply_disciplined theorem 96d1748c10d28449
KatLang.BoundCollectionAlternatives.productApply_linkDisc theorem 1622cc72e45beb1a
KatLang.BoundCollectionAlternatives.productApply_pres theorem ad25d4d83484ad6c
KatLang.BoundCollectionAlternatives.productApply_pubDisc theorem 528737968253147a
KatLang.BoundCollectionAlternatives.productApply_resume_sequential def e015fda3daa68c9a d72e1e018d97e94a
KatLang.BoundCollectionAlternatives.productApply_sound theorem 4ccb5950a42866c9
KatLang.BoundCollectionAlternatives.ProductRecCanon def ec0c450e62fd885f 8338107b0632b97c
KatLang.BoundCollectionAlternatives.productRecCanon_translate theorem 6428aeba1e5dcd7e
KatLang.BoundCollectionAlternatives.ProductRecSound def ec0c450e62fd885f 607fe5b5441d5195
KatLang.BoundCollectionAlternatives.productRecSound_translate theorem 71a96d2f1d0033fc
KatLang.BoundCollectionAlternatives.productStep_canon theorem ac802a263df41e9e
KatLang.BoundCollectionAlternatives.productStep_sound theorem d85101dc7380d55b
'@
    HandBuiltCallbackStages = @'
KatLang.HandBuiltCallbackStages.callbackCell_algorithm theorem b2d6c7b43fb854cf
KatLang.HandBuiltCallbackStages.callbackCell_needAlgorithm theorem 25ae451de5811673
KatLang.HandBuiltCallbackStages.CellCallback def d08552b6fc520116 4b7e9bad42f00289
KatLang.HandBuiltCallbackStages.CellCallbacks def edc7cbd7a7496a8d 8fe14babee6c9741
KatLang.HandBuiltCallbackStages.checkWitness_consumers_differ theorem da9e2731e0557742
KatLang.HandBuiltCallbackStages.directCallback_read theorem fbf274f1300faa62
KatLang.HandBuiltCallbackStages.historicalAccessor def 780240d7551d38d4 f5a471161a1da7aa
KatLang.HandBuiltCallbackStages.historicalAccessor_on_original_heap theorem 360fed0d3b8773c2
KatLang.HandBuiltCallbackStages.historicalApply_eq_checked theorem 63bbd74bcd166809
KatLang.HandBuiltCallbackStages.historicalApply_eq_current theorem e7abd4793760f2e5
KatLang.HandBuiltCallbackStages.historicalApplyBuiltinCountedSequence def a496f68d4fb1a79c 9801f0109e0951bc
KatLang.HandBuiltCallbackStages.historicalEvalFuel def 1f45f61817ecf7dd 44e6ed8a722a0d4a
KatLang.HandBuiltCallbackStages.historicalEvalStep def 559db3c08c11ff80 756eca075fc67f62
KatLang.HandBuiltCallbackStages.historicalEvalStep_eq_checked theorem 7a0df3973133f22d
KatLang.HandBuiltCallbackStages.historicalEvalStep_eq_current theorem 2a5aee48396c7794
KatLang.HandBuiltCallbackStages.historicalEvalStep_other theorem 6acdd55b92925adf
KatLang.HandBuiltCallbackStages.historicalOpenBreakAt def bbefc3a03f79112c da03aff7124b5903
KatLang.HandBuiltCallbackStages.Witness.bound def 5487b7448d217c90 50a552b6713f407e
KatLang.HandBuiltCallbackStages.Witness.consumers_differ theorem 178e6f1d6c032788
KatLang.HandBuiltCallbackStages.Witness.identity def 684277c5b4eb77d7 9fa31a650702ac52
KatLang.HandBuiltCallbackStages.Witness.mapMetadata def 11c4144a975d1a2b 81abbe4cb435268c
KatLang.HandBuiltCallbackStages.Witness.oracle def 553ddb48cded95a2 01930610f87abad9
KatLang.HandBuiltCallbackStages.Witness.steps_differ theorem 2e909a974751ea53
'@
    StageControlCheck = @'
KatLang.StageControlCheck.check_ok theorem 00e296df6859cfe1
KatLang.StageControlCheck.check_refused theorem 1c6cd2700fba785c
KatLang.StageControlCheck.check_stateless theorem 77e32d0db6f390e3
KatLang.StageControlCheck.CheckedCallback def da17a561f969ef5a 9122430933a23420
KatLang.StageControlCheck.CheckedCallbacks def edc7cbd7a7496a8d 960301f23b481baa
KatLang.StageControlCheck.current_refuses theorem 5fb44b7b0a84d96a
KatLang.StageControlCheck.isCallbackControl def 1ae019753f63c207 7ecf78a2aedadcf5
KatLang.StageControlCheck.StageControls def 095e9f66ba494f4b e706ddcc529497b4
KatLang.StageControlCheck.stageControls? def 62ea23749dcc137a b2a04083936cfc77
KatLang.StageControlCheck.uncheckedApply_eq_current theorem 2ae64bd134fcd239
KatLang.StageControlCheck.uncheckedApplyBuiltinCountedSequence def a496f68d4fb1a79c 5659983fc08c57bb
KatLang.StageControlCheck.uncheckedEvalStep def 559db3c08c11ff80 12637756ec7cc0ea
KatLang.StageControlCheck.uncheckedEvalStep_eq_current theorem 9e51389aaa893eb6
KatLang.StageControlCheck.uncheckedStageCallback def 53b80aed68515782 9367be937f846382
KatLang.StageControlCheck.Witness.adapters_differ theorem 74b8eae7ece04d96
KatLang.StageControlCheck.Witness.bound def 5487b7448d217c90 e1aa65e91b11af7a
KatLang.StageControlCheck.Witness.consumers_differ theorem 29604f311b7c82ad
KatLang.StageControlCheck.Witness.mapMetadata def 11c4144a975d1a2b 81abbe4cb435268c
KatLang.StageControlCheck.Witness.noSlot def 11c4144a975d1a2b 3051a7f94565a24f
KatLang.StageControlCheck.Witness.oracle def 553ddb48cded95a2 f65f4fcca188c75a
KatLang.StageControlCheck.Witness.steps_differ theorem 35efb35fdda6314f
'@
    HeapInsertionCalls = @'
KatLang.HeapInsertion.historicalShiftBound def ddcd87d81f8fa3fc b72f3bb0e0931f36
'@
    HeapInsertionPendingCandidates = @'
KatLang.HeapInsertionPendingCandidates.legacyShiftBound_current_candidates theorem 114214ee01fcda58
KatLang.HeapInsertionPendingCandidates.shiftBound_eq_historicalShiftBound_iff theorem 54448778f96d70f7
KatLang.HeapInsertionPendingCandidates.shiftBound_ofProduct_current theorem 236733f8d1286c11
KatLang.HeapInsertionPendingCandidates.toProduct_shiftBound_current theorem 1efdee51d814ac9f
KatLang.HeapInsertionPendingCandidates.Witness.tables_differ theorem 2e423d72c87edf81
'@
    IterationItemsErasure = @'
KatLang.IterationItemsErasure.consistent_iff_derived theorem 88190b254f97002b
KatLang.IterationItemsErasure.emptyPolicy_bind theorem f38f0aa245fa7527
KatLang.IterationItemsErasure.erase_injective_on_consistent theorem 2f73441c4065ffe3
KatLang.IterationItemsErasure.erase_iterationItems theorem 67009b9fa1ebeba9
KatLang.IterationItemsErasure.erase_legacyShiftBound theorem 651cbb895a0d4597
KatLang.IterationItemsErasure.erase_map_withIteration theorem 8590f6779679cbb0
KatLang.IterationItemsErasure.erase_withIteration theorem 6d095c3b1280a709
KatLang.IterationItemsErasure.error_bind' theorem 997d0c5e80a059ae
KatLang.IterationItemsErasure.id_map' theorem 4e1a0e9940c98624
KatLang.IterationItemsErasure.iterationItems_agree_iff_consistent theorem 5c8a5c0c71c92c61
KatLang.IterationItemsErasure.legacy_prepareControls_eq theorem 5b525fae429fc3cd
KatLang.IterationItemsErasure.legacyApply_eq theorem f45894f5b96ff141
KatLang.IterationItemsErasure.legacyApplyBuiltinCountedSequence def f22020d1789b7d54 ef81ed4acebb9c78
KatLang.IterationItemsErasure.legacyBind_consistent theorem 87c29912a15bcabe
KatLang.IterationItemsErasure.legacyBind_eq theorem 5d1c99cbc97ec6d1
KatLang.IterationItemsErasure.legacyBind_erase theorem 9c2d2110fb731f5f
KatLang.IterationItemsErasure.LegacyBindOracle def 8231b9e2fe95fe6a e941eb8d5977cc61
KatLang.IterationItemsErasure.legacyBindSequenceBuiltinArguments def 5291f8254ef1d127 90bce00e2c3a2e3a
KatLang.IterationItemsErasure.legacyBindSequenceBuiltinArguments.prepareControls def b5d47eabed822a74 50f7132fb6129d9c
KatLang.IterationItemsErasure.LegacyBoundSequenceBuiltinArguments.Consistent def 244624db853db36a b8c0dba0569d82d4
KatLang.IterationItemsErasure.LegacyBoundSequenceBuiltinArguments.erase def 82bdeb8ecf3a6ca0 c7a992afd0acd643
KatLang.IterationItemsErasure.LegacyBoundSequenceBuiltinArguments.iterationItems def 6fe1e92fe447d22f 702ab9e9515f37cf
KatLang.IterationItemsErasure.LegacyBoundSequenceBuiltinArguments.pending? def d83adcefc682e238 b8c5737546bbd0f9
KatLang.IterationItemsErasure.LegacyBoundSequenceBuiltinArguments.preparedInput def 10bd711a54b8811b 30efa0c09ff68902
KatLang.IterationItemsErasure.LegacyBoundSequenceBuiltinArguments.slice? def 3bc97c11ecabf913 9e30f6c3278fd9c0
KatLang.IterationItemsErasure.LegacyBoundSequenceBuiltinArguments.suffixArgs def 7ab9749850082091 e1464c8239e9447d
KatLang.IterationItemsErasure.LegacyBoundSequenceBuiltinArguments.view? def 8e476586e64b66d2 8b8d1adb500aa699
KatLang.IterationItemsErasure.LegacyBoundV def fc8b8972ed989c9d 96c36b1dc6e77dfe
KatLang.IterationItemsErasure.legacyBoundV_current theorem bab09dd7f740cb3d
KatLang.IterationItemsErasure.legacyBoundV_iff theorem ae15e4f0139a2cad
KatLang.IterationItemsErasure.legacyBoundV_mk theorem 5d2409025c8f7d34
KatLang.IterationItemsErasure.legacyBoundV_withIteration theorem 29eb5629dac4c858
KatLang.IterationItemsErasure.legacyBreakAt def 0f75fffb2a95fa0e 65425fe1b83aa21a
KatLang.IterationItemsErasure.legacyBreakAt_current theorem 97b507a629082e05
KatLang.IterationItemsErasure.legacyBreakAt_eq theorem e827920a199ab997
KatLang.IterationItemsErasure.LegacyCanon def 244624db853db36a 78de91cc28a1d21d
KatLang.IterationItemsErasure.legacyCanon_current theorem 8bd3ed505c566937
KatLang.IterationItemsErasure.legacyCanon_iff theorem cbe319473be0c3cf
KatLang.IterationItemsErasure.legacyCanon_withIteration theorem 202758850db1e5ca
KatLang.IterationItemsErasure.legacyFuel def 07722d16ac9211d8 6cfb2983bc3663fd
KatLang.IterationItemsErasure.legacyFuel_bind theorem 6b68fe3b284165a8
KatLang.IterationItemsErasure.legacyFuel_current theorem 0c5bf4e9e5df7502
KatLang.IterationItemsErasure.legacyFuel_eq theorem 7d36bab4334a43ae
KatLang.IterationItemsErasure.legacyFuel_other theorem 2847fbaa0df8153c
KatLang.IterationItemsErasure.LegacyOracle.bind def 208d9387a062a269 fac52ee53f8fce22
KatLang.IterationItemsErasure.LegacyOracle.Consistent def 4c5c259abe15ea59 009c3f39b741c9d9
KatLang.IterationItemsErasure.LegacyOracle.consistent_iff theorem 15137adce59d0001
KatLang.IterationItemsErasure.LegacyOracle.erased def f881b155716f8dc7 fdfcf055e2e0de93
KatLang.IterationItemsErasure.LegacyOracle.other def c8838a3086a15c49 2108f7896467d728
KatLang.IterationItemsErasure.legacyShiftBound def 67ad9f59087a06f4 b675bd07de4f34ce
KatLang.IterationItemsErasure.legacyShiftBound_current theorem c00a143b8b3920a4
KatLang.IterationItemsErasure.legacyShiftBound_withIteration theorem ca5a7230aee86b64
KatLang.IterationItemsErasure.legacyStep def 233d3f8ec71b6f41 c235640777a04e72
KatLang.IterationItemsErasure.legacyStep_congr theorem 0e1ff4a79ac1dedc
KatLang.IterationItemsErasure.legacyStep_of_consistent theorem 8a8d0afa143544db
KatLang.IterationItemsErasure.legacyStep_translate theorem c8407983e4df988d
KatLang.IterationItemsErasure.legacyStep_translate_current theorem 15d9641279240b66
KatLang.IterationItemsErasure.map_bind' theorem 012461e0e2ef93b2
KatLang.IterationItemsErasure.map_bind_left theorem 575c375e05cadfb6
KatLang.IterationItemsErasure.map_error' theorem bdf199f65b47af75
KatLang.IterationItemsErasure.map_incomplete theorem d22e3d3a68e1659a
KatLang.IterationItemsErasure.map_map' theorem 4f4d54a810a4b706
KatLang.IterationItemsErasure.map_normalizeIncomplete theorem dbb1f918a88bc7cf
KatLang.IterationItemsErasure.map_pure' theorem a73ecfb87e841359
KatLang.IterationItemsErasure.map_runState_ok theorem eacf3c4d9c1429b3
KatLang.IterationItemsErasure.ordinary_eq theorem 8a84843abf1d372e
KatLang.IterationItemsErasure.prepare_items theorem 4ba50c35dcd0fdfb
KatLang.IterationItemsErasure.prepare_items_bind theorem 1c8b12e5f42cf646
KatLang.IterationItemsErasure.synthetic_erase theorem efe107770e5cb656
KatLang.IterationItemsErasure.synthetic_inconsistent theorem 949b536490361ed2
KatLang.IterationItemsErasure.syntheticOracle def 2d6cc985f61ebbb8 29d96cd6faf498bf
KatLang.IterationItemsErasure.syntheticOracle_differs theorem 3f7162ec88f5f080
KatLang.IterationItemsErasure.syntheticOracle_inconsistent theorem b2eca4a672b3eb9e
KatLang.IterationItemsErasure.syntheticOracle_step theorem 584ccf9178653eee
KatLang.IterationItemsErasure.syntheticRecord def d9885d8254603b09 ee27f920065d9b3b
KatLang.IterationItemsErasure.translate def fe179d81aa76e98e 4be57e27c6b3918f
KatLang.IterationItemsErasure.translate_consistent theorem d3e0298341613c2e
KatLang.IterationItemsErasure.translate_erased theorem f63b017f3940c142
KatLang.IterationItemsErasure.translateBind def ee241eecfb678806 c63ea6a60f5addf2
KatLang.IterationItemsErasure.withIteration def 329380974dd0e8d8 3cfa4621cb0ff343
KatLang.IterationItemsErasure.withIteration_consistent theorem f43a682af1430fb6
'@
    IterationItemsErasureContracts = @'
KatLang.IterationItemsErasure.apply_bind_then_resume theorem f4cddd710d227dcc
KatLang.IterationItemsErasure.apply_bind_then_resume_current theorem 5d9c7f0029b7c60a
KatLang.IterationItemsErasure.legacyApply_actDisc theorem f030a26d5296e498
KatLang.IterationItemsErasure.legacyApply_bind_then_resume theorem 3ed6f26246318593
KatLang.IterationItemsErasure.legacyApply_canon theorem bd0d10a224badd69
KatLang.IterationItemsErasure.legacyApply_disciplined theorem 427817c19a988292
KatLang.IterationItemsErasure.legacyApply_linkDisc theorem f3c84aedd1a8a92b
KatLang.IterationItemsErasure.legacyApply_pres theorem 644558d8d642661f
KatLang.IterationItemsErasure.legacyApply_pubDisc theorem b2480e929636fe83
KatLang.IterationItemsErasure.legacyApply_resume_sequential def e0c5604dd06e6013 4267e62bfb45c5c1
KatLang.IterationItemsErasure.legacyApply_sound theorem 1704662428777828
'@
}

# Associate each pin with its import, even when the ledger describes the theorem without naming it.
$pinsByModule = @{}
foreach ($module in $statementPins.Keys) {
    $moduleClaims = @($claims | Where-Object { $_.Module -ceq $module })
    if ($moduleClaims.Count -eq 0) { throw "No supported import for statement pins in '$module'." }
    $citations = @($moduleClaims | ForEach-Object {
        $namespace = $_.Namespace
        $_.Names | ForEach-Object { "$namespace.$_" }
    })
    $layerPrefix = 'KatLang.' + ($module -creplace 'Contracts$', '') + '.'
    $pins = [Collections.Generic.Dictionary[string, string]]::new([StringComparer]::Ordinal)
    foreach ($line in ($statementPins[$module] -split '\r?\n')) {
        # The kind, the hash of the type and, for a definition, the hash of its value.
        if ($line -cnotmatch '^(\S+) (theorem|def|axiom|opaque|inductive|constructor|recursor|quot) ([0-9a-f]{16})( [0-9a-f]{16})?$') {
            throw "Malformed statement pin '$line'."
        }
        $name = $Matches[1]
        $kind = $Matches[2]
        if ($null -ne $Matches[4] -and $kind -cne 'def') { throw "Only a definition's pin hashes a value: '$line'." }
        if ($pins.ContainsKey($name)) { throw "Duplicate statement pin for '$name' in '$module'." }
        $inLayer = $name.StartsWith($layerPrefix, [StringComparison]::Ordinal)
        $layerTheorem = $module -cin $frozenModules -and $kind -ceq 'theorem' -and $inLayer
        # A definition of a layer module is pinned when a pinned type or value names it (the check enforces this).
        $layerDefinition = $module -cin $layerModules -and $kind -ceq 'def' -and $inLayer
        if (!$layerTheorem -and !$layerDefinition -and $name -cnotin $citations) {
            throw "The statement pin for '$name' names no listed citation in '$module'."
        }
        $pins.Add($name, $line.Substring($name.Length + 1))
    }
    $pinsByModule[$module] = $pins
}
function Test-PinRequired($Claim) {
    $Claim.Row -cin $pinnedRows -or ($Claim.Row -ceq $retentionSection -and $Claim.Module -cin $witnessModules)
}

# Every pinned name, or one a claim requires a pin for. A layer definition outside this set lacks a pin.
$pinnedNames = [Collections.Generic.SortedSet[string]]::new([StringComparer]::Ordinal)
foreach ($pins in $pinsByModule.Values) {
    foreach ($name in $pins.Keys) { [void]$pinnedNames.Add($name) }
}
foreach ($claim in $claims | Where-Object { Test-PinRequired $_ }) {
    foreach ($name in $claim.Names) { [void]$pinnedNames.Add("$($claim.Namespace).$name") }
}

$ledger = Get-Content -LiteralPath $LedgerPath -Encoding utf8
foreach ($row in $claims | Group-Object Row) {
    if ($row.Name -ceq $retentionSection) {
        # The section runs from its heading to the next heading.
        $heading = "### $retentionSection"
        $headings = 0
        $inSection = $false
        $text = foreach ($line in $ledger) {
            if ($line -cmatch '^#{1,6} ') {
                $inSection = $line -ceq $heading
                if ($inSection) { $headings++ }
            }
            elseif ($inSection) {
                $line
            }
        }
        if ($headings -ne 1) {
            throw "Ledger section '$retentionSection': expected one, found $headings."
        }
    }
    else {
        $lines = @($ledger.Where({ $_.StartsWith("| $($row.Name) |", [StringComparison]::Ordinal) }))
        if ($lines.Count -ne 1) {
            throw "$($row.Name): expected one ledger row, found $($lines.Count)."
        }

        # The proposition, definition, result and premises columns contain the Lean claims.
        $cells = $lines[0] -split '(?<!\\)\|'
        $text = $cells[2..5]
    }
    $spans = @([regex]::Matches(($text -join "`n"), '`([^`]+)`') | ForEach-Object { $_.Groups[1].Value })
    foreach ($claim in $row.Group) {
        $citations = $claim.Names
        if ($claim.CitesFile) { $citations += "$($claim.Module).lean" }
        foreach ($citation in $citations) {
            if ($citation -cnotin $spans) {
                throw "$($row.Name): missing citation '$citation' (import $(Get-LeanImport $claim.Module))."
            }
        }
    }

    # E-34 names the frozen definition in its proposition, origin and guard evidence.
    # A correct spelling in one of those claims must not hide a stale citation in another.
    if ($row.Name -eq 'E-34') {
        foreach ($column in $cells[2..4]) {
            if (!$column.Contains('`legacyCheck`')) {
                throw "E-34: expected 'legacyCheck' in each of the proposition, definition and result columns."
            }
        }
        foreach ($citation in $spans -cmatch '^legacyCheck[A-Za-z0-9_''?!]+$') {
            if ($citation -cnotin $row.Group.Names) {
                throw "E-34: unlisted legacyCheck citation '$citation'."
            }
        }
    }

    # A witness or restated name added to the retention section is listed here in the same change.
    if ($row.Name -ceq $retentionSection) {
        $listed = @($row.Group | ForEach-Object { $_.Names; $_.Module; "$($_.Module).lean" }) + $sectionProse
        foreach ($span in $spans) {
            if ($span -cnotin $listed -and $span -cnotmatch '^[0-9a-f]{7,40}$') {
                throw "Section '$retentionSection': unlisted citation '$span'. List a declaration with its module, or other text in `$sectionProse."
            }
        }
        foreach ($prose in $sectionProse) {
            if ($prose -cnotin $spans) {
                throw "Section '$retentionSection': '$prose' is listed in `$sectionProse, but the section no longer cites it."
            }
        }
    }
}

# Compares each pinned declaration with its pin, lists its axioms beyond the standard three and requires
# a pin for every layer definition that a pinned type or value names.
$pinCheck = @'
namespace FrozenLayerCitationCheck
open Lean Meta

/-- A declaration Lean generated while elaborating another one: a matcher, one with an internal name
component (a sparse case split, the functional of a structural recursion) or one named under `owner` (a
nested proof, a `where` helper). Its name records the order of elaboration and, for a matcher, which
declaration of the module first generated it, so a pin hashes its content instead. -/
def generated (env : Environment) (owner n : Name) : Bool :=
  isMatcherCore env n || n.isInternal || (owner != n && owner.isPrefixOf n)

/-- The content hashes of the generated declarations reached so far, `none` while one is being hashed. -/
abbrev ShapeM := StateRefT (Std.HashMap Name (Option UInt64)) MetaM

mutual
/-- Hashes the node kinds, constants, universe levels, literals, binder types and binder kinds of an
expression. Binder names and metadata are left out, and a generated declaration is hashed by its content. -/
partial def shape (owner : Name) : Expr -> ShapeM UInt64
  | .bvar i => pure (mixHash 1 (hash i))
  | .fvar id => pure (mixHash 2 (hash id.name))
  | .mvar id => pure (mixHash 3 (hash id.name))
  | .sort u => pure (mixHash 4 (hash u))
  | .const n us => do
    if generated (<- getEnv) owner n then
      return mixHash 13 (mixHash (<- content owner n) (hash us))
    return mixHash 5 (mixHash (hash n) (hash us))
  | .app f a => return mixHash 6 (mixHash (<- shape owner f) (<- shape owner a))
  | .lam _ t b bi => return mixHash 7 (mixHash (hash bi) (mixHash (<- shape owner t) (<- shape owner b)))
  | .forallE _ t b bi => return mixHash 8 (mixHash (hash bi) (mixHash (<- shape owner t) (<- shape owner b)))
  | .letE _ t v b nonDep =>
    return mixHash 9 (mixHash (hash nonDep) (mixHash (<- shape owner t) (mixHash (<- shape owner v) (<- shape owner b))))
  | .lit l => pure (mixHash 10 (hash l))
  | .mdata _ e => shape owner e
  | .proj s i e => return mixHash 12 (mixHash (hash s) (mixHash (hash i) (<- shape owner e)))

/-- The content of a generated declaration: its universe count, its type and, for a definition, its value.
This includes the case tree of a matcher and any generated case splits it uses. -/
partial def content (owner n : Name) : ShapeM UInt64 := do
  match (<- get)[n]? with
  | some (some h) => return h
  | some none => throwError "cycle in generated declarations at {n}"
  | none =>
    modify fun hashes => hashes.insert n none
    let info <- getConstInfo n
    let mut h := mixHash (hash info.levelParams.length) (<- shape owner info.type)
    if let .defnInfo d := info then
      h := mixHash h (<- shape owner d.value)
    modify fun hashes => hashes.insert n (some h)
    return h
end

def digits (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - s.length) ++ s

/-- The kind and the hash of the type, followed for a definition by the hash of its value. -/
def pin (info : ConstantInfo) : MetaM String := do
  let hashOf (e : Expr) : MetaM String := do
    return digits (mixHash (hash info.levelParams) (<- (shape info.name e).run' {}))
  let kind := match info with
    | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
    | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"
  let type <- hashOf info.type
  match info with
  | .defnInfo d => return s!"{kind} {type} {<- hashOf d.value}"
  | _ => return s!"{kind} {type}"

/-- Adds the declarations `e` names to the second set, seen through the generated declarations it uses, as
`shape` sees them; the first set holds the generated declarations visited. -/
partial def named (env : Environment) (owner : Name) (e : Expr) (acc : NameSet × NameSet) : NameSet × NameSet :=
  e.getUsedConstants.foldl (init := acc) fun (seen, found) c =>
    if !generated env owner c then (seen, found.insert c)
    else if seen.contains c then (seen, found)
    else match env.find? c with
      | some (.defnInfo d) =>
        let acc := named env owner d.type (seen.insert c, found)
        named env owner d.value acc
      | some info => named env owner info.type (seen.insert c, found)
      | none => (seen, found)

/-- Compares each pinned declaration with its pin and lists its axioms beyond the standard three. Every
definition of a module in `layer` that a pinned declaration names, in its type or pinned value or through
such definitions, must be among `pinned`. With `list`, prints the computed pins, including missing ones. -/
def check (pins : List (Name × String)) (layer pinned : List Name) (list : Bool) : MetaM Unit := do
  let env <- getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array MessageData := #[]
  for (name, expected) in pins do
    let info <- getConstInfo name
    let found <- pin info
    if list then IO.println s!"PIN {name} {found}"
    if found != expected then
      let pinText := if expected.isEmpty then "no pin" else s!"pin '{expected}'"
      let sameType := !expected.isEmpty && (found.splitOn " ").take 2 == (expected.splitOn " ").take 2
      let detail := if !sameType then m!" for the statement{indentExpr info.type}"
        else if (expected.splitOn " ").length < 3 then m!": the pin has no hash of the value"
        else m!": the type is unchanged, the value is not"
      failures := failures.push m!"{name}: {pinText}, found '{found}'{detail}"
    let axioms := (<- collectAxioms name).filter fun a => !standard.contains a
    unless axioms.isEmpty do
      failures := failures.push m!"{name} depends on the axioms {axioms.toList}"
  let mut known : NameSet := pinned.foldl NameSet.insert {}
  let mut todo := (pins.map fun p => p.1).toArray
  let mut visited : NameSet := {}
  while true do
    let some name := todo.back? | break
    todo := todo.pop
    if visited.contains name then continue
    visited := visited.insert name
    let info <- getConstInfo name
    let mut acc := named env name info.type ({}, {})
    if let .defnInfo d := info then
      acc := named env name d.value acc
    for c in acc.2.toList do
      let some info := env.find? c | continue
      let some idx := env.getModuleIdxFor? c | continue
      let module := env.header.moduleNames[idx.toNat]!
      unless (info matches .defnInfo _) && layer.contains module do continue
      todo := todo.push c
      unless known.contains c do
        known := known.insert c
        let found <- pin info
        if list then IO.println s!"MISSING {module} {c} {found}"
        failures := failures.push m!"{c}, a definition of {module} that {name} names, has no pin; found '{found}'"
  unless failures.isEmpty do
    throwError MessageData.joinSep failures.toList m!"\n"

end FrozenLayerCitationCheck
'@

$sourcePath = Join-Path ([IO.Path]::GetTempPath()) "KatLangFrozenCitations$([Guid]::NewGuid().ToString('N')).lean"
$consoleEncoding = try { [Console]::OutputEncoding } catch { $null }
Push-Location (Join-Path $PSScriptRoot '../lean')
try {
    # Lean prints UTF-8. Decode it as such where the console allows (a Windows console uses a code page).
    try { [Console]::OutputEncoding = [Text.UTF8Encoding]::new($false) } catch { }
    $count = 0
    $pinCount = 0
    $failures = [Collections.Generic.List[string]]::new()
    # With -ShowPins: the pins as computed, by the module whose list holds them.
    $shownPins = @{}
    foreach ($module in $claims | Group-Object Module) {
        $import = Get-LeanImport $module.Name
        $checks = [Collections.Generic.List[string]]::new()
        $modulePins = $pinsByModule[$module.Name]
        if ($null -eq $modulePins) {
            $modulePins = [Collections.Generic.Dictionary[string, string]]::new([StringComparer]::Ordinal)
        }
        foreach ($claim in $module.Group) {
            $requiresPin = Test-PinRequired $claim
            foreach ($name in $claim.Names) {
                $qualified = "$($claim.Namespace).$name"
                $checks.Add("#check @$qualified")
                $count++
                if ($requiresPin -and !$modulePins.ContainsKey($qualified)) {
                    # Lean reports the missing pin alongside the actual statement.
                    $modulePins.Add($qualified, '')
                }
            }
        }
        $pinCount += $modulePins.Count
        $source = @(
            "import $import"
            if ($modulePins.Count -gt 0) { 'import Lean' }
            $checks
            if ($modulePins.Count -gt 0) {
                $pinCheck
                '#eval FrozenLayerCitationCheck.check ['
                ($modulePins.GetEnumerator() | ForEach-Object {
                    "  (`"$($_.Key)`".toName, `"$($_.Value)`")"
                }) -join ",`n"
                '] ['
                ($layerModules | ForEach-Object { "  `"$(Get-LeanImport $_)`".toName" }) -join ",`n"
                '] ['
                ($pinnedNames | ForEach-Object { "  `"$_`".toName" }) -join ",`n"
                "] $(if ($ShowPins) { 'true' } else { 'false' })"
            }
        )
        [IO.File]::WriteAllLines($sourcePath, [string[]]$source)
        # lake lean rebuilds the imports if their sources changed, including on an incremental run.
        $output = & lake lean $sourcePath 2>&1
        if ($LASTEXITCODE -ne 0) {
            $failures.Add("Checking $import failed (ledger $(@($module.Group.Row | Select-Object -Unique) -join ', ')).`n$($output -join [Environment]::NewLine)")
        }
        foreach ($line in $output) {
            if ("$line" -cmatch '^PIN (\S+) (.+)$') {
                $shownPins[$module.Name] += @("$($Matches[1]) $($Matches[2])")
            }
            elseif ("$line" -cmatch '^MISSING KatLangArityLaws\.(\S+) (\S+) (.+)$') {
                $shownPins[$Matches[1]] += @("$($Matches[2]) $($Matches[3])")
            }
        }
    }
    if ($ShowPins) {
        foreach ($module in @($shownPins.Keys) | Sort-Object) {
            "    $module = @'"
            $shownPins[$module] | Sort-Object -Unique -CaseSensitive
            "'@"
        }
    }
    if ($failures.Count -gt 0) {
        throw ($failures -join "`n`n")
    }
    $valueCount = @($pinsByModule.Values | ForEach-Object { $_.Values } | Where-Object { ($_ -split ' ').Count -eq 3 }).Count
    Write-Output "Verified $count frozen ledger citations through $(@($claims.Module | Sort-Object -Unique).Count) Lean imports, with $pinCount pinned statements, $valueCount of them with their values."
}
finally {
    Pop-Location
    if ($null -ne $consoleEncoding) {
        try { [Console]::OutputEncoding = $consoleEncoding } catch { }
    }
    if (Test-Path -LiteralPath $sourcePath) { Remove-Item -LiteralPath $sourcePath }
}

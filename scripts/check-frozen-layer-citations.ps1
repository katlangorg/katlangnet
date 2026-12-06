# Run from any directory with the repository's Lean toolchain installed.
[CmdletBinding()]
param(
    [string]$LedgerPath = (Join-Path $PSScriptRoot '../docs/design/formal-correspondence-ledger.md')
)

$ErrorActionPreference = 'Stop'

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
        'evalDotCallCounted_eq_legacy', 'step_eq_legacy', 'fuel_eq_legacy'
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
)

$ledger = Get-Content -LiteralPath $LedgerPath -Encoding utf8
foreach ($row in $claims | Group-Object Row) {
    $lines = @($ledger.Where({ $_.StartsWith("| $($row.Name) |", [StringComparison]::Ordinal) }))
    if ($lines.Count -ne 1) {
        throw "$($row.Name): expected one ledger row, found $($lines.Count)."
    }

    # The proposition, definition, result and premises columns contain the Lean claims.
    $cells = $lines[0] -split '(?<!\\)\|'
    $spans = [regex]::Matches(($cells[2..5] -join '|'), '`([^`]+)`') | ForEach-Object { $_.Groups[1].Value }
    foreach ($claim in $row.Group) {
        $citations = $claim.Names
        if ($claim.CitesFile) { $citations += "$($claim.Module).lean" }
        foreach ($citation in $citations) {
            if ($citation -cnotin $spans) {
                throw "$($row.Name): missing citation '$citation' (import KatLangArityLaws.$($claim.Module))."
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
}

$sourcePath = Join-Path ([IO.Path]::GetTempPath()) "KatLangFrozenCitations$([Guid]::NewGuid().ToString('N')).lean"
Push-Location (Join-Path $PSScriptRoot '../lean')
try {
    $count = 0
    foreach ($module in $claims | Group-Object Module) {
        $import = "KatLangArityLaws.$($module.Name)"
        $source = @(
            "import $import"
            foreach ($claim in $module.Group) {
                foreach ($name in $claim.Names) {
                    "#check @$($claim.Namespace).$name"
                    $count++
                }
            }
        )
        [IO.File]::WriteAllLines($sourcePath, [string[]]$source)
        # lake lean rebuilds the imports if their sources changed, including on an incremental run.
        $output = & lake lean $sourcePath 2>&1
        if ($LASTEXITCODE -ne 0) {
            throw "Checking $import failed (ledger $($module.Group.Row -join ', ')).`n$($output -join [Environment]::NewLine)"
        }
    }
    Write-Output "Verified $count frozen ledger citations through $(@($claims.Module | Sort-Object -Unique).Count) Lean imports."
}
finally {
    Pop-Location
    if (Test-Path -LiteralPath $sourcePath) { Remove-Item -LiteralPath $sourcePath }
}

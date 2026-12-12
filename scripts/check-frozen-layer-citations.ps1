# Run from any directory with the repository's Lean toolchain installed.
[CmdletBinding()]
param(
    [string]$LedgerPath = (Join-Path $PSScriptRoot '../docs/design/formal-correspondence-ledger.md'),
    # Also prints every pin as computed, in the format of $statementPins, for reviewing a re-pin.
    [switch]$ShowPins
)

$ErrorActionPreference = 'Stop'

# The policy's section, whose citations are checked like a row's. Its record of what was retired, the ledger's
# section 'Retired frozen claims', names declarations that no longer exist and is not read here. A change that
# retires a claim moves it there and removes its name, and its pin, from the lists below.
$layersSection = 'Frozen proof layers'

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

# A declaration named in the policy's section. The section may cite the module, but need not.
function New-SectionClaim($Module, $Namespace, [string[]]$Names) {
    New-FrozenClaim $layersSection $Module $Namespace $Names -QualifiedCitationOnly
}

# The module `KatLang` is the model itself; every other module is a laws module.
function Get-LeanImport($Module) {
    if ($Module -ceq 'KatLang') { 'KatLang' } else { "KatLangArityLaws.$Module" }
}

# The names here are the spellings used in the ledger. A supported import can re-export
# a declaration from another module, so exercise each import in a separate Lean consumer.
$claims = @(
    New-FrozenClaim 'E-6' 'DuplicateNameAdmission' 'KatLang.DuplicateNameAdmission' @(
        'duplicateNameViolation?_some', 'duplicateNameViolation?_eq_none_iff'
    )
    New-FrozenClaim 'E-27' 'BodyAdmission' 'KatLang.BodyAdmission' @(
        'legacyReadRows_eq', 'legacyEvalAlgOutputSlots_eq', 'legacyWhileVerdictSlots_eq'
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
        'lookupOpenProperties_eq_legacy', 'noteOpenAccess_eq_legacy', 'lookupLexicalPropertyNoted_eq_legacy'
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
    New-FrozenClaim 'E-32' 'EvalMapLaws' 'KatLang.EvalMapLaws' @(
        'emptyPolicy_bind', 'prepare_items_bind', 'prepare_items'
    )
    New-FrozenClaim 'E-33' 'StageControlCheck' 'KatLang.StageControlCheck' @(
        'StageControls', 'check_ok', 'check_refused', 'check_stateless', 'current_refuses'
    )
    New-FrozenClaim 'E-33' 'StageControlCheck' 'KatLang' @(
        'StageControlCheck.Witness.current_fails', 'StageControlCheck.Witness.adapter_refuses'
    )
    New-FrozenClaim 'E-33' 'HeapInsertionCalls' 'KatLang' @(
        'HeapInsertion.historicalShiftBound'
    ) -QualifiedCitationOnly

    # Every declaration the policy's section names: the part of the live model that only frozen layers still need,
    # and the former form of each layer that no row above covers.
    New-SectionClaim 'KatLang' 'KatLang' @(
        'AliasChaseKey.raw', 'AliasBindingCellKey.raw', 'AliasChaseFields.legacyText'
        'AliasBindingCellFields.legacyText', 'hostMarksPrefix'
    )
    New-SectionClaim 'HeapInsertionCalls' 'KatLang.HeapInsertion' @(
        'historicalShiftBound'
    )
    New-SectionClaim 'HeapInsertionPendingCandidates' 'KatLang.HeapInsertionPendingCandidates' @(
        'shiftBound_eq_historicalShiftBound_iff', 'Witness.tables_differ'
    )
    New-SectionClaim 'AlgorithmProjection' 'KatLang.AlgorithmProjectionLaws' @(
        'legacySupplyCallee_eq', 'legacySupplyReceiver_eq'
    )
    New-SectionClaim 'HostScopeIdentity' 'KatLang.HostScopeIdentity' @(
        'preparedAlgorithmIdentity_legacy', 'preparedPropertyIdentity_legacy'
    )
)

# The policy section's other code spans: they name no KatLang declaration. Besides these, the section may cite a
# file of lean/KatLangArityLaws, which must exist, and a commit, which is not checked here.
$sectionProse = @('lean/KatLang.lean', 'open')

# The ledger's E-32 and E-33 statements about a collection binding and its stage controls, and the frozen shift
# table of E-33 with the two theorems that separate it from the current one, are pinned through their supported
# import. A pin records the declaration kind and the shape of the type, independently of term binder names.
# A definition's pin also records the shape of its value, so a body replaced under the same type fails.
# Every definition of $layerModules that a pinned type or value names is pinned too, cited or not.
# Change a pin only in the change that restates the declaration, with the reason in its description, or after the
# toolchain review in docs/testing-and-validation.md; -ShowPins prints the pins as computed.
$pinnedModules = @('EvalMapLaws', 'StageControlCheck', 'HeapInsertionCalls', 'HeapInsertionPendingCandidates')
$layerModules = @('StageControlCheck')
$statementPins = @{
    EvalMapLaws = @'
KatLang.EvalMapLaws.emptyPolicy_bind theorem f38f0aa245fa7527
KatLang.EvalMapLaws.prepare_items theorem 4ba50c35dcd0fdfb
KatLang.EvalMapLaws.prepare_items_bind theorem 1c8b12e5f42cf646
'@
    HeapInsertionCalls = @'
KatLang.HeapInsertion.historicalShiftBound def ddcd87d81f8fa3fc b72f3bb0e0931f36
'@
    HeapInsertionPendingCandidates = @'
KatLang.HeapInsertionPendingCandidates.shiftBound_eq_historicalShiftBound_iff theorem 54448778f96d70f7
KatLang.HeapInsertionPendingCandidates.Witness.tables_differ theorem 2e423d72c87edf81
'@
    StageControlCheck = @'
KatLang.StageControlCheck.check_ok theorem 00e296df6859cfe1
KatLang.StageControlCheck.check_refused theorem 1c6cd2700fba785c
KatLang.StageControlCheck.check_stateless theorem 77e32d0db6f390e3
KatLang.StageControlCheck.current_refuses theorem 5fb44b7b0a84d96a
KatLang.StageControlCheck.isCallbackControl def 1ae019753f63c207 3d21729a17c8b5e1
KatLang.StageControlCheck.StageControls def 095e9f66ba494f4b e706ddcc529497b4
KatLang.StageControlCheck.stageControls? def 62ea23749dcc137a b2a04083936cfc77
KatLang.StageControlCheck.Witness.adapter_refuses theorem 7cb278402a11ec9a
KatLang.StageControlCheck.Witness.bound def 5487b7448d217c90 e1aa65e91b11af7a
KatLang.StageControlCheck.Witness.current_fails theorem a61f17c7b62564aa
KatLang.StageControlCheck.Witness.mapMetadata def 11c4144a975d1a2b 81abbe4cb435268c
KatLang.StageControlCheck.Witness.noSlot def 11c4144a975d1a2b 3051a7f94565a24f
KatLang.StageControlCheck.Witness.oracle def 553ddb48cded95a2 f5a9683881a1bef8
'@
}

# Associate each pin with its import.
$pinsByModule = @{}
foreach ($module in $statementPins.Keys) {
    $moduleClaims = @($claims | Where-Object { $_.Module -ceq $module })
    if ($moduleClaims.Count -eq 0) { throw "No supported import for statement pins in '$module'." }
    $citations = @($moduleClaims | ForEach-Object {
        $namespace = $_.Namespace
        $_.Names | ForEach-Object { "$namespace.$_" }
    })
    $layerPrefix = "KatLang.$module."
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
        # A definition of a layer module is pinned when a pinned type or value names it (the check enforces this).
        $layerDefinition = $module -cin $layerModules -and $kind -ceq 'def' -and
            $name.StartsWith($layerPrefix, [StringComparison]::Ordinal)
        if (!$layerDefinition -and $name -cnotin $citations) {
            throw "The statement pin for '$name' names no listed citation in '$module'."
        }
        $pins.Add($name, $line.Substring($name.Length + 1))
    }
    $pinsByModule[$module] = $pins
}
function Test-PinRequired($Claim) {
    $Claim.Module -cin $pinnedModules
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
    if ($row.Name -ceq $layersSection) {
        # The section runs from its heading to the next heading.
        $heading = "### $layersSection"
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
            throw "Ledger section '$layersSection': expected one, found $headings."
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

    # A declaration added to the policy's section is listed here in the same change.
    if ($row.Name -ceq $layersSection) {
        $listed = @($row.Group | ForEach-Object { $_.Names }) + $sectionProse
        foreach ($span in $spans) {
            if ($span -cin $listed -or $span -cmatch '^[0-9a-f]{7,40}$') { continue }
            if ($span -cmatch '^\w+\.lean$') {
                if (!(Test-Path -LiteralPath (Join-Path $PSScriptRoot "../lean/KatLangArityLaws/$span"))) {
                    throw "Section '$layersSection': '$span' is no file of lean/KatLangArityLaws."
                }
                continue
            }
            throw "Section '$layersSection': unlisted citation '$span'. List a declaration with its module, or other text in `$sectionProse."
        }
        foreach ($prose in $sectionProse) {
            if ($prose -cnotin $spans) {
                throw "Section '$layersSection': '$prose' is listed in `$sectionProse, but the section no longer cites it."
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

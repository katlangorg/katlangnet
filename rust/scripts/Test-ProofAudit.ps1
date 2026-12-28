#requires -Version 7.4
# Exercise the compiled obligation discovery independently of its source scanner.
# A new true but unproved proposition must fail the UNCHANGED root audit.
[CmdletBinding()]
param([Parameter(Mandatory)][string]$Library)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$lib = (Resolve-Path -LiteralPath $Library).Path
$proofs = Join-Path (Split-Path -Parent $PSScriptRoot) 'proofs'
$scratch = [IO.Directory]::CreateTempSubdirectory('katlang-unproved-').FullName
$previous = $env:LEAN_PATH
. "$PSScriptRoot/ProofInventory.ps1"
# The prose in SavedGate once looked like a new claim. A nested comment
# must neither publish a spurious theorem nor hide the declaration after it.
$sample = @'
def spelling := "/-" -- /-
/-! A
lemma establishes a fact.
/- nested -/
import Proofs.Nonexistent
-/ theorem visible : True := trivial
'@
$lines = (Get-LeanProofSource -Source $sample) -split '\r?\n'
if ($lines.Count -ne 6 -or $lines[0].Trim() -cne 'def spelling := "/-"' -or
    ($lines[1..4] -join '').Trim() -or $lines[5].Trim() -cne 'theorem visible : True := trivial') {
    throw 'Lean comment boundaries or declaration lines changed'
}
Write-Output 'Checked nested Lean comments and declaration positions'
Push-Location $proofs
try {
    $path = lake env pwsh -NoProfile -Command '[Console]::Write($env:LEAN_PATH)'
    if ($LASTEXITCODE) { throw 'Cannot locate built Lean dependencies' }
    $packages = (Resolve-Path -LiteralPath '.lake/packages').Path
    $deps = @($path -split ';' | Where-Object { $_ } |
        ForEach-Object { [IO.Path]::GetFullPath($_) } |
        Where-Object { $_.StartsWith("$packages\", [StringComparison]::OrdinalIgnoreCase) })
    if (!$deps) { throw 'No Git dependency paths found' }
    if (!(Test-Path -LiteralPath (Join-Path $lib 'KatLangRust.olean'))) {
        throw 'Use the library from a successful root build'
    }
    foreach ($stage in 'M3','M4') {
        $caseRoot = (New-Item -ItemType Directory -Path (Join-Path $scratch $stage)).FullName
        Set-Location $proofs
        foreach ($name in 'lean-toolchain','KatLangRust.lean') {
            Copy-Item -LiteralPath $name -Destination $caseRoot
        }
        # The Lean search path chooses the first package directory, so include
        # its nested modules too. Start each control with the verified library.
        Copy-Item -LiteralPath (Join-Path $lib 'Relations') -Destination $caseRoot -Recurse
        $module = if ($stage -eq 'M3') { 'Relations/Contract' } else { 'Relations/M4/Obligations' }
        $extra = "def Rust$stage.UnattestedObligation : Prop := True"
        $source = [IO.File]::ReadAllText((Join-Path $proofs "$module.lean"))
        [IO.File]::WriteAllText((Join-Path $caseRoot "$module.lean"), $source + "`n$extra`n")
        Set-Location $caseRoot
        $env:LEAN_PATH = (@($caseRoot,$lib) + $deps) -join [IO.Path]::PathSeparator
        Write-Output "Added $extra in $caseRoot/$module.lean"
        lean -DwarningAsError=true -o "$module.olean" "$module.lean"
        if ($LASTEXITCODE) { throw 'The test obligation failed to compile' }
        $hash = (Get-FileHash 'KatLangRust.lean').Hash
        if ($hash -ne (Get-FileHash (Join-Path $proofs 'KatLangRust.lean')).Hash) { throw 'Changed root' }
        Write-Output "Unchanged KatLangRust.lean SHA-256 $hash"
        $output = lean -DwarningAsError=true KatLangRust.lean 2>&1 | Out-String
        $code = $LASTEXITCODE
        Write-Output "Unproved obligation audit exit $code"
        Write-Output $output
        $errors = @($output -split "\r?\n" -cmatch 'error:')
        if ($code -ne 1 -or $errors.Count -ne 1 -or
            $errors[0] -cnotmatch "error: No public theorem for Rust$stage\.UnattestedObligation$") {
            throw "Did not reject the missing $stage proof for the intended reason"
        }
        Write-Output "Rejected unproved $stage obligation"
    }
    foreach ($case in 'Unmarked','Circular') {
        Set-Location $proofs
        $caseRoot = (New-Item -ItemType Directory -Path (Join-Path $scratch $case)).FullName
        foreach ($name in 'lean-toolchain','KatLangRust.lean') {
            Copy-Item -LiteralPath $name -Destination $caseRoot
        }
        Copy-Item -LiteralPath (Join-Path $lib 'Proofs') -Destination $caseRoot -Recurse
        if ($case -eq 'Unmarked') {
            $modules = @('Proofs/M4/HostWitness')
        } else {
            Copy-Item -LiteralPath (Join-Path $lib 'Relations') -Destination $caseRoot -Recurse
            $modules = @('Relations/M4/Obligations','Proofs/M4/Entry')
        }
        Set-Location $caseRoot
        $env:LEAN_PATH = (@($caseRoot,$lib) + $deps) -join [IO.Path]::PathSeparator
        foreach ($module in $modules) {
            $source = [IO.File]::ReadAllText((Join-Path $proofs "$module.lean"))
            if ($case -eq 'Unmarked') {
                $changed = $source -creplace '(?ms)^theorem unmarked :.*?(?=^/- The description of a host level)', ''
            } elseif ($module -ceq 'Relations/M4/Obligations') {
                $operation = 'signature.shapes.requires g id'
                $helper = "def circular (g : graph.Graph) (id : graph.Patterns) := $operation"
                $changed = $source.Replace('def ZeroSupply : Prop :=', "$helper`n`ndef ZeroSupply : Prop :=")
                $changed = $changed.Replace("$operation = .ok (Cardinality.required xs.val)", "$operation = circular g id")
                if (!$changed.Contains("$operation = circular g id")) { throw 'Expected result unchanged' }
            } else {
                $changed = $source.Replace('theorem zero_supply : ZeroSupply := Cardinality.requires',
                    'theorem zero_supply : ZeroSupply := fun _ _ _ _ => rfl')
            }
            if ($source -ceq $changed) { throw "Mutation did not affect $module" }
            [IO.File]::WriteAllText((Join-Path $caseRoot "$module.lean"), $changed)
            lean -DwarningAsError=true -o "$module.olean" "$module.lean"
            if ($LASTEXITCODE) { throw "$case failed to compile $module" }
        }
        $hash = (Get-FileHash 'KatLangRust.lean').Hash
        if ($hash -ne (Get-FileHash (Join-Path $proofs 'KatLangRust.lean')).Hash) { throw 'Changed root' }
        Write-Output "Unchanged KatLangRust.lean SHA-256 $hash"
        $output = lean -DwarningAsError=true KatLangRust.lean 2>&1 | Out-String
        $code = $LASTEXITCODE
        Write-Output "$case audit exit $code"
        Write-Output $output
        $messages = @($output -split "\r?\n")
        $errors = @($messages -cmatch 'error:')
        if ($case -eq 'Unmarked') {
            if ($code -ne 1 -or $errors.Count -ne 1 -or
                $errors[0] -cnotmatch 'error: Missing nonvacuity witness RustM4\.Host\.Witness\.unmarked$') {
                throw 'Expected exactly the missing token witness'
            }
            Write-Output 'Rejected removed M4 witness'
        } else {
            if ($code -or $errors.Count) { throw 'The reflexive theorem must compile before checking independence' }
            Set-Location $proofs
            try {
                Assert-SpecificationDependencies -Messages $messages
                throw 'Self-referential expected result went undetected'
            } catch {
                if ($_.Exception.Message -cne 'Source judgement uses an extracted decision katlang_kernel.signature.shapes.requires') {
                    throw
                }
                Write-Output 'Rejected circular M4 specification'
            }
        }
    }
} finally {
    $env:LEAN_PATH = $previous
    Pop-Location
}

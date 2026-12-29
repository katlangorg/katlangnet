#requires -Version 7.4
# Exercise the proof-status reader separately from the Lean prover. The
# fixture names below are intentionally absent from the theorem inventory.
[CmdletBinding()]
param()

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
. "$PSScriptRoot/ProofInventory.ps1"

$goals = @(
    'RustM4.Completion.ProductionCoverage',
    'RustM4.Completion.FragmentAgreement',
    'RustM4.Completion.SourceProgress',
    'RustM4.Completion.ParserStorage',
    'RustM4.Completion.SourceLookup',
    'RustM4.Completion.SignatureConstruction',
    'RustM4.Completion.AccessConstruction',
    'RustM4.Completion.ReportHistory',
    'RustM4.Completion.SourceVerdict',
    'RustM4.Completion.HostDecisionBound',
    'RustM4.HostTree.StructuralAgreement'
)
$complete = @()
for ($i = 0; $i -lt $goals.Count; $i++) {
    $complete += "Claim Proofs.Fixture RustM4.Fixture.f$i at 1 axioms []"
    $complete += "Observation $($goals[$i]) proved by RustM4.Fixture.f$i"
}
function Assert-Rejection {
    param([string[]]$Lines, [string]$Expected)
    try {
        $null = Assert-M4Completion -Messages $Lines
    } catch {
        if (!$_.Exception.Message.Contains($Expected, [StringComparison]::Ordinal)) { throw }
        return
    }
    throw "Accepted an invalid completion record ($Expected)"
}
$success = @(Assert-M4Completion -Messages $complete)
if ($success.Count -ne 2 -or $success[0] -cne "Verified $($goals.Count) required M4 proofs" -or
    $success[1] -cnotlike 'These proofs alone cannot certify M4.*') {
    throw 'The completion check must state the limits of a successful proof inventory'
}
for ($i = 0; $i -lt $goals.Count; $i++) {
    $goal = $goals[$i]
    $claim = $complete[2 * $i]
    $status = $complete[2 * $i + 1]
    $missing = @($complete -cne $status)
    $open = $missing + @("Open M4 obligation $goal")
    Assert-Rejection $missing "Missing or ambiguous status for $goal"
    Assert-Rejection ($complete + @("Open M4 obligation $goal")) "Missing or ambiguous status for $goal"
    Assert-Rejection @($complete -cne $claim) "No audited theorem for $goal"
    Assert-Rejection $open "Unproved obligations include $goal"
    $null = Assert-M4Completion -Messages $open -ReplayOnly
}
Assert-Rejection ($complete + @("Open M4 obligation RustM4.Fixture.extra")) 'Unknown open M4 obligation'
Write-Output "Proof status controls rejected $($goals.Count * 4 + 1) incomplete or inconsistent records"

#requires -Version 7.4
# Cargo metadata includes optional, target-specific, dev and build declarations.
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$rust = Split-Path -Parent $PSScriptRoot
Push-Location $rust
try {
    $text = cargo metadata --format-version 1 --no-deps --locked
    if ($LASTEXITCODE) { throw "cargo metadata failed ($LASTEXITCODE)" }
    $graph = $text | ConvertFrom-Json
    $expected = @{
        'katlang-kernel' = @{ kind = 'lib'; target = 'katlang_kernel'; uses = @() }
        'katlang' = @{ kind = 'lib'; target = 'katlang'; uses = @('katlang-kernel') }
        'katlang-cli' = @{ kind = 'bin'; target = 'katlang'; uses = @('katlang') }
    }
    if ($graph.workspace_root -ne $rust -or $graph.workspace_members.Count -ne $expected.Count -or
        $graph.packages.Count -ne $expected.Count) {
        throw 'Expected the virtual workspace and exactly the three KatLang packages'
    }
    foreach ($name in $expected.Keys) {
        $policy = $expected[$name]
        $found = @($graph.packages | Where-Object name -CEQ $name)
        if ($found.Count -ne 1) { throw "Missing or ambiguous package $name" }
        $pkg = $found[0]
        if ($pkg.id -cnotin $graph.workspace_members -or
            $pkg.manifest_path -ne (Join-Path $rust $name 'Cargo.toml')) {
            throw "Unexpected location or non-member $name"
        }
        $primary = @($pkg.targets | Where-Object { 'test' -notin $_.kind })
        $entry = if ($policy.kind -eq 'bin') { 'main.rs' } else { 'lib.rs' }
        if ($primary.Count -ne 1 -or $primary[0].name -cne $policy.target -or
            ($primary[0].kind -join ',') -cne $policy.kind -or
            ($primary[0].crate_types -join ',') -cne $policy.kind -or
            $primary[0].src_path -ne (Join-Path $rust $name 'src' $entry)) {
            throw "Unexpected production target in $name"
        }
        if ($name -eq 'katlang-kernel' -and
            ($pkg.dependencies.Count -ne 0 -or ($pkg.features | Get-Member -MemberType NoteProperty))) {
            throw 'The extracted kernel must have no dependencies or feature switches'
        }
        if ($name -eq 'katlang-kernel' -and $pkg.metadata -and $pkg.metadata.PSObject.Properties['charon']) {
            throw 'Charon settings belong to the extraction script only'
        }
        $edges = @($pkg.dependencies | Where-Object {
            $_.name -in $expected.Keys -or $_.PSObject.Properties['path'] -or
            $_.rename -in $expected.Keys
        })
        if ($edges.Count -ne $policy.uses.Count) { throw "Unexpected local dependency of $name" }
        foreach ($edge in $edges) {
            if ($edge.name -cnotin $policy.uses -or $edge.kind -or $edge.optional -or $edge.target -or
                $edge.rename -or $edge.path -ne (Join-Path $rust $edge.name)) {
                throw "Invalid dependency from $name to $($edge.name)"
            }
        }
        Write-Output "$name ($($primary[0].name) $($policy.kind)) depends on [$($policy.uses -join ', ')]"
    }
} finally {
    Pop-Location
}

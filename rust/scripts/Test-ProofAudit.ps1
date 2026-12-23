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
    foreach ($name in 'lean-toolchain','KatLangRust.lean') {
        Copy-Item -LiteralPath $name -Destination $scratch
    }
    $directory = New-Item -ItemType Directory -Path (Join-Path $scratch 'Relations')
    $module = 'Relations/Contract'
    foreach ($file in Get-ChildItem 'Relations' -File -Filter '*.lean') {
        if ($file.BaseName -ne 'Contract') {
            Copy-Item -LiteralPath (Join-Path $lib 'Relations' "$($file.BaseName).olean") -Destination $directory
        }
    }
    $extra = 'def RustM3.UnattestedObligation : Prop := True'
    $source = [IO.File]::ReadAllText((Join-Path $proofs "$module.lean"))
    [IO.File]::WriteAllText((Join-Path $scratch "$module.lean"), $source + "`n$extra`n")
    Set-Location $scratch
    $env:LEAN_PATH = (@($scratch,$lib) + $deps) -join [IO.Path]::PathSeparator
    Write-Output "Added $extra in $scratch/$module.lean"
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
        $errors[0] -cnotmatch 'error: No public theorem for RustM3\.UnattestedObligation$') {
        throw 'Did not reject the missing M3 proof for the intended reason'
    }
    Write-Output 'Rejected unproved M3 obligation'
} finally {
    $env:LEAN_PATH = $previous
    Pop-Location
}

#requires -Version 7.4
# Run once from a fresh checkout. Use the existing lock without a lake update.
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$env:CI = 'true'
$env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
$env:GIT_CONFIG_COUNT = '3'
$env:GIT_CONFIG_KEY_0 = 'core.longpaths'
$env:GIT_CONFIG_VALUE_0 = 'true'
$env:GIT_CONFIG_KEY_1 = 'core.autocrlf'
$env:GIT_CONFIG_VALUE_1 = 'false'
$env:GIT_CONFIG_KEY_2 = 'core.symlinks'
$env:GIT_CONFIG_VALUE_2 = 'false'
Push-Location (Join-Path (Split-Path -Parent $PSScriptRoot) 'proofs')
try {
    lake --no-cache build +KatLangArityLaws +KatLangArityLaws.SignatureCompletionLaws
    if ($LASTEXITCODE) { throw 'Failed to build the locked KatLang dependency' }

    # Fetch only the dependency closure imported by this backend.
    $backend = '.lake/packages/aeneas/backends/lean'
    $modules = @(Get-ChildItem "$backend/Aeneas","$backend/AeneasMeta" -Recurse -File -Filter '*.lean' |
        Select-String -Pattern '^(?:(?:public|meta|private) )*import (?:all )?((?:Mathlib|Batteries)\.[\w.]+)' |
        ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique)
    if (!$modules.Count) { throw 'No backend imports found' }
    lake exe cache get @modules
    if ($LASTEXITCODE) { throw 'Failed to retrieve the Mathlib cache' }
    lake --no-cache build +Aeneas
    if ($LASTEXITCODE) { throw 'Failed to build the locked backend' }
} finally {
    Pop-Location
}

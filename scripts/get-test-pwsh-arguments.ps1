# Arguments for dotnet test. An explicit override is already inherited by the test host.
if ([string]::IsNullOrWhiteSpace($env:KATLANG_PWSH)) {
    $name = if ([IO.Path]::DirectorySeparatorChar -eq '\') { 'pwsh.exe' } else { 'pwsh' }
    $executable = Join-Path $PSHOME $name
    if (Test-Path -LiteralPath $executable -PathType Leaf) {
        '--environment'
        "KATLANG_PWSH=$executable"
    }
}

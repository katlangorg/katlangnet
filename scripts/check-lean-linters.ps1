# Scan the source text, including Lean embedded in scripts and scoped options.
# Lake's diagnostic replay lives in .lake and can itself quote a disabling command.
$ErrorActionPreference = 'Stop'
$root = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..'))

# The three existing switches hide 130 warnings. Pin each complete line at its
# source location so another switch in the same file cannot inherit permission.
$allowed = @(
    'lean/KatLangArityLaws/EvaluatorCacheLaws.lean:49:unusedSectionVars'
    'lean/KatLangArityLaws/EvaluatorPublications.lean:54:unusedVariables'
    'lean/KatLangArityLaws/EvaluatorPublications.lean:55:unusedSectionVars'
)
$gap = '(?:\s|--[^\n]*\n|/-[\s\S]*?-/)+'
$disabled = [regex]"\bset_option${gap}(?:linter|«linter»)\.(?<name>[^\s]+?)${gap}false\b"
$violations = [Collections.Generic.List[string]]::new()
foreach ($file in Get-ChildItem -LiteralPath "$root/lean", "$root/scripts" -Force -Recurse -File) {
    $path = [IO.Path]::GetRelativePath($root, $file.FullName).Replace('\', '/')
    if ($path.StartsWith('lean/.lake/')) { continue }
    $source = [IO.File]::ReadAllText($file.FullName)
    foreach ($match in $disabled.Matches($source)) {
        $line = ($source.Substring(0, $match.Index) -split '\n').Count
        $name = $match.Groups['name'].Value
        $key = "${path}:${line}:$name"
        if ($key -cin $allowed -and ($source -split '\r?\n')[$line - 1] -ceq ("set_option linter.$name" + " false")) {
            $allowed = @($allowed | Where-Object { $_ -cne $key })
            continue
        }
        $violations.Add("${path}:${line}: Lean linter disabled by $($match.Value)")
    }
}
foreach ($key in $allowed) {
    $violations.Add("${key}: remove stale Lean linter exception")
}
if ($violations.Count) {
    throw ($violations -join [Environment]::NewLine)
}

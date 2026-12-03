#requires -Version 7.1
param(
    [string] $OutputDirectory = (Join-Path ([IO.Path]::GetTempPath()) ("module-clause-" + [guid]::NewGuid()))
)

$ErrorActionPreference = 'Stop'
$project = Join-Path $PSScriptRoot 'KatLang.ParserFuzz'
$manifest = Import-Csv (Join-Path $PSScriptRoot 'manifests/module-clause-mixed.tsv') -Delimiter "`t"
$output = (New-Item -ItemType Directory -Path $OutputDirectory).FullName
$family = Join-Path $output 'family'
$examples = (New-Item -ItemType Directory -Path (Join-Path $output 'examples')).FullName

dotnet run --no-build --project $project -- frontend-clause-source --write $family
if ($LASTEXITCODE) { throw 'Family seed export failed.' }

$expected = @{}
foreach ($row in $manifest) {
    $seeds = if ($row.run.StartsWith('P-')) { Join-Path $project 'FrontendTestcases' } else { $family }
    $bytes = [Collections.Generic.List[byte]]::new([IO.File]::ReadAllBytes((Join-Path $seeds $row.seed)))
    foreach ($edit in $row.edits.Split(' ')) {
        # Offsets refer to the unmodified seed. The manifest lists them from right to left.
        $offset, $length, $hex = $edit.Split(':')
        $bytes.RemoveRange([int]$offset, [int]$length)
        $bytes.InsertRange([int]$offset, [Convert]::FromHexString($hex))
    }

    $file = Join-Path $examples $row.sha256
    [IO.File]::WriteAllBytes($file, $bytes.ToArray())
    if ((Get-FileHash -LiteralPath $file).Hash -ne $row.sha256) { throw "Byte mismatch for $file" }
    $expected.Add($file, "published [$($row.published)]; refused [$($row.refused)];")
}

$observations = dotnet run --no-build --project $project -- frontend-clause-observe $examples
if ($LASTEXITCODE) { throw "Observation failed: $observations" }
foreach ($line in $observations) {
    Write-Output $line
    if ($line -match '^(.+): selectable: ') {
        $file = $Matches[1]
        if (!$expected.ContainsKey($file) -or !$line.Contains($expected[$file])) { throw "Outcome mismatch: $line" }
        $expected.Remove($file)
    }
}
if ($expected.Count) { throw "Missing observations for $($expected.Keys -join ', ')" }

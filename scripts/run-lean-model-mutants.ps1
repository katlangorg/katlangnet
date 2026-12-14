[CmdletBinding()]
param(
    # Mutant names from the catalog. They take precedence over -Groups: when -Mutants names at least
    # one mutant, exactly the named mutants run (an unknown name is an error), and -Groups, its
    # default or a value passed beside them, is neither applied nor checked against the catalog.
    # Empty: every mutant of the -Groups groups.
    [string[]]$Mutants = @(),

    # Catalog groups to run when -Mutants names no mutant; a group the catalog lacks is then an
    # error, the default groups included. "hunt-controls" (seven mutants the corpora
    # already killed during the 2026-11-20 hunt), "parent-lookup" (four mutants of the structural
    # parent declaration search), "lexical-order" (the order of the lexical chain's passes) and
    # "body-admission" (the duplicate name rule of the public admission, and the incoming check of a
    # program as received) are left out by default to keep the default run short; the weekly
    # workflow names every group.
    [string[]]$Groups = @("hunt-gaps", "extension"),

    # The mutant catalog (scripts/lean-model-mutants.psd1).
    [string]$Catalog = "",

    # Parent for a fresh, run-private Lake workspace. Defaults to the system temporary directory.
    [string]$Workspace = "",

    # Take the four corpus modules, and the local modules they import, from this commit instead of
    # the working tree, against the working tree's model: what an earlier corpus made of a mutant.
    # The catalog's `Expect` describes the current corpora, so it is not enforced for such a run. A
    # corpus of that commit which the current model cannot run (its imports do not build, it does
    # not elaborate, or its guards fail on the unmodified model) is reported as Incompatible: that
    # is neither a baseline failure nor a mutant outcome. It is left out of every mutant, the
    # mutants are measured over the remaining corpora, and the run ends nonzero naming it.
    [string]$CorpusRevision = "",

    # Additional Lean modules of `#guard`s elaborated against the baseline and every mutant, and
    # reported apart from the corpora: candidate witnesses for a surviving mutant. A control may
    # import local modules of lean/ besides the model (an existing guard module with its proof
    # module, for example); they are taken from the working tree and built for each candidate.
    [string[]]$ControlModules = @(),

    # A mutant step (a build, the imports of one corpus, or one corpus) is stopped after
    # max(MinimumTimeoutSeconds, TimeoutFactor x the same step's baseline time in this run). The
    # baseline itself has no deadline. A wrong decision can make the model loop on a corpus
    # program, so a mutant needs one.
    [ValidateRange(2, 100)]
    [int]$TimeoutFactor = 6,

    [ValidateRange(30, 86400)]
    [int]$MinimumTimeoutSeconds = 240,

    # After the imports build, elaborate HostParent alongside the other corpora on the same
    # candidate. At most two Lean processes read the built model. The weekly workflow opts in.
    [switch]$OverlapCorpora,

    # Check the catalog's anchors against lean/KatLang.lean, its `Witnesses` against the cases of the
    # witness module and its `RequiredKillers` against the cases of the working tree's corpora, and
    # stop: no workspace, no build.
    [switch]$CheckCatalog
)

# The Lean-model mutation campaign (docs/design/lean-model-mutation-campaign-2026-12.md:
# the fixture, the current measurements and the cadence; lean-model-mutation-campaign-2026-11.md:
# the pilot). It runs on demand, and in CI: the Lean job of .github/workflows/validate.yml runs
# -CheckCatalog over every group on every pull request and push, and
# .github/workflows/lean-mutation-weekly.yml runs every group on main once a week (one group or
# named mutants on dispatch); ContinuousIntegrationPolicyTests requires both to name exactly the
# catalog's groups.
# It asks whether the generated Lean/C# differential corpora notice a wrong decision in the Lean
# model: it copies lean/KatLang.lean, the four corpus modules and every local module they import,
# transitively, into a scratch Lake workspace OUTSIDE the tracked tree, checks that the unmodified
# copy passes every `#guard` (the baseline), and then, ONE MUTANT AT A TIME, rewrites the copy of
# the model with one catalogued substitution, builds it, builds each corpus's imports against it
# and elaborates the corpora. A mutant is
#   Killed        at least one `#guard` of a corpus fails (the failing guards name the cases);
#   Survived      every corpus elaborates cleanly: no committed guard notices the change;
#   Invalid       an anchor does not match exactly once, the substitution changes nothing, or the
#                 mutated model does not build;
#   TimedOut      a step exceeded its deadline and no guard had failed (never counted as a kill:
#                 a loop the mutant causes and a slow machine look the same from here);
#   Inconclusive  no guard failed, and a corpus reported other errors, Lean ended abnormally
#                 (a mutant that recurses without bound ends in the interpreter's deep-recursion
#                 abort, which loses the rest of that module), or a module the corpus imports did
#                 not build against the mutated model, so its guards never ran.
# A corpus that was stopped at its deadline or aborted keeps the guard failures it reported before
# that, so such a mutant is still Killed, with that corpus marked as partial. A corpus whose imports
# do not build (ImportsFailed) contributes no guard: a proof module rejecting the mutated model is
# reported with the module and its first error, and is never counted as a kill.
# The tracked files are read, never written: the run fingerprints the repository and the copied
# inputs before and after and fails if either changed. Every log and the results go to a fresh
# git-ignored artifacts/validation/lean-model-mutants-* directory (a temporary directory if that
# path is not ignored). It fails when the baseline is not clean, when a mutant is Invalid, TimedOut
# or Inconclusive, when a verdict disagrees with the catalog's `Expect`, or when a corpus of
# -CorpusRevision is incompatible with the current model (reported apart from the other two); the
# summary (summary.md, and the job summary in a GitHub Actions job) ends with those problems. It is
# not a validation level, runs no .NET test, and does not change the `validate-all.ps1` phase contract.

$ErrorActionPreference = "Stop"
Set-StrictMode -Version Latest

$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path

# A relative -Catalog, -Workspace or -ControlModules path is the caller's, not the repository's.
$callerDirectory = (Get-Location).ProviderPath
$Catalog = if ([string]::IsNullOrWhiteSpace($Catalog)) {
    Join-Path $PSScriptRoot "lean-model-mutants.psd1"
}
else {
    [System.IO.Path]::GetFullPath($Catalog, $callerDirectory)
}

# The four generated corpora, in report order. The local modules each imports besides the model
# are read from its header when the fixture is built (Add-FixtureImports).
$corpora = @(
    [pscustomobject]@{ Name = "LanguageSpec"; Path = "LanguageSpecCases.lean" },
    [pscustomobject]@{ Name = "SemanticExplorer"; Path = "SemanticExplorerCases.lean" },
    [pscustomobject]@{ Name = "SEM-2C"; Path = "CoreTests/SemanticGeneratedCases.lean" },
    [pscustomobject]@{ Name = "HostParent"; Path = "CoreTests/HostParentDifferential.lean" }
)
$workspaceConfiguration = @("lakefile.lean", "lake-manifest.json", "lean-toolchain")
$modelPath = "KatLang.lean"
$modelModule = "KatLang"
$maximumErrors = 100000

function Get-TextDigest {
    param([AllowEmptyString()][Parameter(Mandatory = $true)][string]$Text)

    $bytes = [System.Text.Encoding]::UTF8.GetBytes($Text)
    return [System.Convert]::ToHexString([System.Security.Cryptography.SHA256]::HashData($bytes))
}

function Invoke-Git {
    param([Parameter(Mandatory = $true)][string[]]$Arguments)

    # An array, so a command without output yields no element (never one null element).
    $output = @(& git @Arguments)
    if ($LASTEXITCODE -ne 0) {
        throw "git $($Arguments -join ' ') failed with exit code $LASTEXITCODE"
    }

    return $output
}

function Get-RepositorySnapshot {
    # The same four parts as validate-all.ps1: the porcelain status alone would miss a rewrite of a
    # file that was already modified when the run began.
    $status = (Invoke-Git @("status", "--porcelain=v1", "--untracked-files=all")) -join "`n"
    $indexDiff = (Invoke-Git @("diff", "--cached", "--binary", "--no-ext-diff", "--no-textconv", "--")) -join "`n"
    $worktreeDiff = (Invoke-Git @("diff", "--binary", "--no-ext-diff", "--no-textconv", "--")) -join "`n"
    $untracked = [System.Collections.Generic.List[string]]::new()
    foreach ($path in @(Invoke-Git @("ls-files", "--others", "--exclude-standard")) | Sort-Object) {
        $untracked.Add("$path`0$((Invoke-Git @('hash-object', '--no-filters', '--', $path)) -join '')")
    }

    return [pscustomobject]@{
        Head = (Invoke-Git @("rev-parse", "HEAD")) -join ""
        Status = $status
        IndexDigest = Get-TextDigest -Text $indexDiff
        WorktreeDigest = Get-TextDigest -Text $worktreeDiff
        UntrackedDigest = Get-TextDigest -Text ($untracked -join "`n")
    }
}

function Test-SameSnapshot {
    param([Parameter(Mandatory = $true)]$Before, [Parameter(Mandatory = $true)]$After)

    return $Before.Head -ceq $After.Head `
        -and $Before.Status -ceq $After.Status `
        -and $Before.IndexDigest -ceq $After.IndexDigest `
        -and $Before.WorktreeDigest -ceq $After.WorktreeDigest `
        -and $Before.UntrackedDigest -ceq $After.UntrackedDigest
}

function Get-InputDigests {
    param([Parameter(Mandatory = $true)][string[]]$RelativePaths, [string]$Directory = (Join-Path $repoRoot "lean"))

    $digests = [ordered]@{}
    foreach ($relative in $RelativePaths) {
        $digests[$relative] = (Get-FileHash -LiteralPath (Join-Path $Directory $relative) -Algorithm SHA256).Hash
    }

    return $digests
}

# Writes one file of a commit to a path, byte for byte.
function Save-CommittedFile {
    param(
        [Parameter(Mandatory = $true)][string]$Commit,
        [Parameter(Mandatory = $true)][string]$RepositoryPath,
        [Parameter(Mandatory = $true)][string]$Destination
    )

    $info = [System.Diagnostics.ProcessStartInfo]::new("git")
    foreach ($argument in @("cat-file", "blob", "${Commit}:$RepositoryPath")) {
        $info.ArgumentList.Add($argument)
    }

    $info.WorkingDirectory = $repoRoot
    $info.UseShellExecute = $false
    $info.RedirectStandardOutput = $true
    $info.RedirectStandardError = $true
    $process = [System.Diagnostics.Process]::Start($info)
    try {
        $errors = $process.StandardError.ReadToEndAsync()
        $stream = [System.IO.File]::Create($Destination)
        try {
            $process.StandardOutput.BaseStream.CopyTo($stream)
        }
        finally {
            $stream.Dispose()
        }

        $process.WaitForExit()
        if ($process.ExitCode -ne 0) {
            throw "git cat-file blob ${Commit}:$RepositoryPath failed: $($errors.GetAwaiter().GetResult().Trim())"
        }
    }
    finally {
        $process.Dispose()
    }
}

# The modules a Lean file imports: the `import` commands of its header, the leading run of commands
# (`module`, `prelude`, `import`) that ends at the first other command. Comments may stand between them.
function Get-ImportedModules {
    param([AllowEmptyString()][Parameter(Mandatory = $true)][string]$Text)

    $modules = [System.Collections.Generic.List[string]]::new()
    $depth = 0
    foreach ($line in $Text.Replace("`r`n", "`n").Split("`n")) {
        # The line without its comments: `/- ... -/` nests and may span lines.
        $code = [System.Text.StringBuilder]::new()
        for ($index = 0; $index -lt $line.Length; $index++) {
            $pair = if ($index + 1 -lt $line.Length) { $line.Substring($index, 2) } else { "" }
            if ($pair -ceq "/-") { $depth++; $index++ }
            elseif ($depth -gt 0) { if ($pair -ceq "-/") { $depth--; $index++ } }
            elseif ($pair -ceq "--") { break }
            else { [void]$code.Append($line[$index]) }
        }

        $rest = $code.ToString().Trim()
        while ($rest.Length -gt 0) {
            $import = [regex]::Match($rest, '^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(?<module>\S+)\s*')
            if ($import.Success) {
                $modules.Add($import.Groups["module"].Value)
                $rest = $rest.Substring($import.Length)
                continue
            }

            $keyword = [regex]::Match($rest, '^(?:module|prelude)(?:\s+|$)')
            if (-not $keyword.Success) {
                return @($modules)
            }

            $rest = $rest.Substring($keyword.Length)
        }
    }

    return @($modules)
}

# The file of a module under lean/, or $null for a name that no plain path spells.
function ConvertTo-ModulePath {
    param([Parameter(Mandatory = $true)][string]$Module)

    if ($Module -cnotmatch '^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$') {
        return $null
    }

    return $Module.Replace(".", "/") + ".lean"
}

# Writes lean/<Relative> of a commit, or of the working tree when the commit is empty, to a path.
function Copy-LeanSource {
    param(
        [Parameter(Mandatory = $true)][string]$Relative,
        [AllowEmptyString()][Parameter(Mandatory = $true)][string]$Commit,
        [Parameter(Mandatory = $true)][string]$Destination
    )

    New-Item -ItemType Directory -Force -Path ([System.IO.Path]::GetDirectoryName($Destination)) | Out-Null
    if ($Commit) {
        Save-CommittedFile -Commit $Commit -RepositoryPath "lean/$Relative" -Destination $Destination
    }
    else {
        Copy-Item -LiteralPath (Join-Path $repoRoot "lean/$Relative") -Destination $Destination -Force
    }
}

# Puts lean/<Relative> into the workspace from a commit, or from the working tree when the commit is
# empty, and records where it came from. Returns $false when that source has no such file (for an
# imported name: a toolchain module). One workspace holds one file per module, so a file wanted
# from both sources (a corpus of -CorpusRevision and a control of the working tree) must be the
# same bytes in both.
function Add-FixtureFile {
    param(
        [Parameter(Mandatory = $true)][string]$Relative,
        [AllowEmptyString()][Parameter(Mandatory = $true)][string]$Commit,
        [Parameter(Mandatory = $true)][string]$WorkspaceDirectory,
        [Parameter(Mandatory = $true)]$Files
    )

    if ($Commit) {
        & git cat-file -e "${Commit}:lean/$Relative" 2>$null
        if ($LASTEXITCODE -ne 0) { return $false }
    }
    elseif (-not (Test-Path -LiteralPath (Join-Path $repoRoot "lean/$Relative") -PathType Leaf)) {
        return $false
    }

    $destination = Join-Path $WorkspaceDirectory $Relative
    if ($Files.Contains($Relative)) {
        if ($Files[$Relative].Origin -cne $Commit) {
            $incoming = "$destination.incoming"
            Copy-LeanSource -Relative $Relative -Commit $Commit -Destination $incoming
            $same = (Get-FileHash -LiteralPath $incoming -Algorithm SHA256).Hash -ceq $Files[$Relative].Digest
            Remove-Item -LiteralPath $incoming -Force
            if (-not $same) {
                $names = @($Files[$Relative].Origin, $Commit) | ForEach-Object { if ($_) { "commit $_" } else { "the working tree" } }
                throw "lean/$Relative is imported from $($names[0]) and from $($names[1]), which hold different versions of it; one fixture cannot serve both"
            }
        }

        return $true
    }

    Copy-LeanSource -Relative $Relative -Commit $Commit -Destination $destination
    $Files[$Relative] = [pscustomobject]@{
        Origin = $Commit
        Digest = (Get-FileHash -LiteralPath $destination -Algorithm SHA256).Hash
    }
    return $true
}

# Puts the local modules a Lean file imports into the workspace, transitively, and lists their paths
# in $Ordered, a module after the modules it imports. The model is never among them: its copy is
# written per candidate. An imported name the source has no file for is a toolchain module.
function Add-FixtureImports {
    param(
        [Parameter(Mandatory = $true)][string]$File,
        [AllowEmptyString()][Parameter(Mandatory = $true)][string]$Commit,
        [Parameter(Mandatory = $true)][string]$WorkspaceDirectory,
        [Parameter(Mandatory = $true)]$Files,
        [Parameter(Mandatory = $true)][AllowEmptyCollection()][System.Collections.Generic.List[string]]$Ordered,
        [Parameter(Mandatory = $true)][AllowEmptyCollection()][System.Collections.Generic.HashSet[string]]$Visited
    )

    foreach ($module in @(Get-ImportedModules -Text ([System.IO.File]::ReadAllText($File)))) {
        if ($module -ceq $modelModule) {
            continue
        }

        $relative = ConvertTo-ModulePath -Module $module
        if ($null -eq $relative -or -not $Visited.Add($relative)) {
            continue
        }

        if (-not (Add-FixtureFile -Relative $relative -Commit $Commit -WorkspaceDirectory $WorkspaceDirectory -Files $Files)) {
            continue
        }

        Add-FixtureImports -File (Join-Path $WorkspaceDirectory $relative) -Commit $Commit -WorkspaceDirectory $WorkspaceDirectory `
            -Files $Files -Ordered $Ordered -Visited $Visited
        $Ordered.Add($relative)
    }
}

# A corpus or control module of the fixture with the imports the workspace builds for it: explicit
# module targets (`+Module`), so a module named like a library builds that one module only.
function New-FixtureUnit {
    param(
        [Parameter(Mandatory = $true)][string]$Name,
        [Parameter(Mandatory = $true)][string]$LogName,
        [Parameter(Mandatory = $true)][string]$Path,
        [AllowEmptyString()][Parameter(Mandatory = $true)][string]$Commit,
        [Parameter(Mandatory = $true)][string]$WorkspaceDirectory,
        [Parameter(Mandatory = $true)]$Files
    )

    $imports = [System.Collections.Generic.List[string]]::new()
    Add-FixtureImports -File (Join-Path $WorkspaceDirectory $Path) -Commit $Commit -WorkspaceDirectory $WorkspaceDirectory `
        -Files $Files -Ordered $imports -Visited ([System.Collections.Generic.HashSet[string]]::new())
    return [pscustomobject]@{
        Name = $Name
        LogName = $LogName
        Path = $Path
        Imports = @($imports)
        Targets = @($imports | ForEach-Object { "+" + $_.Substring(0, $_.Length - 5).Replace("/", ".") })
        Unavailable = ""
    }
}

function Initialize-Diagnostics {
    # A fresh directory under artifacts/validation/ once git confirms it is ignored, otherwise an
    # external temporary directory. Nothing existing is overwritten or deleted.
    $name = "lean-model-mutants-{0:yyyyMMddTHHmmssZ}-{1}" -f [DateTime]::UtcNow, $PID
    $relative = "artifacts/validation/$name"
    & git check-ignore -q -- "$relative/results.json"
    $directory = if ($LASTEXITCODE -eq 0) {
        Join-Path $repoRoot $relative
    }
    else {
        Join-Path ([System.IO.Path]::GetTempPath()) "katlang-$name"
    }

    New-Item -ItemType Directory -Force -Path $directory | Out-Null
    return $directory
}

function Resolve-Workspace {
    $path = if ([string]::IsNullOrWhiteSpace($Workspace)) {
        [System.IO.Path]::GetTempPath()
    }
    else {
        $Workspace
    }

    $parent = [System.IO.Path]::GetFullPath($path, $callerDirectory)
    $full = Join-Path $parent ("katlang-mutants-" + [guid]::NewGuid().ToString("N"))
    $rootWithSeparator = $repoRoot.TrimEnd([System.IO.Path]::DirectorySeparatorChar, [System.IO.Path]::AltDirectorySeparatorChar) + [System.IO.Path]::DirectorySeparatorChar
    $comparison = if ($IsWindows) { [System.StringComparison]::OrdinalIgnoreCase } else { [System.StringComparison]::Ordinal }
    if ($full.Equals($repoRoot, $comparison) -or $full.StartsWith($rootWithSeparator, $comparison)) {
        # Inside the checkout only where git ignores it: a mutated model must never be a candidate file.
        & git check-ignore -q -- (Join-Path $full "KatLang.lean")
        if ($LASTEXITCODE -ne 0) {
            throw "the workspace '$full' is inside the repository and not git-ignored; the mutated model must stay out of the tracked tree"
        }
    }

    # Never reuse someone else's inputs, symlinks or Lake cache, even for two runs with one parent.
    New-Item -ItemType Directory -Path $full -ErrorAction Stop | Out-Null
    # Git resolves the working directory physically, including junctions leading into a checkout.
    $inside = & git -C $full rev-parse --is-inside-work-tree 2>$null
    if ($LASTEXITCODE -eq 0 -and $inside -eq "true") {
        & git -C $full check-ignore -q -- KatLang.lean
        if ($LASTEXITCODE -ne 0) { throw "the scratch directory '$full' is in an unignored worktree" }
    }
    return $full
}

function ConvertTo-Lf {
    param([AllowEmptyString()][Parameter(Mandatory = $true)][string]$Text)

    return $Text.Replace("`r`n", "`n")
}

function Get-OccurrenceCount {
    param([Parameter(Mandatory = $true)][string]$Text, [Parameter(Mandatory = $true)][string]$Fragment)

    $count = 0
    $index = $Text.IndexOf($Fragment, [System.StringComparison]::Ordinal)
    while ($index -ge 0) {
        $count++
        $index = $Text.IndexOf($Fragment, $index + 1, [System.StringComparison]::Ordinal)
    }

    return $count
}

# Applies a mutant's substitutions to the model text. Returns the mutated text, or the reason the
# mutant is invalid: every anchor must match exactly once and the result must differ from the model.
function Get-MutatedModel {
    param([Parameter(Mandatory = $true)][string]$Model, [Parameter(Mandatory = $true)]$Mutant)

    $text = $Model
    $sites = [System.Collections.Generic.List[int]]::new()
    $number = 0
    foreach ($edit in @($Mutant.Edits)) {
        $number++
        $find = ConvertTo-Lf -Text ([string]$edit.Find)
        $replace = ConvertTo-Lf -Text ([string]$edit.Replace)
        if ($find.Length -eq 0) {
            return [pscustomobject]@{ Text = $null; Problem = "edit $number has an empty anchor"; Lines = @() }
        }

        $count = Get-OccurrenceCount -Text $text -Fragment $find
        if ($count -ne 1) {
            return [pscustomobject]@{ Text = $null; Problem = "the anchor of edit $number matches $count times (exactly 1 required)"; Lines = @() }
        }

        $index = $text.IndexOf($find, [System.StringComparison]::Ordinal)
        $sites.Add(($text.Substring(0, $index).Split("`n").Length))
        $text = $text.Substring(0, $index) + $replace + $text.Substring($index + $find.Length)
    }

    if ($text -ceq $Model) {
        return [pscustomobject]@{ Text = $null; Problem = "the substitutions leave the model unchanged"; Lines = @($sites) }
    }

    return [pscustomobject]@{ Text = $text; Problem = $null; Lines = @($sites) }
}

# Runs `lake` in the workspace with its whole output captured to a log. A positive deadline stops the
# process tree when it passes; the exit code is then null and TimedOut is set. Keep this function
# self-contained: the HostParent elaboration can run in a separate PowerShell runspace.
function Invoke-Lake {
    param(
        [Parameter(Mandatory = $true)][string[]]$Arguments,
        [Parameter(Mandatory = $true)][string]$WorkingDirectory,
        [Parameter(Mandatory = $true)][string]$Log,
        [int]$TimeoutSeconds = 0
    )

    $ErrorActionPreference = "Stop"
    $maximumLogCharacters = 400000
    $info = [System.Diagnostics.ProcessStartInfo]::new("lake")
    foreach ($argument in $Arguments) {
        $info.ArgumentList.Add($argument)
    }

    $info.WorkingDirectory = $WorkingDirectory
    $info.UseShellExecute = $false
    $info.RedirectStandardOutput = $true
    $info.RedirectStandardError = $true
    $info.StandardOutputEncoding = [System.Text.Encoding]::UTF8
    $info.StandardErrorEncoding = [System.Text.Encoding]::UTF8

    $watch = [System.Diagnostics.Stopwatch]::StartNew()
    $process = [System.Diagnostics.Process]::Start($info)
    try {
        $standardOutput = $process.StandardOutput.ReadToEndAsync()
        $standardError = $process.StandardError.ReadToEndAsync()
        $timedOut = $false
        if ($TimeoutSeconds -gt 0) {
            if (-not $process.WaitForExit([TimeSpan]::FromSeconds($TimeoutSeconds))) {
                $timedOut = $true
                try { $process.Kill($true) } catch { }
            }
        }

        $process.WaitForExit()
        $text = $standardOutput.GetAwaiter().GetResult() + $standardError.GetAwaiter().GetResult()
        $exitCode = if ($timedOut) { $null } else { $process.ExitCode }
    }
    finally {
        $process.Dispose()
    }

    # An aborting Lean process can print a stack trace of tens of megabytes: the log keeps both ends.
    $logged = if ($text.Length -gt $maximumLogCharacters) {
        $half = [int]($maximumLogCharacters / 2)
        $text.Substring(0, $half) + "`n... [$($text.Length - $maximumLogCharacters) characters omitted] ...`n" + $text.Substring($text.Length - $half)
    }
    else {
        $text
    }

    [System.IO.File]::WriteAllText($Log, $logged, [System.Text.UTF8Encoding]::new($false))
    return [pscustomobject]@{
        ExitCode = $exitCode
        TimedOut = $timedOut
        Seconds = [Math]::Round($watch.Elapsed.TotalSeconds, 1)
        Output = $text
    }
}

# Case labels: the case each `#guard` of a module belongs to, as the kill lists, `RequiredKillers` and
# `Witnesses` name it. A CASE HEADER is a comment line of one of the forms the generators write,
#   -- <id>: <text>              -- <id> [<category>]: <text>       label <id>
#   -- <id> [<role>]             (a member of a case)               label <id> [<role>]
#   -- <id>                      (alone on the line)                label <id>
# The first header in a comment block supplies its label. Further lines, including a divergence's
# `-- Reason:`, describe the same case. Generated program guards name their case definition even
# when they appear under a later evidence note. Standalone witnesses and exporter examples take
# their header from the comment block above the guard group. Unnamed guards report their line.
$caseHeaderPatterns = @(
    [regex]::new('^-- (?<id>[A-Za-z0-9_][A-Za-z0-9_.+/-]*)(?: \[[^\]]+\])?:(?:\s|$)'),
    [regex]::new('^-- (?<id>[A-Za-z0-9_][A-Za-z0-9_.+/-]*)(?<role> \[[^\]]+\])?\s*$')
)
$commentLinePattern = [regex]::new('^--(?:\s|$)')
$guardLinePattern = [regex]::new('^#guard\s')
$continuationLinePattern = [regex]::new('^\s+\S')
$definitionPattern = [regex]::new('^(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:def|abbrev)\s+(?<name>[^\s:(\[{]+)')
$guardNonCodePattern = [regex]::new('"(?:[^"\\]|\\.)*"|--[^\n]*')
$identifierPattern = [regex]::new("[A-Za-z_][A-Za-z0-9_'?!]*")
$caseLabelCache = @{}

# The label of a case header line, or $null.
function Get-CaseHeader {
    param([Parameter(Mandatory = $true)][AllowEmptyString()][string]$Line)

    foreach ($pattern in $caseHeaderPatterns) {
        $match = $pattern.Match($Line)
        if ($match.Success) {
            $role = $match.Groups["role"]
            return $match.Groups["id"].Value + $(if ($role.Success) { $role.Value } else { "" })
        }
    }

    return $null
}

# Every guard's case label (see above), keyed by the guard's 1-based line number; computed once per
# module text in a run.
function Get-GuardCases {
    param([Parameter(Mandatory = $true)][AllowEmptyString()][string[]]$Lines)

    $key = Get-TextDigest -Text ($Lines -join "`n")
    if ($caseLabelCache.ContainsKey($key)) {
        return $caseLabelCache[$key]
    }

    $labels = @{}
    # Lean names are case-sensitive; a PowerShell hashtable is not.
    $definitions = [System.Collections.Generic.Dictionary[string, int]]::new([System.StringComparer]::Ordinal)
    $definitionCases = @{}
    $header = $null
    $previousWasComment = $false
    for ($index = 0; $index -lt $Lines.Length; $index++) {
        $line = $Lines[$index]
        if ($commentLinePattern.IsMatch($line)) {
            if (-not $previousWasComment) { $header = $null }
            if ($null -eq $header) { $header = Get-CaseHeader -Line $line }
            $previousWasComment = $true
            continue
        }

        $definition = $definitionPattern.Match($line)
        if ($definition.Success) {
            $name = $definition.Groups["name"].Value
            if ($previousWasComment -and $null -ne $header) {
                $definitions[$name] = $index
                $definitionCases[$index] = $header
            }
            else {
                [void]$definitions.Remove($name)
            }
        }
        $previousWasComment = $false

        if (-not $guardLinePattern.IsMatch($line)) {
            if (-not $continuationLinePattern.IsMatch($line)) { $header = $null }
            continue
        }

        $command = [System.Text.StringBuilder]::new($line)
        for ($next = $index + 1; $next -lt $Lines.Length -and $continuationLinePattern.IsMatch($Lines[$next]); $next++) {
            [void]$command.Append("`n").Append($Lines[$next])
        }

        $nearest = -1
        $position = 0
        $code = $guardNonCodePattern.Replace($command.ToString(), " ")
        foreach ($identifier in $identifierPattern.Matches($code)) {
            if ($definitions.TryGetValue($identifier.Value, [ref]$position) -and $position -gt $nearest) {
                $nearest = $position
            }
        }

        $label = if ($nearest -ge 0) { $definitionCases[$nearest] } else { $header }
        $labels[$index + 1] = if ($null -ne $label) { $label } else { "(line $($index + 1))" }
    }

    $caseLabelCache[$key] = $labels
    return $labels
}

# Use the same ordinal membership check for catalog admission and measured failures. A fallback
# line number can locate a guard in the report, but cannot name a case in either catalog field.
function Get-MissingCaseIds {
    param([string[]]$Required, [System.Collections.Generic.HashSet[string]]$Observed)

    foreach ($id in $Required) {
        if ($id -cmatch '^\(line \d+\)$' -or -not $Observed.Contains($id)) { $id }
    }
}

# Only a failed-guard diagnostic on a `#guard` line counts as a failing guard. Keep every other
# elaboration error separate, since it is not evidence that a guard noticed the mutant.
function Read-ModuleOutcome {
    param(
        [Parameter(Mandatory = $true)][string]$RelativePath,
        [Parameter(Mandatory = $true)][string]$WorkspaceDirectory,
        [Parameter(Mandatory = $true)][string]$Log,
        [Parameter(Mandatory = $true)]$Run
    )

    $sourceLines = [System.IO.File]::ReadAllText((Join-Path $WorkspaceDirectory $RelativePath)).Replace("`r`n", "`n").Split("`n")
    $outputLines = $run.Output.Replace("`r`n", "`n").Split("`n")
    $guards = [System.Collections.Generic.List[object]]::new()
    $others = [System.Collections.Generic.List[object]]::new()
    $caseLabels = $null
    for ($index = 0; $index -lt $outputLines.Length; $index++) {
        $match = [regex]::Match($outputLines[$index], '^(?<file>.+?):(?<line>\d+):(?<column>\d+): error(?:\([^)]*\))?: ?(?<message>.*)$')
        if (-not $match.Success) {
            continue
        }

        $lineNumber = [int]$match.Groups["line"].Value
        $source = if ($lineNumber -ge 1 -and $lineNumber -le $sourceLines.Length) { $sourceLines[$lineNumber - 1] } else { "" }
        $message = $match.Groups["message"].Value.Trim()
        $guardDiagnostic = $false
        if ($message -ceq "Expression") {
            for ($next = $index + 1; $next -lt $outputLines.Length; $next++) {
                if ($outputLines[$next].StartsWith("  ", [System.StringComparison]::Ordinal)) { continue }
                $guardDiagnostic = $outputLines[$next] -ceq 'did not evaluate to `true`'
                break
            }
        }
        $isGuard = $guardDiagnostic -and ($match.Groups["file"].Value.Replace('\', '/') -ceq $RelativePath) -and
            $source -cmatch '^#guard\s'
        if ($isGuard) {
            if ($null -eq $caseLabels) {
                $caseLabels = Get-GuardCases -Lines $sourceLines
            }

            $guards.Add([pscustomobject]@{
                Line = $lineNumber
                Case = $caseLabels[$lineNumber]
                Guard = if ($source.Length -gt 240) { $source.Substring(0, 240) + "..." } else { $source }
            })
        }
        else {
            $detail = if ($message.Length -gt 0) { $message } elseif ($index + 1 -lt $outputLines.Length) { $outputLines[$index + 1].Trim() } else { "" }
            $others.Add([pscustomobject]@{ Line = $lineNumber; Message = if ($detail.Length -gt 240) { $detail.Substring(0, 240) + "..." } else { $detail } })
        }
    }

    # Lean ended abnormally without reporting an error at a source position: the interpreter's
    # deep-recursion abort, a crash, or a missing tool. The module's remaining guards never ran.
    $aborted = -not $run.TimedOut -and $run.ExitCode -ne 0 -and ($guards.Count + $others.Count) -eq 0
    $abortedPartial = -not $run.TimedOut -and $run.Output.Contains("deep recursion was detected", [System.StringComparison]::Ordinal)
    $state = if ($others.Count -gt 0) { "OtherErrors" }
        elseif ($guards.Count -gt 0) { "GuardsFailed" }
        elseif ($run.TimedOut) { "TimedOut" }
        elseif ($aborted -or $abortedPartial) { "Aborted" }
        else { "Clean" }
    $firstLine = @($outputLines | Where-Object { $_.Trim().Length -gt 0 } | Select-Object -First 1)

    return [pscustomobject]@{
        Module = $RelativePath
        State = $state
        TimedOut = $run.TimedOut
        Aborted = [bool]($aborted -or $abortedPartial)
        AbortMessage = if (($aborted -or $abortedPartial) -and $firstLine.Count -gt 0) { $firstLine[0].Substring(0, [Math]::Min(200, $firstLine[0].Length)) } else { "" }
        ExitCode = $run.ExitCode
        Seconds = $run.Seconds
        GuardCommands = @($sourceLines -cmatch '^#guard\s').Count
        FailingGuards = $guards.Count
        FailingCases = @($guards | ForEach-Object { $_.Case } | Select-Object -Unique)
        Guards = @($guards)
        OtherErrors = @($others)
        Log = [System.IO.Path]::GetFileName($Log)
    }
}

function Get-Deadline {
    param([double]$BaselineSeconds)

    return [int][Math]::Max($MinimumTimeoutSeconds, [Math]::Ceiling($BaselineSeconds * $TimeoutFactor))
}

# Report the failed targets and Lean's first error at its original source location.
# Lean can locate an error at the doc comment before the declaration that failed.
function Get-BuildFailure {
    param([AllowEmptyString()][Parameter(Mandatory = $true)][string]$Output)

    $lines = $Output.Replace("`r`n", "`n").Split("`n")
    $failed = [System.Collections.Generic.List[string]]::new()
    $listed = $false
    foreach ($line in $lines) {
        if ($line.StartsWith("Some required targets logged failures", [System.StringComparison]::Ordinal)) { $listed = $true; continue }
        if ($listed) {
            if ($line.StartsWith("- ", [System.StringComparison]::Ordinal)) { $failed.Add($line.Substring(2).Trim()) } else { $listed = $false }
        }
    }

    $detail = ""
    foreach ($line in $lines) {
        $match = [regex]::Match($line, '^error: (?<file>.+?\.lean):(?<line>\d+):(?<column>\d+): ?(?<message>.*)$')
        if (-not $match.Success) { continue }
        $file = $match.Groups["file"].Value.Replace('\', '/')
        $detail = "${file}:$($match.Groups['line'].Value):$($match.Groups['column'].Value): $($match.Groups['message'].Value.Trim())"
        break
    }

    if (-not $detail) {
        $first = @($lines | Where-Object { $_.StartsWith("error", [System.StringComparison]::Ordinal) } | Select-Object -First 1)
        if ($first.Count -eq 0) { $first = @($lines | Where-Object { $_.Trim().Length -gt 0 } | Select-Object -Last 1) }
        $detail = if ($first.Count -gt 0) { $first[0].Trim() } else { "no output" }
    }

    if ($detail.Length -gt 300) { $detail = $detail.Substring(0, 300) + "..." }
    $modules = if ($failed.Count -gt 0) { ($failed -join ", ") + ": " } else { "" }
    return "$modules$detail"
}

# Build each unit's imports before starting any readers of the build products. A failed import
# build gives the unit its final outcome immediately, without elaborating it or reporting a guard.
function New-UnitRun {
    param(
        [Parameter(Mandatory = $true)]$Unit,
        [Parameter(Mandatory = $true)][string]$Candidate,
        [Parameter(Mandatory = $true)][string]$WorkspaceDirectory,
        [Parameter(Mandatory = $true)][string]$Diagnostics,
        $BaselineOutcome = $null
    )

    $importSeconds = 0.0
    $importLog = ""
    if (@($Unit.Targets).Count -gt 0) {
        $importLog = "$Candidate-$($Unit.LogName)-imports.log"
        $deadline = if ($null -eq $BaselineOutcome) { 0 } else { Get-Deadline -BaselineSeconds $BaselineOutcome.ImportSeconds }
        $build = Invoke-Lake -Arguments (@("build") + @($Unit.Targets)) -WorkingDirectory $WorkspaceDirectory `
            -Log (Join-Path $Diagnostics $importLog) -TimeoutSeconds $deadline
        $importSeconds = $build.Seconds
        if ($build.TimedOut -or $build.ExitCode -ne 0) {
            $sourceLines = [System.IO.File]::ReadAllText((Join-Path $WorkspaceDirectory $Unit.Path)).Replace("`r`n", "`n").Split("`n")
            $failure = [pscustomobject]@{
                Module = $Unit.Path
                State = if ($build.TimedOut) { "TimedOut" } else { "ImportsFailed" }
                TimedOut = $build.TimedOut
                Aborted = $false
                AbortMessage = ""
                ExitCode = $build.ExitCode
                Seconds = 0.0
                GuardCommands = @($sourceLines -cmatch '^#guard\s').Count
                FailingGuards = 0
                FailingCases = @()
                Guards = @()
                OtherErrors = @()
                Log = ""
                Corpus = $Unit.Name
                ImportSeconds = $importSeconds
                ImportLog = $importLog
                ImportFailure = if ($build.TimedOut) { "the build of its imports passed its deadline" } else {
                    Get-BuildFailure -Output $build.Output
                }
            }
            return [pscustomobject]@{ Failure = $failure }
        }
    }

    return [pscustomobject]@{
        Failure = $null
        Unit = $Unit
        ImportSeconds = $importSeconds
        ImportLog = $importLog
        # Lean stops a module at 100 errors by default. A mutant can fail more guards than that.
        Arguments = @("env", "lean", "-DmaxErrors=$maximumErrors", $Unit.Path)
        Log = Join-Path $Diagnostics "$Candidate-$($Unit.LogName).log"
        TimeoutSeconds = if ($null -eq $BaselineOutcome) { 0 } else { Get-Deadline -BaselineSeconds $BaselineOutcome.Seconds }
    }
}

# HostParent dominates a weekly run. Start its read-only elaboration first, then run the other
# corpora one at a time. Invoke-Lake owns each process's clock and log, even when we collect its
# result later. Read diagnostics in fixture order so labels, verdicts and reports stay deterministic.
function Invoke-Units {
    param(
        [AllowEmptyCollection()][object[]]$Units,
        [string]$Candidate,
        [string]$WorkspaceDirectory,
        [string]$Diagnostics,
        [object[]]$BaselineOutcomes,
        [switch]$Overlap
    )

    $prepared = @(foreach ($unit in $Units) {
        $before = if ($null -ne $BaselineOutcomes) { @($BaselineOutcomes | Where-Object { $_.Module -ceq $unit.Path })[0] }
        New-UnitRun -Unit $unit -Candidate $Candidate -WorkspaceDirectory $WorkspaceDirectory `
            -Diagnostics $Diagnostics -BaselineOutcome $before
    })
    $job = $null
    try {
        if ($Overlap) {
            $ready = @($prepared | Where-Object { $null -eq $_.Failure })
            $parent = $ready | Where-Object { $_.Unit.Name -ceq "HostParent" }
            if ($null -ne $parent -and $ready.Count -gt 1) {
                $job = Start-ThreadJob -ScriptBlock ${function:Invoke-Lake} `
                    -ArgumentList $parent.Arguments, $WorkspaceDirectory, $parent.Log, $parent.TimeoutSeconds
            }
        }

        foreach ($item in $prepared) {
            if ($null -ne $item.Failure) {
                $item.Failure
                continue
            }
            $run = if ($null -ne $job -and $item.Unit.Name -ceq "HostParent") {
                Receive-Job -Job $job -Wait -ErrorAction Stop
            }
            else {
                Invoke-Lake -Arguments $item.Arguments -WorkingDirectory $WorkspaceDirectory `
                    -Log $item.Log -TimeoutSeconds $item.TimeoutSeconds
            }
            $outcome = Read-ModuleOutcome -RelativePath $item.Unit.Path -WorkspaceDirectory $WorkspaceDirectory -Log $item.Log -Run $run
            $outcome | Add-Member -NotePropertyName Corpus -NotePropertyValue $item.Unit.Name
            $outcome | Add-Member -NotePropertyName ImportSeconds -NotePropertyValue $item.ImportSeconds
            $outcome | Add-Member -NotePropertyName ImportLog -NotePropertyValue $item.ImportLog
            $outcome | Add-Member -NotePropertyName ImportFailure -NotePropertyValue ""
            $outcome
        }
    }
    finally {
        if ($null -ne $job) {
            # Even on a foreground error, do not leave a reader in the scratch workspace.
            $job | Wait-Job | Remove-Job
        }
    }
}

# One mutant (or the baseline, with the unmodified model text) through the model build and the
# given corpora and controls.
function Invoke-Candidate {
    param(
        [Parameter(Mandatory = $true)][string]$Name,
        [Parameter(Mandatory = $true)][string]$ModelText,
        [Parameter(Mandatory = $true)][string]$WorkspaceDirectory,
        [Parameter(Mandatory = $true)][string]$Diagnostics,
        [Parameter(Mandatory = $true)][AllowEmptyCollection()][object[]]$CorpusUnits,
        [Parameter(Mandatory = $true)][AllowEmptyCollection()][object[]]$ControlUnits,
        $Baseline = $null
    )

    [System.IO.File]::WriteAllText((Join-Path $WorkspaceDirectory $modelPath), $ModelText, [System.Text.UTF8Encoding]::new($false))
    $buildDeadline = if ($null -eq $Baseline) { 0 } else { Get-Deadline -BaselineSeconds $Baseline.Build.Seconds }
    $buildLog = Join-Path $Diagnostics "$Name-build.log"
    $build = Invoke-Lake -Arguments @("build", $modelModule) -WorkingDirectory $WorkspaceDirectory -Log $buildLog -TimeoutSeconds $buildDeadline
    $result = [ordered]@{
        Name = $Name
        Build = [pscustomobject]@{ ExitCode = $build.ExitCode; TimedOut = $build.TimedOut; Seconds = $build.Seconds; Log = [System.IO.Path]::GetFileName($buildLog) }
        Corpora = @()
        Controls = @()
    }
    if ($build.TimedOut -or $build.ExitCode -ne 0) {
        return [pscustomobject]$result
    }

    $common = @{ Candidate = $Name; WorkspaceDirectory = $WorkspaceDirectory; Diagnostics = $Diagnostics }
    $priorCorpora = if ($null -ne $Baseline) { $Baseline.Corpora }
    $priorControls = if ($null -ne $Baseline) { $Baseline.Controls }
    $result.Corpora = @(Invoke-Units @common -Units $CorpusUnits -BaselineOutcomes $priorCorpora -Overlap:$OverlapCorpora)
    $result.Controls = @(Invoke-Units @common -Units $ControlUnits -BaselineOutcomes $priorControls)
    return [pscustomobject]$result
}

# The verdict of one mutant from its build and corpus outcomes (controls never decide it).
function Get-Verdict {
    param([Parameter(Mandatory = $true)]$Run)

    if ($Run.Build.TimedOut) { return "TimedOut" }
    if ($Run.Build.ExitCode -ne 0) { return "Invalid" }
    $states = @($Run.Corpora | ForEach-Object { $_.State })
    if ($states -contains "GuardsFailed") { return "Killed" }
    if ($states -contains "TimedOut") { return "TimedOut" }
    if ($states -contains "OtherErrors" -or $states -contains "Aborted" -or $states -contains "ImportsFailed") { return "Inconclusive" }
    return "Survived"
}

# Why a module's baseline outcome is not a clean run of at least one guard, or nothing.
function Get-OutcomeProblems {
    param([Parameter(Mandatory = $true)]$Outcome)

    $problems = @()
    if ($Outcome.GuardCommands -eq 0) {
        $problems += "no guard commands"
    }

    if ($Outcome.State -ceq "ImportsFailed") {
        $problems += "its imports do not build ($($Outcome.ImportFailure))"
    }
    elseif ($Outcome.State -cne "Clean") {
        $first = @($Outcome.OtherErrors | Select-Object -First 1)
        $example = if ($first.Count -gt 0) { "; first at line $($first[0].Line): $($first[0].Message)" } elseif ($Outcome.ImportFailure) { "; $($Outcome.ImportFailure)" } else { "" }
        $problems += "$($Outcome.State) ($($Outcome.FailingGuards) failing guards, $(@($Outcome.OtherErrors).Count) other errors, exit $($Outcome.ExitCode)$example)"
    }

    return $problems
}

Push-Location $repoRoot
try {
    # An inherited regeneration flag must never reach a child of this run.
    $regenerationFlags = @(Get-ChildItem Env: | Where-Object { $_.Name -like "KATLANG_REGENERATE_*" })
    foreach ($variable in $regenerationFlags) {
        Remove-Item -LiteralPath "Env:$($variable.Name)"
    }

    $catalogData = Import-PowerShellDataFile -LiteralPath $Catalog
    $all = @($catalogData.Mutants)
    $names = @($all | ForEach-Object { [string]$_.Name })
    if (@($names | Select-Object -Unique).Count -ne $names.Count) {
        throw "the catalog has duplicate mutant names"
    }

    foreach ($entry in $all) {
        if ([string]$entry.Name -cnotmatch '^[a-z0-9][a-z0-9-]*$' -or $entry.Name -ceq "baseline") {
            throw "the mutant name '$($entry.Name)' must be lower-case letters, digits and hyphens"
        }

        if (@("", "Killed", "Survives") -cnotcontains [string]$entry.Expect) {
            throw "mutant '$($entry.Name)': Expect must be Killed, Survives or empty"
        }
    }

    # The selection, and only the selection, is validated against the catalog. Named mutants take
    # precedence: with at least one name, exactly those run, an unknown name is an error, and the
    # groups (default or passed) take no part, so a scratch catalog without the default groups runs
    # its named entries. Without a name, every mutant of the groups runs, and an unknown group is
    # an error. `pwsh -File` passes `a,b` as ONE string, so a comma-separated value is split here.
    $requestedMutants = @($Mutants | ForEach-Object { $_ -split "," } | ForEach-Object { $_.Trim() } | Where-Object { $_ })
    if ($requestedMutants.Count -gt 0) {
        foreach ($name in $requestedMutants) {
            if ($names -cnotcontains $name) {
                throw "unknown mutant '$name' (catalog: $($names -join ', '))"
            }
        }

        $selected = @($all | Where-Object { $requestedMutants -ccontains [string]$_.Name })
    }
    else {
        $requestedGroups = @($Groups | ForEach-Object { $_ -split "," } | ForEach-Object { $_.Trim() } | Where-Object { $_ })
        $knownGroups = @($all | ForEach-Object { [string]$_.Group } | Select-Object -Unique)
        foreach ($group in $requestedGroups) {
            if ($knownGroups -cnotcontains $group) {
                throw "unknown group '$group' (catalog: $($knownGroups -join ', '))"
            }
        }

        $selected = @($all | Where-Object { $requestedGroups -ccontains [string]$_.Group })
        if ($selected.Count -eq 0) {
            throw "no mutant selected (groups: $($requestedGroups -join ', '))"
        }
    }

    $model = ConvertTo-Lf -Text ([System.IO.File]::ReadAllText((Join-Path $repoRoot "lean/$modelPath")))
    $prepared = [ordered]@{}
    foreach ($entry in $selected) {
        $prepared[[string]$entry.Name] = Get-MutatedModel -Model $model -Mutant $entry
    }

    # A `Witnesses` id must be a case of the witness module under the label a run gives its guards
    # (Get-GuardCases): an id that is misspelt, or whose comment line the labelling reads differently,
    # could never be reported as failing.
    $witnessSource = Join-Path $PSScriptRoot "LeanMutationWitnesses.lean"
    $witnessLines = (ConvertTo-Lf -Text ([System.IO.File]::ReadAllText($witnessSource))).Split("`n")
    $witnessLabels = @((Get-GuardCases -Lines $witnessLines).Values)
    $unknownWitnesses = [ordered]@{}
    foreach ($entry in $selected) {
        if ($entry.ContainsKey("Witnesses")) {
            $unknown = @(Get-MissingCaseIds -Required $entry.Witnesses -Observed $witnessLabels)
            if ($unknown.Count -gt 0) {
                $unknownWitnesses[[string]$entry.Name] = $unknown
            }
        }
    }

    # A `RequiredKillers` id must likewise be a case of a corpus of the working tree, under the same
    # labelling (a `(line N)` label names no case): otherwise the id could never be among the failing
    # cases, and only a finished run of the mutant would show it. A -CorpusRevision run does not
    # enforce `Expect`, so neither these ids, and skips the check; -CheckCatalog always makes it.
    $unknownKillers = [ordered]@{}
    $requiring = @($selected | Where-Object { $_.ContainsKey("RequiredKillers") })
    if ($requiring.Count -gt 0 -and ($CheckCatalog -or [string]::IsNullOrWhiteSpace($CorpusRevision))) {
        $corpusCases = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
        foreach ($corpus in $corpora) {
            $corpusLines = (ConvertTo-Lf -Text ([System.IO.File]::ReadAllText((Join-Path $repoRoot "lean/$($corpus.Path)")))).Split("`n")
            $corpusCases.UnionWith([string[]](Get-GuardCases -Lines $corpusLines).Values)
        }

        foreach ($entry in $requiring) {
            $unknown = @(Get-MissingCaseIds -Required $entry.RequiredKillers -Observed $corpusCases)
            if ($unknown.Count -gt 0) {
                $unknownKillers[[string]$entry.Name] = $unknown
            }
        }
    }

    if ($CheckCatalog) {
        $stale = 0
        foreach ($entry in $selected) {
            $mutation = $prepared[[string]$entry.Name]
            if ($null -ne $mutation.Problem) {
                $stale++
                Write-Host ("{0,-34} INVALID  {1}" -f $entry.Name, $mutation.Problem)
            }
            elseif ($unknownWitnesses.Contains([string]$entry.Name)) {
                $stale++
                Write-Host ("{0,-34} INVALID  Witnesses names no case of LeanMutationWitnesses.lean: {1}" -f $entry.Name, ($unknownWitnesses[[string]$entry.Name] -join ", "))
            }
            elseif ($unknownKillers.Contains([string]$entry.Name)) {
                $stale++
                Write-Host ("{0,-34} INVALID  RequiredKillers names no case of the corpora: {1}" -f $entry.Name, ($unknownKillers[[string]$entry.Name] -join ", "))
            }
            else {
                Write-Host ("{0,-34} ok       {1}  line {2}" -f $entry.Name, $entry.Group, ($mutation.Lines -join ", "))
            }
        }

        if ($stale -gt 0) {
            throw "$stale mutant(s) are stale: an anchor does not apply to lean/$modelPath, a Witnesses id is not a case of LeanMutationWitnesses.lean, or a RequiredKillers id is not a case of the corpora"
        }

        return
    }

    if ($unknownWitnesses.Count -gt 0) {
        throw "Witnesses that are not cases of LeanMutationWitnesses.lean: " +
            (@($unknownWitnesses.Keys | ForEach-Object { "$_ ($($unknownWitnesses[$_] -join ', '))" }) -join "; ")
    }

    if ($unknownKillers.Count -gt 0) {
        throw "RequiredKillers that are not cases of the corpora: " +
            (@($unknownKillers.Keys | ForEach-Object { "$_ ($($unknownKillers[$_] -join ', '))" }) -join "; ")
    }

    $controlSources = @($witnessSource)
    foreach ($control in @($ControlModules | ForEach-Object { $_ -split "," } | ForEach-Object { $_.Trim() } | Where-Object { $_ })) {
        $source = [System.IO.Path]::GetFullPath($control, $callerDirectory)
        if (-not (Test-Path -LiteralPath $source -PathType Leaf)) {
            throw "control module not found: $source"
        }

        if ([System.IO.Path]::GetFileName($source) -notmatch '^[A-Za-z0-9_]+\.lean$') {
            throw "a control module needs a plain Lean file name (letters, digits, underscore): $source"
        }

        if ([System.IO.Path]::GetFileName($source) -in @($controlSources | ForEach-Object { [System.IO.Path]::GetFileName($_) })) {
            throw "duplicate control module filename: $source"
        }
        $controlSources += $source
    }

    $corpusCommit = ""
    if (-not [string]::IsNullOrWhiteSpace($CorpusRevision)) {
        $corpusCommit = (Invoke-Git @("rev-parse", "--verify", "--quiet", "$CorpusRevision^{commit}")) -join ""
    }

    $workspaceDirectory = Resolve-Workspace
    $diagnostics = Initialize-Diagnostics
    $record = Join-Path $diagnostics "lean-model-mutants.log"
    $inputPaths = @($modelPath) + @($corpora | ForEach-Object { $_.Path }) + $workspaceConfiguration
    $snapshotBefore = Get-RepositorySnapshot
    $digestsBefore = Get-InputDigests -RelativePaths $inputPaths
    "lean-model mutants: head=$($snapshotBefore.Head) corpora=$(if ($corpusCommit) { $corpusCommit } else { 'working tree' }) mutants=$(@($selected | ForEach-Object { $_.Name }) -join ',') workspace=$workspaceDirectory timeout-factor=$TimeoutFactor minimum-timeout=$MinimumTimeoutSeconds overlap-corpora=$OverlapCorpora" |
        Set-Content -LiteralPath $record
    Write-Host "Lean-model mutant diagnostics: $diagnostics"
    Write-Host "Scratch workspace: $workspaceDirectory"

    # The fixture: copies of the configuration, of the corpora and of every local module a corpus or
    # a control imports, transitively. The configuration, the model's own imports and the controls'
    # imports are the working tree's; the corpora and their imports are the working tree's or the
    # commit's of -CorpusRevision. The model's copy is written per candidate. Only steps within this
    # run share the fixture's Lake cache.
    $fixtureFiles = [ordered]@{}
    foreach ($relative in $workspaceConfiguration) {
        Copy-Item -LiteralPath (Join-Path $repoRoot "lean/$relative") -Destination (Join-Path $workspaceDirectory $relative) -Force
    }

    Add-FixtureImports -File (Join-Path $repoRoot "lean/$modelPath") -Commit "" -WorkspaceDirectory $workspaceDirectory -Files $fixtureFiles `
        -Ordered ([System.Collections.Generic.List[string]]::new()) -Visited ([System.Collections.Generic.HashSet[string]]::new())
    $corpusUnits = @(foreach ($corpus in $corpora) {
        if (Add-FixtureFile -Relative $corpus.Path -Commit $corpusCommit -WorkspaceDirectory $workspaceDirectory -Files $fixtureFiles) {
            New-FixtureUnit -Name $corpus.Name -LogName $corpus.Name -Path $corpus.Path -Commit $corpusCommit `
                -WorkspaceDirectory $workspaceDirectory -Files $fixtureFiles
        }
        else {
            # Only a commit can lack a corpus: Get-InputDigests has read all four in the working tree.
            [pscustomobject]@{
                Name = $corpus.Name; LogName = $corpus.Name; Path = $corpus.Path; Imports = @(); Targets = @()
                Unavailable = "lean/$($corpus.Path) does not exist in that commit"
            }
        }
    })

    New-Item -ItemType Directory -Force -Path (Join-Path $workspaceDirectory "Controls") | Out-Null
    $controlUnits = @(foreach ($source in $controlSources) {
        $label = [System.IO.Path]::GetFileNameWithoutExtension($source)
        $relative = "Controls/$label.lean"
        Copy-Item -LiteralPath $source -Destination (Join-Path $workspaceDirectory $relative) -Force
        New-FixtureUnit -Name "control:$label" -LogName "control-$label" -Path $relative -Commit "" `
            -WorkspaceDirectory $workspaceDirectory -Files $fixtureFiles
    })

    # A fixture file copied from the working tree is an input of the run like the model and the
    # corpora: its digest at the copy is compared with the checkout's file when the run ends.
    foreach ($relative in @($fixtureFiles.Keys)) {
        if (-not $fixtureFiles[$relative].Origin -and -not $digestsBefore.Contains($relative)) {
            $digestsBefore[$relative] = $fixtureFiles[$relative].Digest
        }
    }

    $inputPaths = @($digestsBefore.Keys)
    $fixtureDigests = Get-InputDigests -Directory $workspaceDirectory -RelativePaths (@($workspaceConfiguration) + @($fixtureFiles.Keys) + @($controlUnits | ForEach-Object { $_.Path }))
    $fixtureDigests[$modelPath] = Get-TextDigest -Text $model
    $fixtureOrigins = [ordered]@{}
    foreach ($relative in @($fixtureFiles.Keys)) {
        $fixtureOrigins[$relative] = if ($fixtureFiles[$relative].Origin) { $fixtureFiles[$relative].Origin } else { "working tree" }
    }

    "fixture: " + ((@($corpusUnits) + @($controlUnits) | ForEach-Object {
        "$($_.Name)=" + $(if ($_.Unavailable) { "absent" } elseif (@($_.Imports).Count -gt 0) { @($_.Imports) -join "," } else { "(model only)" })
    }) -join " ") | Add-Content -LiteralPath $record

    $clock = [System.Diagnostics.Stopwatch]::StartNew()
    $baseline = Invoke-Candidate -Name "baseline" -ModelText $model -WorkspaceDirectory $workspaceDirectory `
        -Diagnostics $diagnostics -CorpusUnits @($corpusUnits | Where-Object { -not $_.Unavailable }) -ControlUnits $controlUnits
    $baselineSeconds = [Math]::Round($clock.Elapsed.TotalSeconds)

    # What stops the run before the first mutant is the candidate's own: the model, the working
    # tree's corpora and the controls. A corpus of -CorpusRevision that the current model cannot run
    # is a property of that revision, reported on its own and left out of the mutants' steps.
    $baselineProblems = @()
    $incompatible = [System.Collections.Generic.List[object]]::new()
    if ($baseline.Build.ExitCode -ne 0) {
        $baselineProblems += "the unmodified model did not build (exit $($baseline.Build.ExitCode))"
    }

    foreach ($unit in @($corpusUnits | Where-Object { $_.Unavailable })) {
        $incompatible.Add([pscustomobject]@{ Corpus = $unit.Name; Module = $unit.Path; State = "Absent"; Detail = $unit.Unavailable })
    }

    foreach ($outcome in @($baseline.Corpora)) {
        foreach ($problem in @(Get-OutcomeProblems -Outcome $outcome)) {
            # A crash or interrupted Lean process cannot establish revision incompatibility.
            if ($corpusCommit -and -not $outcome.Aborted -and -not $outcome.TimedOut) {
                $incompatible.Add([pscustomobject]@{ Corpus = $outcome.Corpus; Module = $outcome.Module; State = $outcome.State; Detail = $problem })
            }
            else {
                $baselineProblems += "$($outcome.Corpus): $problem"
            }
        }
    }

    foreach ($outcome in @($baseline.Controls)) {
        foreach ($problem in @(Get-OutcomeProblems -Outcome $outcome)) {
            $baselineProblems += "$($outcome.Corpus): $problem"
        }
    }

    $incompatibleNames = @($incompatible | ForEach-Object { $_.Corpus } | Select-Object -Unique)
    $measuredUnits = @($corpusUnits | Where-Object { $incompatibleNames -cnotcontains $_.Name })
    $baselineLine = "baseline: build=$($baseline.Build.Seconds)s " + ((@($baseline.Corpora) + @($baseline.Controls) | ForEach-Object {
        "$($_.Corpus)=$($_.State)/$($_.Seconds)s" + $(if ($_.ImportLog) { "+imports/$($_.ImportSeconds)s" } else { "" })
    }) -join " ") + " total=${baselineSeconds}s"
    $baselineLine | Add-Content -LiteralPath $record
    Write-Host $baselineLine
    foreach ($entry in $incompatible) {
        "corpus revision ${corpusCommit}: $($entry.Corpus) is incompatible with the current model: $($entry.Detail)" | Add-Content -LiteralPath $record
    }

    $results = [System.Collections.Generic.List[object]]::new()
    if ($baselineProblems.Count -eq 0 -and $measuredUnits.Count -gt 0) {
        foreach ($entry in $selected) {
            $name = [string]$entry.Name
            $mutation = $prepared[$name]
            $clock.Restart()
            $expect = [string]$entry.Expect
            $required = if ($entry.ContainsKey("RequiredKillers")) { @($entry.RequiredKillers) } else { @() }
            $gap = if ($entry.ContainsKey("Gap")) { [string]$entry.Gap } else { "" }
            if ($null -ne $mutation.Problem) {
                $summary = [pscustomobject]@{
                    Name = $name; Group = [string]$entry.Group; Verdict = "Invalid"; Reason = $mutation.Problem
                    Expect = $expect; Gap = $gap; ModelLines = @(); Seconds = 0; Build = $null; Corpora = @(); Controls = @()
                    KillingCases = @(); MissingRequiredKillers = $required; MeetsExpectation = $false
                }
            }
            else {
                $run = Invoke-Candidate -Name $name -ModelText $mutation.Text -WorkspaceDirectory $workspaceDirectory `
                    -Diagnostics $diagnostics -CorpusUnits $measuredUnits -ControlUnits $controlUnits -Baseline $baseline
                $verdict = Get-Verdict -Run $run
                $attributed = @($run.Corpora | Where-Object State -ceq "GuardsFailed")
                $killing = @($attributed | ForEach-Object { $corpus = $_.Corpus; $_.FailingCases | ForEach-Object { "${corpus}: $_" } })
                $caseIds = @($attributed | ForEach-Object { $_.FailingCases })
                $missing = @(Get-MissingCaseIds -Required $required -Observed $caseIds)
                $stopped = @($run.Corpora | Where-Object { $_.TimedOut } | ForEach-Object { $_.Corpus })
                $aborted = @($run.Corpora | Where-Object { $_.Aborted } | ForEach-Object { $_.Corpus })
                $partial = @()
                $otherErrors = @($run.Corpora | Where-Object State -ceq "OtherErrors" | ForEach-Object { $_.Corpus })
                $unbuilt = @($run.Corpora | Where-Object State -ceq "ImportsFailed" | ForEach-Object { "$($_.Corpus) ($($_.ImportFailure))" })
                if ($otherErrors.Count -gt 0) { $partial += "other elaboration errors: $($otherErrors -join ', ')" }
                if ($unbuilt.Count -gt 0) { $partial += "not elaborated, its imports do not build against the mutated model: $($unbuilt -join ', ')" }
                if ($stopped.Count -gt 0) { $partial += "stopped at its deadline: $($stopped -join ', ')" }
                if ($aborted.Count -gt 0) { $partial += "Lean aborted: $($aborted -join ', ')" }
                $reason = switch ($verdict) {
                    "Invalid" { "the mutated model does not build (exit $($run.Build.ExitCode))" }
                    "TimedOut" { if ($run.Build.TimedOut) { "the build exceeded its deadline" } else { $partial -join "; " } }
                    "Inconclusive" { if ($partial.Count -gt 0) { $partial -join "; " } else { "errors that are not guard failures" } }
                    "Killed" { if ($partial.Count -gt 0) { "partial guard list, " + ($partial -join "; ") } else { "" } }
                    default { "" }
                }
                if ($corpusCommit) { $expect = "" }
                $meets = switch ($expect) {
                    "Killed" { $verdict -ceq "Killed" -and $missing.Count -eq 0 }
                    "Survives" { $verdict -ceq "Survived" }
                    default { $verdict -ceq "Killed" -or $verdict -ceq "Survived" }
                }
                if ($entry.ContainsKey("Witnesses")) {
                    $witnessCases = @($run.Controls | Where-Object Corpus -ceq "control:LeanMutationWitnesses" | ForEach-Object { $_.FailingCases })
                    $absent = @(Get-MissingCaseIds -Required $entry.Witnesses -Observed $witnessCases)
                    if ($absent.Count -gt 0) {
                        $reason = "$reason missing control failures: $($absent -join ', ')".Trim()
                        $meets = $false
                    }
                }
                foreach ($control in $run.Controls) {
                    if ($control.TimedOut -or $control.Aborted -or $control.State -ceq "OtherErrors") {
                        $reason = "$reason incomplete control: $($control.Module) ($($control.State))".Trim()
                        $meets = $false
                    }
                }
                $summary = [pscustomobject]@{
                    Name = $name; Group = [string]$entry.Group; Verdict = $verdict; Reason = $reason
                    Expect = $expect; Gap = $gap; ModelLines = @($mutation.Lines); Seconds = [Math]::Round($clock.Elapsed.TotalSeconds)
                    Build = $run.Build; Corpora = @($run.Corpora); Controls = @($run.Controls)
                    KillingCases = $killing; MissingRequiredKillers = $missing; MeetsExpectation = [bool]$meets
                }
            }

            $results.Add($summary)
            $counts = (@($summary.Corpora) | ForEach-Object { "$($_.Corpus)=$($_.FailingGuards)" }) -join " "
            $line = "${name}: verdict=$($summary.Verdict) expect=$(if ($expect) { $expect } else { '-' }) meets=$($summary.MeetsExpectation) $counts elapsed=$($summary.Seconds)s $($summary.Reason)".TrimEnd()
            $line | Add-Content -LiteralPath $record
            Write-Host $line
        }
    }

    # Restore the unmodified model in the workspace, so a later manual build there starts from it.
    [System.IO.File]::WriteAllText((Join-Path $workspaceDirectory $modelPath), $model, [System.Text.UTF8Encoding]::new($false))

    $snapshotAfter = Get-RepositorySnapshot
    $digestsAfter = Get-InputDigests -RelativePaths $inputPaths
    $repositoryUnchanged = Test-SameSnapshot -Before $snapshotBefore -After $snapshotAfter
    $inputsUnchanged = @($inputPaths | Where-Object { $digestsBefore[$_] -cne $digestsAfter[$_] }).Count -eq 0
    "isolation: repository-unchanged=$repositoryUnchanged inputs-unchanged=$inputsUnchanged model-sha256=$($digestsAfter[$modelPath])" |
        Add-Content -LiteralPath $record

    $document = [ordered]@{
        head = $snapshotBefore.Head
        corpusCommit = $corpusCommit
        startedDirty = $snapshotBefore.Status.Length -ne 0
        workspace = $workspaceDirectory
        timeoutFactor = $TimeoutFactor
        minimumTimeoutSeconds = $MinimumTimeoutSeconds
        overlapCorpora = [bool]$OverlapCorpora
        inputs = $digestsBefore
        fixtureInputs = $fixtureDigests
        fixtureOrigins = $fixtureOrigins
        repositoryUnchanged = $repositoryUnchanged
        inputsUnchanged = $inputsUnchanged
        baseline = [ordered]@{ seconds = $baselineSeconds; problems = $baselineProblems; run = $baseline }
        incompatibleCorpora = @($incompatible)
        measuredCorpora = @($measuredUnits | ForEach-Object { $_.Name })
        mutants = @($results)
    }
    $document | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath (Join-Path $diagnostics "results.json") -Encoding utf8

    $table = @(
        "| Mutant | Group | Verdict | Expect | LanguageSpec | SemanticExplorer | SEM-2C | HostParent | Controls | Elapsed (s) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    $cell = {
        param($Outcomes, $Corpus)
        $found = @($Outcomes | Where-Object { $_.Corpus -ceq $Corpus })
        if ($found.Count -eq 0) { return "-" }
        $outcome = $found[0]
        switch ($outcome.State) {
            "Clean" { return "0" }
            "GuardsFailed" {
                $note = @()
                if (@($outcome.OtherErrors).Count -gt 0) { $note += "+$(@($outcome.OtherErrors).Count) other" }
                if ($outcome.TimedOut) { $note += "stopped at deadline" }
                if ($outcome.Aborted) { $note += "Lean aborted" }
                if ($note.Count -gt 0) { return "$($outcome.FailingGuards) ($($note -join ', '))" } else { return "$($outcome.FailingGuards)" }
            }
            default { return $outcome.State }
        }
    }
    $controlCell = {
        param($Outcomes)
        if (@($Outcomes).Count -eq 0) { return "-" }
        return (@($Outcomes | ForEach-Object { if ($_.State -ceq "Clean" -or $_.State -ceq "GuardsFailed") { "$($_.FailingGuards)" } else { $_.State } }) -join ", ")
    }
    $table += "| (baseline) | - | $(if ($baselineProblems.Count -eq 0) { 'Clean' } else { 'FAILED' }) | - | " +
        ((@($corpora | ForEach-Object { if ($incompatibleNames -ccontains $_.Name) { "Incompatible" } else { & $cell $baseline.Corpora $_.Name } })) -join " | ") +
        " | $(& $controlCell $baseline.Controls) | $baselineSeconds |"
    foreach ($summary in $results) {
        $table += "| $($summary.Name) | $($summary.Group) | $($summary.Verdict) | $(if ($summary.Expect) { $summary.Expect } else { '-' }) | " +
            ((@($corpora | ForEach-Object { & $cell $summary.Corpora $_.Name })) -join " | ") + " | $(& $controlCell $summary.Controls) | $($summary.Seconds) |"
    }

    $killers = @()
    foreach ($summary in $results) {
        if (@($summary.KillingCases).Count -gt 0) {
            $shown = @($summary.KillingCases | Select-Object -First 12)
            $more = @($summary.KillingCases).Count - $shown.Count
            $killers += "- ``$($summary.Name)``: " + ($shown -join "; ") + $(if ($more -gt 0) { "; and $more more (results.json)" } else { "" })
        }

        foreach ($outcome in @($summary.Corpora) + @($summary.Controls)) {
            if ($outcome.State -ceq "ImportsFailed") {
                $killers += "- ``$($summary.Name)`` ($($outcome.Corpus)): not elaborated, its imports do not build against the mutated model: $($outcome.ImportFailure)"
            }
        }

        foreach ($control in @($summary.Controls)) {
            if (@($control.FailingCases).Count -gt 0) {
                $killers += "- ``$($summary.Name)`` ($($control.Corpus)): " + (@($control.FailingCases) -join "; ")
            }
        }

        if ($summary.Verdict -ceq "Survived") {
            $killers += "- ``$($summary.Name)``: no corpus guard fails" + $(if ($summary.Gap) { " (tracked: $($summary.Gap))" } else { "" })
        }
    }

    $revision = @()
    if ($incompatible.Count -gt 0) {
        $revision = @("", "Corpora of $corpusCommit that the current model cannot run (a property of that revision: neither a baseline failure nor a mutant outcome; no mutant was measured against them):", "") +
            @($incompatible | ForEach-Object { "- $($_.Corpus) (``lean/$($_.Module)``): $($_.Detail)" })
    }

    $problems = @()
    if (-not $repositoryUnchanged) { $problems += "the run changed the repository" }
    if (-not $inputsUnchanged) { $problems += "the run changed a copied input under lean/" }
    foreach ($problem in $baselineProblems) { $problems += "baseline: $problem" }
    foreach ($entry in $incompatible) {
        $problems += "corpus revision ${corpusCommit}: $($entry.Corpus) is incompatible with the current model: $($entry.Detail)"
    }
    foreach ($summary in $results) {
        if (-not $summary.MeetsExpectation) {
            $detail = if (@($summary.MissingRequiredKillers).Count -gt 0 -and $summary.Verdict -ceq "Killed") {
                "killed, but not by $($summary.MissingRequiredKillers -join ', ')"
            }
            elseif ($summary.Expect) { "$($summary.Verdict), expected $($summary.Expect)" }
            else { "$($summary.Verdict): $($summary.Reason)" }
            $problems += "$($summary.Name): $detail $($summary.Reason)".TrimEnd()
        }
    }

    # The summary ends with what fails the run, so summary.md and the job summary of a workflow run
    # (lean-mutation-weekly.yml) name a failed baseline or an unexpected verdict without the console.
    $conclusion = if ($problems.Count -gt 0) {
        @("", "Did not complete as expected:", "") + @($problems | ForEach-Object { "- $_" })
    }
    else {
        @("", "Completed as expected.")
    }
    $summaryText = @("# Lean-model mutants at $($snapshotBefore.Head)$(if ($corpusCommit) { " (corpora of $corpusCommit)" } else { '' })", "") + $table + $revision +
        @("", "Failing cases and survivors:", "") + $killers +
        @("", "Repository unchanged: $repositoryUnchanged. Inputs unchanged: $inputsUnchanged.") + $conclusion
    $summaryText | Set-Content -LiteralPath (Join-Path $diagnostics "summary.md") -Encoding utf8
    if ($env:GITHUB_STEP_SUMMARY) {
        $summaryText | Add-Content -LiteralPath $env:GITHUB_STEP_SUMMARY -Encoding utf8
    }

    Get-Content -LiteralPath $record | Out-Host
    if ($problems.Count -gt 0) {
        throw "the Lean-model mutant campaign did not complete as expected: $($problems -join '; ') (diagnostics: $diagnostics)"
    }
}
finally {
    foreach ($variable in $regenerationFlags) {
        [Environment]::SetEnvironmentVariable($variable.Name, $variable.Value)
    }
    Pop-Location
}

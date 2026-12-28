#requires -Version 7.4
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$ToolDir,
    [ValidateSet('All','Binder','Read','Adjacency','Closer','Callback','Exposure','HostBoolean')][string]$Control = 'All'
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/Pins.ps1"
$rust = Split-Path -Parent $PSScriptRoot
$ToolDir = (Resolve-Path -LiteralPath $ToolDir).Path

# Rebuild the dependency closure, including all intermediate specifications.
function Add-ProofImports {
    param([string]$Source, [Collections.Generic.List[string]]$Ordered)
    foreach ($line in Get-Content -LiteralPath $Source) {
        if ($line -cmatch '^import ((?:Proofs|Relations|Generated)\.[\w.]+)$') {
            $module = $Matches[1].Replace('.', '/')
            if (!$Ordered.Contains($module)) {
                Add-ProofImports "$module.lean" $Ordered
                $Ordered.Add($module)
            }
        }
    }
}

function Invoke-NegativeControl {
    param([string]$Kind, [string[]]$Dependencies)

    $scratch = [IO.Directory]::CreateTempSubdirectory('katlang-mutant-').FullName
    Write-Output "Disposable $Kind workspace $scratch"
    foreach ($path in 'Cargo.toml','Cargo.lock','clippy.toml','katlang-kernel','katlang','katlang-cli') {
        Copy-Item -LiteralPath (Join-Path $rust $path) -Destination $scratch -Recurse
    }
    $scripts = New-Item -ItemType Directory -Path (Join-Path $scratch 'scripts')
    foreach ($path in 'Check-Workspace.ps1','Pins.ps1','Extract.ps1','KernelFunctions.txt') {
        Copy-Item -LiteralPath (Join-Path $PSScriptRoot $path) -Destination $scripts
    }
    $proofs = New-Item -ItemType Directory -Path (Join-Path $scratch 'proofs')
    foreach ($path in 'lean-toolchain','Relations','Proofs') {
        Copy-Item -LiteralPath (Join-Path $rust 'proofs' $path) -Destination $proofs -Recurse
    }

    if ($Kind -eq 'Binder') {
        $src = 'katlang-kernel/src/binder.rs'
        $old = 'supplied.0 >= self.fixed'
        $new = 'supplied.0 > self.fixed'
        $claim = 'Proofs/Count.lean'
        $theorem = 'accepts_eq'
        $next = 'signature_gate'
    } elseif ($Kind -eq 'Read') {
        $src = 'katlang-kernel/src/evaluation.rs'
        $old = 'supply.get(index)'
        $new = 'supply.get(if index == 1 { 0 } else { index })'
        $claim = 'Proofs/Binding.lean'
        $theorem = 'supply_binding'
        $next = $null
    } elseif ($Kind -eq 'Adjacency') {
        $src = 'katlang-kernel/src/lexer.rs'
        $old = 'left.span.end.0 == right.span.start.0'
        $new = 'left.line.0 == right.line.0 && left.column.0.saturating_add(left.span.end.0.saturating_sub(left.span.start.0)) == right.column.0'
        $claim = 'Proofs/Coordinates.lean'
        $theorem = 'adjacency'
        $next = 'half_open'
        $witness = 'physical_lines_and_separators'
        $signal = 'CR must separate minus from its operand'
        $changed = 0
    } elseif ($Kind -eq 'HostBoolean') {
        $src = 'katlang-kernel/src/host.rs'
        $old = 'Expr::Boolean(b) => Term::Boolean(b),'
        $new = 'Expr::Boolean(_) => Term::Boolean(true),'
        $claim = 'Proofs/M4/BooleanInput.lean'
        $theorem = 'boolean_input'
        $next = $null
        $witness = 'boolean_outputs_preserve_the_callers_bits'
        $signal = 'distinct boolean outputs were admitted'
    } elseif ($Kind -eq 'Callback') {
        $src = 'katlang-kernel/src/signature/roles.rs'
        $old = 'Slots::Callback => known && index != 1,'
        $new = 'Slots::Callback => known && index != 2,'
        $claim = 'Proofs/M4/Consumers.lean'
        $theorem = 'callback'
        $next = 'use_name'
        $witness = 'callback_is_not_a_value_dependency'
        $signal = 'callback must not infer x'
    } elseif ($Kind -eq 'Exposure') {
        $src = 'katlang-kernel/src/exposure/collect.rs'
        $old = 'matches!(route, Route::Extension(_))'
        $new = 'matches!(route, Route::Extension(_) | Route::Intrinsic(_, _))'
        $claim = 'Proofs/M4/Consumers.lean'
        $theorem = 'use_name'
        $next = $null
        $witness = 'intrinsic_miss_does_not_read_the_fallback'
        $signal = 'unreachable fallback charged a parameter'
    } else {
        $src = 'katlang-kernel/src/recovery.rs'
        $old = 'closer(current.kind) && !self.owns(current.kind)'
        $new = 'closer(current.kind) && self.owns(current.kind)'
        $claim = 'Proofs/Close.lean'
        $theorem = 'expect'
        $next = 'owed_wrong'
        $witness = 'owed_closer_is_still_available_to_its_parent'
        $signal = "the list must leave the call's closing parenthesis, root declarations 1"
        $changed = 3
    }

    $modified = Join-Path $scratch $src
    $original = [IO.File]::ReadAllText($modified)
    if ([regex]::Matches($original, [regex]::Escape($old)).Count -ne 1) { throw 'Mutation point changed' }
    [IO.File]::WriteAllText($modified, $original.Replace($old, $new))
    Write-Output "Mutating $src ($old to $new)"
    & "$scratch/scripts/Extract.ps1" -ToolDir $ToolDir -Regenerate
    $generated = 'proofs/Generated/KatlangKernel.lean'
    if ((Get-FileHash (Join-Path $scratch $generated)).Hash -eq (Get-FileHash (Join-Path $rust $generated)).Hash) {
        throw 'Mutation failed to change the extracted model'
    }

    Push-Location $scratch
    try {
        $env:CARGO_TARGET_DIR = Join-Path $scratch 'target'
        if ($Kind -eq 'Binder') {
            $output = rustup run $Stable cargo test --locked -p katlang-kernel --test binder collecting_minimum_arity -- --exact 2>&1 | Out-String
            $code = $LASTEXITCODE
            Write-Output "Mutant witness exit $code"
            Write-Output $output
            if ($code -ne 101 -or $output -notmatch 'expected acceptance of 2 cells' -or
                $output -notmatch '0 passed; 1 failed') { throw 'Expected the two-cell witness to fail' }
        } elseif ($Kind -in 'Adjacency','Closer') {
            $output = rustup run $Stable cargo test --locked -p katlang-kernel --test parsing $witness -- --exact 2>&1 | Out-String
            $code = $LASTEXITCODE
            Write-Output "Mutant witness exit $code"
            Write-Output $output
            if ($code -ne 101 -or !$output.Contains($signal) -or
                $output -notmatch "left: $changed\s+right: 1\b" -or $output -notmatch '0 passed; 1 failed') {
                throw "Expected $witness to report $changed errors instead of one"
            }
        } elseif ($Kind -eq 'HostBoolean') {
            $tests = 'katlang/tests/host.rs'
            if ((Get-FileHash $tests).Hash -ne (Get-FileHash (Join-Path $rust $tests)).Hash) {
                throw 'Host input observation changed'
            }
            $output = rustup run $Stable cargo test --locked -p katlang --test host -- --exact $witness 2>&1 | Out-String
            $code = $LASTEXITCODE
            Write-Output "Mutant witness exit $code"
            Write-Output $output
            if ($code -ne 101 -or !$output.Contains($signal) -or $output -notmatch '0 passed; 1 failed') {
                throw 'Expected the changed host to admit two conflicting output rows'
            }
        } elseif ($Kind -in 'Callback','Exposure') {
            $tests = 'katlang-kernel/tests/consumers.rs'
            if ((Get-FileHash $tests).Hash -ne (Get-FileHash (Join-Path $rust $tests)).Hash) {
                throw 'Native control observation changed'
            }
            $output = rustup run $Stable cargo test --locked -p katlang-kernel --test consumers -- --exact $witness 2>&1 | Out-String
            $code = $LASTEXITCODE
            Write-Output "Mutant witness exit $code"
            Write-Output $output
            if ($code -ne 101 -or !$output.Contains($signal) -or
                $output -notmatch 'left: 1\s+right: 0\b' -or
                $output -notmatch '0 passed; 1 failed') {
                throw "Expected $witness to report one extra parameter or error"
            }
        } else {
            $binder = 'katlang-kernel/src/binder.rs'
            $hash = (Get-FileHash -LiteralPath $binder).Hash
            if ($hash -ne (Get-FileHash (Join-Path $rust $binder)).Hash) { throw 'Binder changed' }
            Write-Output "Intact binder SHA-256 $hash"
            rustup run $Stable cargo build --locked -p katlang-cli
            if ($LASTEXITCODE) { throw 'The read mutant failed to build' }
            $exe = Join-Path $env:CARGO_TARGET_DIR 'debug/katlang.exe'
            foreach ($values in 'true,false','false,true') {
                $first, $second = $values.Split(',')
                $line = "R(*m,s,t)=t`nR($values)"
                $observed = & $exe eval $line 2>&1
                $code = $LASTEXITCODE
                Write-Output "$exe eval $line (exit $code, expected $second, observed $observed)"
                if ($code -or @($observed).Count -ne 1 -or $observed -cne $first) {
                    throw 'The mutant must substitute the first suffix for the second'
                }
            }
        }
        Set-Location $proofs
        # The proof root is empty of oleans. Only its just-compiled imports
        # and the pinned dependency packages can satisfy this search path.
        $env:LEAN_PATH = (@($proofs.FullName) + $Dependencies) -join [IO.Path]::PathSeparator
        $modules = [Collections.Generic.List[string]]::new()
        Add-ProofImports $claim $modules
        if (!$modules.Contains('Generated/KatlangKernel')) { throw 'Expected an extracted decision' }
        foreach ($module in $modules) {
            Write-Output "Compiling $module"
            lean -DwarningAsError=true -o "$module.olean" "$module.lean"
            if ($LASTEXITCODE) { throw "Mutation did not reach the semantic check ($module)" }
        }
        $hash = (Get-FileHash $claim).Hash
        if ($hash -ne (Get-FileHash (Join-Path $rust 'proofs' $claim)).Hash) { throw "Changed $claim" }
        Write-Output "Unchanged $claim SHA-256 $hash"
        $start = (Select-String -Path $claim -Pattern "^theorem $theorem ").LineNumber
        $end = if ($next) { (Select-String -Path $claim -Pattern "^theorem $next ").LineNumber }
               else { (Get-Content $claim).Count + 1 }
        $output = lean -DwarningAsError=true $claim 2>&1 | Out-String
        $code = $LASTEXITCODE
        Write-Output "Mutant $theorem Lean exit $code"
        Write-Output $output
        $file = [regex]::Escape((Split-Path -Leaf $claim))
        $errors = [regex]::Matches($output, "$file`:(\d+):\d+: error: (.+)")
        if ($code -ne 1 -or !$errors.Count -or [int]$errors[0].Groups[1].Value -lt $start -or
            [int]$errors[0].Groups[1].Value -ge $end -or $errors[0].Groups[2].Value.Trim() -ne 'unsolved goals') {
            throw "Expected a disagreement at $theorem"
        }
        if ($Kind -eq 'Binder') {
            if ($errors.Count -ne 1 -or $output -notmatch '⊢ needMinimumSuppliedSlots ps < ↑n ↔ needMinimumSuppliedSlots ps ≤ ↑n') {
                throw 'Expected a disagreement at equality in accepts_eq'
            }
        } elseif ($Kind -eq 'Adjacency') {
            if ($errors.Count -ne 1 -or !$output.Contains('left.column') -or !$output.Contains('right.column') -or
                !$output.Contains('left.span.end') -or !$output.Contains('right.span.start')) {
                throw 'Expected a disagreement about offset vs column equality'
            }
        } elseif ($Kind -eq 'Closer') {
            # simp reduces the two incompatible constructors to False.
            # Both sides of the inverted ownership condition must survive.
            if ($errors.Count -ne 1 -or !$output.Contains('¬t.kind = expected w') -or
                !$output.Contains('t.kind = Kind.RParen ∨ t.kind = Kind.RBracket ∨ t.kind = Kind.RBrace') -or
                !$output.Contains('t.kind ∈ List.map expected stack') -or
                !$output.Contains('t.kind ∉ List.map expected stack') -or
                [regex]::Matches($output,'⊢ False').Count -ne 2) {
                throw 'Expected a disagreement about consuming an owed closer'
            }
        } elseif ($Kind -eq 'HostBoolean') {
            if ($errors.Count -ne 1 -or !$output.Contains('case false') -or
                $output -notmatch '⊢ (False|[^\r\n]*Boolean true[^\r\n]*Boolean false[^\r\n]*)') {
                throw 'Expected the false input to be stored as true'
            }
        } elseif ($Kind -eq 'Callback') {
            if ($errors.Count -ne 1 -or $output -notmatch '(?s)⊢[^\r\n]*pos[^\r\n]*\b2\b[^\r\n]*\b1\b') {
                throw 'Expected the disagreement between callback positions 2 and 1'
            }
        } elseif ($Kind -eq 'Exposure') {
            if ($errors.Count -ne 1 -or !$output.Contains('case Intrinsic') -or
                [regex]::Matches($output,'⊢ False').Count -ne 1) {
                throw 'Expected an intrinsic miss to charge an unreachable fallback'
            }
        # The changed index also prevents the existing bound lemma from
        # firing. With warnings denied this produces a second diagnostic.
        } elseif ($errors.Count -ne 2 -or $errors[1].Groups[1].Value -ne $errors[0].Groups[1].Value -or
            $errors[1].Groups[2].Value.Trim() -ne 'This simp argument is unused:' -or
            !$output.Contains('List.getElem?_eq_getElem hj') -or !$output.Contains('case Parameter.Cell.refine_1') -or
            !$output.Contains('if j = 1#usize then Result.ok 0#usize else Result.ok j') -or
            !$output.Contains('evaluation.Selection.One (↑cells)[↑j]')) {
            throw 'Expected a disagreement about the cell selected by supply_binding'
        }
        Write-Output "Rejected $Kind mutation at $theorem"
    } finally {
        Pop-Location
    }
}

$previousEnv = foreach ($key in 'CI','MATHLIB_NO_CACHE_ON_UPDATE','LEAN_PATH','CARGO_TARGET_DIR') {
    [pscustomobject]@{ Key = $key; Value = [Environment]::GetEnvironmentVariable($key) }
}
Push-Location (Join-Path $rust 'proofs')
try {
    $env:CI = 'true'
    $env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
    $path = lake env pwsh -NoProfile -Command '[Console]::Write($env:LEAN_PATH)'
    if ($LASTEXITCODE) { throw 'Cannot locate built Lean dependencies' }
    $packages = (Resolve-Path -LiteralPath '.lake/packages').Path
    $deps = @($path -split ';' | Where-Object { $_ } |
        ForEach-Object { [IO.Path]::GetFullPath($_) } |
        Where-Object { $_.StartsWith("$packages\", [StringComparison]::OrdinalIgnoreCase) })
    if (!$deps) { throw 'No Git dependency paths found' }
    foreach ($kind in 'Binder','Read','Adjacency','Closer','Callback','Exposure','HostBoolean') {
        if ($Control -in 'All',$kind) { Invoke-NegativeControl $kind $deps }
    }
} finally {
    foreach ($entry in $previousEnv) {
        [Environment]::SetEnvironmentVariable($entry.Key, $entry.Value)
    }
    Pop-Location
}

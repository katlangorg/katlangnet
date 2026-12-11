#!/usr/bin/env bash
# Supply-visit study (8 December 2026, README.md here): rebuilds every trace from a repository checkout. Nothing in the
# repository changes. The tracked .NET sources and lean/KatLang.lean at HEAD are exported to an empty scratch directory
# and instrumented there (patch.pl, patch-lean.pl). The C# phase builds the scratch test project and runs
# SupplyVisitProbeTests, whose assertions check the C# decisions. The Lean phase runs the generated driver against the
# repository's own build of the KatLang target, which must be up to date, then against the instrumented scratch build;
# the two outputs must be identical, and the trace must show the expected Lean decisions.
#   bash docs/design/experiments/alias-scope-identity/supply-visit/reproduce.sh . [empty scratch directory]
# Needs bash, git, tar, perl, the project's .NET SDK and the Lean toolchain of lean/lean-toolchain (lake on PATH).
set -euo pipefail

repo=$(cd "${1:?usage: reproduce.sh <repository> [scratch]}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
scratch=${2:-$(mktemp -d "${TMPDIR:-/tmp}/katlang-supply-visit-XXXXXX")}
mkdir -p "$scratch"
scratch=$(cd "$scratch" && pwd)
if [ -n "$(ls -A "$scratch")" ]; then
    echo "Choose an empty scratch directory: $scratch" >&2
    exit 2
fi
# Windows programs (dotnet, lean) need native paths under Git Bash.
native() { if command -v cygpath > /dev/null 2>&1; then cygpath -w "$1"; else printf '%s\n' "$1"; fi; }
fail() { echo "FAILED: $*" >&2; exit 1; }
echo "Scratch tree and logs in $scratch"

tree="$scratch/tree"
out="$scratch/out"
mkdir -p "$tree" "$out"
git -C "$repo" rev-parse HEAD > "$scratch/BASE_COMMIT.txt"
git -C "$repo" archive HEAD dotnet conformance global.json KatLangVersion.props KatLang.ebnf .editorconfig \
    lean/KatLang.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json | tar -x -C "$tree"
perl "$here/patch.pl" "$tree"
perl "$here/patch-lean.pl" "$tree/lean/KatLang.lean"
cp "$here/SupplyVisitProbe.cs" "$tree/dotnet/src/KatLang/"
cp "$here/SupplyVisitProbeTests.cs" "$tree/dotnet/tests/KatLang.Tests/"

# --- C# ---------------------------------------------------------------------------------------------------------------
# This process only: no inherited regeneration flag reaches the scratch build or test run.
for flag in $(env | grep -io '^KATLANG_REGENERATE_[A-Za-z0-9_]*' || true); do unset "$flag"; done
# Bash has no automatic PSHOME. A caller can export its PowerShell directory or KATLANG_PWSH.
if [[ -z ${KATLANG_PWSH:-} && -n ${PSHOME:-} ]]; then
    for executable in "$PSHOME/pwsh.exe" "$PSHOME/pwsh"; do
        if [[ -f $executable && -x $executable ]]; then
            export KATLANG_PWSH="$(native "$executable")"
            break
        fi
    done
fi
project=$(native "$tree/dotnet/tests/KatLang.Tests/KatLang.Tests.csproj")
dotnet build "$project" -c Debug -nologo -v q > "$scratch/build.log" 2>&1 || { tail -30 "$scratch/build.log"; fail "C# build"; }
SUPPLY_VISIT_OUT=$(native "$out") dotnet test "$project" --no-build -c Debug -nologo \
    --filter "FullyQualifiedName~KatLang.Tests.SupplyVisitProbeTests" > "$scratch/test.log" 2>&1 \
    || { tail -40 "$scratch/test.log"; fail "C# probe (see test.log)"; }
# A filter that matches nothing also exits 0: require both tests and their output.
grep -q "Passed:     2," "$scratch/test.log" || fail "the two probe tests did not both run (test.log)"
for name in trace.txt summary.tsv family.tsv SupplyVisitDriver.lean; do
    [ -s "$out/$name" ] || fail "no $name"
done
echo "C#: SupplyVisitProbeTests passed (trace.txt, summary.tsv, family.tsv)"

# --- Lean -------------------------------------------------------------------------------------------------------------
(cd "$repo/lean" && lake build --no-build KatLang > "$scratch/lean-build-check.log" 2>&1) \
    || fail "build the repository's KatLang Lean target first (cd lean; lake build KatLang)"
(cd "$repo/lean" && lake env lean --run "$(native "$out/SupplyVisitDriver.lean")" \
    > "$out/lean-out-repository.tsv" 2> "$out/lean-repository.log") || { tail -20 "$out/lean-repository.log"; fail "driver on the repository build"; }
(cd "$tree/lean" && lake build KatLang > "$scratch/lean-build.log" 2>&1) || { tail -20 "$scratch/lean-build.log"; fail "instrumented Lean build"; }
cp "$out/SupplyVisitDriver.lean" "$tree/lean/SupplyVisitDriver.lean"
(cd "$tree/lean" && lake env lean --run SupplyVisitDriver.lean > "$out/lean-out.tsv" 2> "$out/lean-trace.log") \
    || { tail -20 "$out/lean-trace.log"; fail "driver on the instrumented build"; }
cmp -s "$out/lean-out.tsv" "$out/lean-out-repository.tsv" || fail "the instrumented and repository Lean outputs differ"
[ "$(wc -l < "$out/lean-out.tsv")" -eq 20 ] || fail "expected 20 Lean program outcomes"

# Per program and route: chase visits (V), first VALUE demands of supplied expression cells (F) and the outcome.
awk -F'\t' '
    $2 == "RUN" { run = $3 "\t" $4; order[++n] = run; v[run] = 0; f[run] = 0; s[run] = "" }
    $2 == "V" {
        if ($3 != "A" || $4 != "ref->L" || $5 != "first=1") exit 1
        v[run]++
    }
    $2 == "F" { f[run]++ }
    $2 == "S" && $3 == "A.D" { s[run] = "A.D" }
    END { for (i = 1; i <= n; i++) printf "%s\tV=%d\tF=%d\tsuppliesA.D=%s\n", order[i], v[order[i]], f[order[i]], (s[order[i]] == "" ? "no" : "yes") }
' "$out/lean-trace.log" > "$out/lean-decisions.tsv" || fail "Lean trace contained an unexpected alias visit"
[ "$(wc -l < "$out/lean-decisions.tsv")" -eq 40 ] || fail "expected 20 programs on two Lean routes"
awk -F'\t' '{ print $1 "\tplain"; print $1 "\tcounted" }' "$out/lean-out.tsv" | sort > "$out/lean-expected-runs.tsv"
cut -f1,2 "$out/lean-decisions.tsv" | sort > "$out/lean-actual-runs.tsv"
cmp -s "$out/lean-expected-runs.tsv" "$out/lean-actual-runs.tsv" || fail "each Lean case must trace each public route once"
while IFS=$'\t' read -r id route visits demands supplied; do
    case "$id" in
        cf-demanded/*|control/*) want="V=1	F=1" ;;
        *) want="V=0	F=0" ;;
    esac
    [ "$visits	$demands" = "$want" ] || fail "Lean $id $route: $visits $demands (expected $want)"
    case "$id" in control/*) ;; *) [ "$supplied" = "suppliesA.D=yes" ] || fail "Lean $id $route: no supplied A.D cell" ;; esac
done < "$out/lean-decisions.tsv"
while IFS=$'\t' read -r id cells needs publications ticks outcome; do
    case "$id" in
        cf-demanded/*) want="err localOnlyProperty"; pub='pub=[]/[]' ;;
        control/*) want="ok raw=3 n=1"; pub='pub=[]/[]' ;;
        *) want="ok raw=0 n=1"; pub='pub=[X]/[X]' ;;
    esac
    [ "$cells" = "cells=0/0" ] && [ "$outcome" = "$want" ] || fail "Lean $id: $cells $outcome (expected cells=0/0 $want)"
    [ "$publications" = "$pub" ] && [ "$ticks" = "ticks=0/0" ] || fail "Lean $id: $publications $ticks (expected $pub ticks=0/0)"
done < "$out/lean-out.tsv"
echo "Lean: outputs identical on both builds; decisions in lean-decisions.tsv"
echo "PASSED. Logs and outputs in $scratch"

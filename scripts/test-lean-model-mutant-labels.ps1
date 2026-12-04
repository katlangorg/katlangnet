# Focused, build-free regression for the mutation runner. Load the production functions through
# the catalog check, which also verifies the committed RequiredKillers against all four corpora.
. "$PSScriptRoot/run-lean-model-mutants.ps1" -CheckCatalog -Groups hunt-gaps,extension,hunt-controls,parent-lookup,lexical-order,body-admission

# These are the header and guard layouts emitted by the corpus generators. The evidence guard
# refers back to the first program after a second program has been defined.
$fixture = @'
-- Known divergences in the following group.
-- HP-25a [KNOWN DIVERGENCE]: held plan
-- Reason: two implementations observe different results
-- C# observes a value.
def hp_25a := 0
#guard hp_25a == 0
-- root__l12: [1, 2]
def other := 1
#guard other == 1
-- sem2b/v2/sys/meta/0 [alpha-rename]
def renamed := 2
#guard renamed == 2
-- R-1
#guard hp_25a == 0 -- other
-- Evidence: a later check on the earlier program
-- the note continues here.
#guard ("other", hp_25a) ==
  ("other", 0)
-- exporter-example
#guard true

#guard true
'@ -split '\r?\n'
$labels = Get-GuardCases -Lines $fixture
$observations = @($labels.Keys | Sort-Object | ForEach-Object { $labels[$_] })
$expected = @('HP-25a', 'root__l12', 'sem2b/v2/sys/meta/0 [alpha-rename]', 'HP-25a', 'HP-25a',
    'exporter-example', "(line $($fixture.Count))")
if (($observations -join "`n") -cne ($expected -join "`n")) {
    throw "Unexpected guard labels in source order: $($observations -join ', ')"
}

# For this failing subset the second program exists in the corpus but did not kill the mutant.
$failing = @($observations[3], $observations[4], $observations[6])
$absent = @('root__l12', 'hp-25a', 'C#', 'the', 'R-1', 'Reason', 'Evidence', $observations[6])
$missing = @(Get-MissingCaseIds -Required (@('HP-25a') + $absent) -Observed $failing)
if (($missing -join "`n") -cne ($absent -join "`n")) {
    throw "Unexpected missing RequiredKillers: $($missing -join ', ')"
}
Write-Host "Guard labels and positive/negative RequiredKillers checks passed."

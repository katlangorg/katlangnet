"""Alias scope identity experiment: tables, checks and the verdict line.

Usage: python -I summarize.py <out-directory>

Reads csharp.tsv (the C# census), lean-cases.tsv (the driver manifest) and lean-out.tsv (the Lean driver's output).
Exits 1 when a check fails. The witness rows and the proxy's host-graph control (HP-14q) are checked against their
expected values. Every other row must show no proxy flip, no replay mismatch, no proxy refinement and no premise
violation. Every driver case must record the same cell count in both Lean routes and in every C# run. A reviewed
divergence is checked against the corpus's exact outcome for each engine.
"""
from collections import Counter, OrderedDict
from pathlib import Path
import csv
import sys

out = Path(sys.argv[1])


def read(name):
    with open(out / name, encoding='utf-8', newline='') as handle:
        return list(csv.DictReader(handle, delimiter='\t', quoting=csv.QUOTE_NONE))


rows = read('csharp.tsv')
failures = []
lean_rows = {}
with open(out / 'lean-out.tsv', encoding='utf-8') as handle:
    for line in handle:
        line = line.rstrip('\n')
        if line:
            case_id, plain, counted, observation = line.split('\t', 3)
            if case_id in lean_rows:
                failures.append(f'duplicate Lean result: {case_id}')
            lean_rows[case_id] = (int(plain), int(counted), observation)
manifest = read('lean-cases.tsv')

INT_FIELDS = ['runs', 'visits', 'cycles', 'visitMerges', 'visitPotentialFlips', 'cellEvents', 'viewCellEvents', 'cellHits',
              'cellsEstablished', 'minRunCells', 'maxRunCells', 'cellFlipsToHit', 'cellReplayMismatches', 'proxyRefinements',
              'premiseViolations', 'hostLevels', 'maxDepth', 'visitReplayMismatches', 'literalAliases', 'sharedLiteralAliases']
for row in rows:
    for field in INT_FIELDS:
        row[field] = int(row[field])

# This snapshot supports the dated coverage report. Losing a corpus or a driver row invalidates it.
expected_counts = {'witness': 3, 'host-parent': 266, 'host-built': 2, 'module': 12, 'consulted-level': 92,
                   'targeted': 12, 'language-spec': 752, 'semantic-explorer': 2808}
if Counter(r['corpus'] for r in rows) != expected_counts:
    failures.append('C# corpus sizes differ from the reported snapshot')
case_keys = {(r['corpus'], r['id']) for r in rows}
needed = {(r['corpus'], r['id']) for r in rows if r['cellEvents'] + r['viewCellEvents'] > 0}
manifest_keys = {(e['corpus'], e['id']) for e in manifest}
if len(case_keys) != len(rows) or len(manifest_keys) != len(manifest) or manifest_keys != needed:
    failures.append('duplicate C# cases or incomplete/duplicate Lean manifest')
if set(lean_rows) != {case_id for _, case_id in needed} or len(lean_rows) != len(needed):
    failures.append('Lean output does not cover exactly the cell-lookup cases')

# --- The witness rows and the proxy's control ----------------------------------------------------------------------
# id: (outcome, binding cells per run, proxy visit flips per run, proxy cell flips to a hit per run,
#      encoder provenance)
EXPECTED = {
    # One owner object reached twice: its second read is a C# hit, so no flip is possible.
    ('witness', 'witness-dag'): ('ok raw=S[10, 10] n=1', 1, 0, 0, 'plain'),
    # A distinct property list holding the same Property objects: the proxy (no component marks) merges it.
    ('witness', 'witness-copy'): ('ok raw=S[10, 100] n=1', 2, 0, 1, 'views'),
    # The C3 permutation: the slots hold record copies, so the proxy's Property objects already differ.
    ('witness', 'witness-c3'): ('ok raw=S[10, 100] n=1', 2, 0, 0, 'views'),
    # A shared alias literal under two property-free owned parents with distinct opens lists of one text.
    ('host-parent', 'HP-14q'): ('ok raw=S[7, 7] n=2', 2, 0, 1, 'views'),
    ('host-parent', 'HP-14r'): ('ok raw=S[7, 7] n=2', 1, 0, 0, 'views'),
}
print('Witness trees and the proxy control (C#, every run; Lean, both routes)')
print(f"{'case':26} {'outcome':24} {'runs':>4} {'cells/run':>9} {'v flips/run':>11} {'c flips/run':>11} {'encoding':>8} "
      f"{'Lean cells':>10}")
for (corpus, case_id), (outcome, cells, visit_flips, flips, encoding) in EXPECTED.items():
    row = next((r for r in rows if r['corpus'] == corpus and r['id'] == case_id), None)
    if row is None:
        failures.append(f'{corpus} {case_id}: missing')
        continue
    runs = row['runs']
    lean = lean_rows.get(case_id)
    print(f"{corpus + ' ' + case_id:26} {row['outcome']:24} {runs:>4} {row['maxRunCells']:>9} "
          f"{(row['visitPotentialFlips'] / runs if runs else 0):>11g} {(row['cellFlipsToHit'] / runs if runs else 0):>11g} "
          f"{row['encoding']:>8} {str(lean[:2]) if lean else '-':>10}")
    if runs != 6 or row['outcome'] != outcome or row['minRunCells'] != cells or row['maxRunCells'] != cells \
            or row['visitPotentialFlips'] != visit_flips * runs or row['cellFlipsToHit'] != flips * runs or row['encoding'] != encoding or row['twinAgrees'] != '1':
        failures.append(f'{corpus} {case_id}: {row}')
    if lean is None or lean[0] != cells or lean[1] != cells:
        failures.append(f'{corpus} {case_id}: Lean cells {lean}')
print()

# --- The corpora -----------------------------------------------------------------------------------------------------
corpora = OrderedDict()
for row in rows:
    if row['twinAgrees'] != '1' or row['encoding'] == 'refused':
        failures.append(f"{row['id']}: route disagreement or encoding refusal")
    for field in ('visitReplayMismatches', 'cellReplayMismatches', 'proxyRefinements', 'premiseViolations', 'visitMerges'):
        if row[field]:
            failures.append(f"{row['id']}: {field}={row[field]}")
    if row['corpus'] != 'witness':
        corpora.setdefault(row['corpus'], []).append(row)

print('C# census: every decision of every run (six routes per case)')
header = ['corpus', 'cases', 'w/ visits', 'visits', 'cycles', 'v merges', 'v flips', 'w/ cells', 'cell lookups', 'hits',
          'established', 'c flips', 'replay', 'refine', 'premise', 'host lvls', 'max depth', 'literals', 'shared lit',
          'views', 'refused']
print('\t'.join(header))
totals = [0] * (len(header) - 1)
for corpus, members in corpora.items():
    values = [
        len(members),
        sum(1 for r in members if r['visits'] > 0),
        sum(r['visits'] for r in members),
        sum(r['cycles'] for r in members),
        sum(r['visitMerges'] for r in members),
        sum(r['visitPotentialFlips'] for r in members),
        sum(1 for r in members if r['cellEvents'] + r['viewCellEvents'] > 0),
        sum(r['cellEvents'] + r['viewCellEvents'] for r in members),
        sum(r['cellHits'] for r in members),
        sum(r['cellsEstablished'] for r in members),
        sum(r['cellFlipsToHit'] for r in members),
        sum(r['cellReplayMismatches'] + r['visitReplayMismatches'] for r in members),
        sum(r['proxyRefinements'] for r in members),
        sum(r['premiseViolations'] for r in members),
        sum(r['hostLevels'] for r in members),
        max((r['maxDepth'] for r in members), default=0),
        sum(1 for r in members if r['literalAliases'] > 0),
        sum(1 for r in members if r['sharedLiteralAliases'] > 0),
        sum(1 for r in members if r['encoding'] == 'views'),
        sum(1 for r in members if r['encoding'] == 'refused'),
    ]
    for index, value in enumerate(values):
        totals[index] = max(totals[index], value) if header[index + 1] == 'max depth' else totals[index] + value
    print('\t'.join([corpus] + [f'{v:,}' for v in values]))
    for r in members:
        if (corpus, r['id']) not in EXPECTED:
            for field in ('visitPotentialFlips', 'cellFlipsToHit'):
                if r[field]:
                    failures.append(f"{corpus} {r['id']}: {field}={r[field]}")
print('\t'.join(['all'] + [f'{v:,}' for v in totals]))
views = [f"{r['id']}" for members in corpora.values() for r in members if r['encoding'] == 'views']
if sorted(views) != ['HP-14k', 'HP-14l', 'HP-14n', 'HP-14o', 'HP-14q', 'HP-14r', 'HP-15e']:
    failures.append('component-view cases differ from the reported snapshot')
print(f"encoded with component views: {', '.join(views) or 'none'}")
print()

# --- Lean: binding-cell counts and outcomes --------------------------------------------------------------------------
print('Lean driver: binding cells recorded per run (plain, counted) against every C# run; outcomes against C#')
print('corpus\tdriver cases\tnot encodable\tplain=counted\tLean=C# cells\tsame outcome\treviewed divergences')
by_id = {(r['corpus'], r['id']): r for r in rows}
for case_id, cycles in [('host-cycle-through-open', 6), ('host-shared-alias-revisit', 0)]:
    row = by_id.get(('host-built', case_id))
    if not row or row['runs'] != 6 or row['visits'] <= 6 or row['cycles'] != cycles:
        failures.append(f'{case_id}: live visit control failed')
lean_corpora = OrderedDict()
for entry in manifest:
    lean_corpora.setdefault(entry['corpus'], []).append(entry)
for corpus, entries in lean_corpora.items():
    driver = [e for e in entries if e['lean'] == '1']
    refused = [e for e in entries if e['lean'] != '1']
    same_routes = equal = same_outcome = 0
    divergent = []
    for entry in driver:
        row = by_id[(corpus, entry['id'])]
        lean = lean_rows.get(entry['id'])
        if lean is None:
            failures.append(f"{corpus} {entry['id']}: no Lean output")
            continue
        plain, counted, observation = lean
        if plain == counted:
            same_routes += 1
        else:
            failures.append(f"{corpus} {entry['id']}: Lean plain {plain} counted {counted}")
        if plain == row['minRunCells'] == row['maxRunCells']:
            equal += 1
        else:
            failures.append(f"{corpus} {entry['id']}: cells Lean {plain}, C# {row['minRunCells']}..{row['maxRunCells']}")
        if row['expectedLean'] and observation != row['expectedLean']:
            failures.append(f"{corpus} {entry['id']}: expected reviewed outcome {row['expectedLean']}, got {observation}")
        elif observation == row['outcome']:
            same_outcome += 1
        elif row['expectedLean']:
            divergent.append(entry['id'])
        else:
            failures.append(f"{corpus} {entry['id']}: outcome Lean {observation}, C# {row['outcome']}")
    print(f"{corpus}\t{len(driver)}\t{len(refused)}\t{same_routes}\t{equal}\t{same_outcome}\t{', '.join(divergent) or '-'}")
    for entry in refused:
        failures.append(f"{corpus} {entry['id']}: not encodable: {entry['reason'][:160]}")
print()

if failures:
    print('DIFFERENCES:')
    for failure in failures:
        print('  ' + failure)
    sys.exit(1)
print('verdict: zero live visit flips; only witness-copy and HP-14q have proxy cell flips; '
      'Lean and C# cell counts agree on every driver case')

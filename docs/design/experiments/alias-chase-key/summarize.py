"""Alias chase key experiment: summarizes the census outputs (reproduce.ps1 runs it).

Usage: python -I summarize.py <out>

Reads csharp-nearest.tsv and csharp-chain.tsv (the C# census in both arms), lean-cases.tsv, lean-out.tsv and
lean-trace.log (the instrumented Lean run). Prints per-corpus tables and a final verdict line: the
two keys decide alike when no run merges two chains under one nearest-activation key (FD), no activation sits over
two outer chains (mint), no parked-chase comparison differs, every control is detected and refused by the encoder,
and the C# arms agree on every outcome, visit and cycle. Exits 1 when any of these fails. The engine-to-engine
outcome comparison excludes the eight reviewed HP-25 cases.
"""
from collections import defaultdict
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
problems = []


def read_tsv(name):
    path = out / name
    if not path.is_file() or not path.stat().st_size:
        sys.exit(f'{name} is missing or empty')
    lines = path.read_text(encoding='utf-8').splitlines()
    header = lines[0].split('\t')
    rows = [dict(zip(header, line.split('\t'), strict=True)) for line in lines[1:] if line]
    if not rows or len({(r['corpus'], r['id']) for r in rows}) != len(rows):
        sys.exit(f'{name} has no cases or has duplicate case IDs')
    return rows


COUNTS = ['runs', 'visits', 'cycles', 'revisits', 'activatedVisits', 'multiActivationVisits', 'fdViolations',
          'mintViolations', 'resumes', 'resumeDisagreements', 'controlsBuilt', 'controlsSensitive',
          'controlsNoActivation', 'controlsNoOuterLevel', 'controlsHostLevel', 'controlsRefusedByEncoder',
          'controlsEncoded']


def csharp_table(rows, arm):
    totals = defaultdict(lambda: defaultdict(int))
    for row in rows:
        corpus = totals[row['corpus']]
        corpus['cases'] += 1
        corpus['casesWithVisits'] += int(row['visits']) > 0
        corpus['twinDisagreements'] += row['twinAgrees'] != '1'
        corpus['maxActivations'] = max(corpus['maxActivations'], int(row['maxActivations']))
        for key in COUNTS:
            corpus[key] += int(row[key])
    columns = ['cases', 'casesWithVisits', 'twinDisagreements'] + COUNTS + ['maxActivations']
    print(f'== C# census, {arm} arm')
    print('corpus\t' + '\t'.join(columns))
    grand = defaultdict(int)
    for name in sorted(totals):
        print(name + '\t' + '\t'.join(str(totals[name][c]) for c in columns))
        for c in columns:
            grand[c] = max(grand[c], totals[name][c]) if c == 'maxActivations' else grand[c] + totals[name][c]
    print('all\t' + '\t'.join(str(grand[c]) for c in columns))
    for key in ('fdViolations', 'mintViolations', 'resumeDisagreements'):
        if grand[key]:
            problems.append(f'C# {arm} arm: {key} = {grand[key]}')
    if grand['twinDisagreements'] or any(not r['outcome'].startswith(('ok raw=', 'err ')) for r in rows):
        problems.append(f'C# {arm} arm contains a route disagreement or invalid outcome')
    if not (grand['controlsBuilt'] == grand['activatedVisits'] == grand['controlsRefusedByEncoder'] > 0):
        problems.append(f'C# {arm} arm has incomplete outer-activation controls')
    if not grand['multiActivationVisits'] or not grand['resumes'] or not grand['cycles']:
        problems.append(f'C# {arm} arm lacks nested activation, resume or cycle coverage')
    if grand['controlsBuilt'] != grand['controlsSensitive']:
        problems.append(f'C# {arm} arm: {grand["controlsBuilt"] - grand["controlsSensitive"]} controls were not sensitive')
    if grand['controlsEncoded']:
        problems.append(f'C# {arm} arm: the encoder accepted {grand["controlsEncoded"]} control steps')
    return grand


nearest = read_tsv('csharp-nearest.tsv')
chain = read_tsv('csharp-chain.tsv')
csharp_table(nearest, 'nearest (production)')
csharp_table(chain, 'chain (mutant)')
by_id = {(r['corpus'], r['id']): r for r in chain}
if set(by_id) != {(r['corpus'], r['id']) for r in nearest}:
    sys.exit('C# arms cover different cases')
expected_corpora = {'host-parent', 'host-built', 'language-spec', 'semantic-explorer', 'targeted', 'consulted-level'}
if {r['corpus'] for r in nearest} != expected_corpora:
    sys.exit('C# census is missing a corpus or includes an unreviewed one')
differing = []
for row in nearest:
    other = by_id[(row['corpus'], row['id'])]
    for key in row:
        if row[key] != other[key]:
            differing.append((row['corpus'], row['id'], f'{key}: {row[key]} vs {other[key]}'))
print(f'== C# arms compared: {len(nearest)} cases, {len(differing)} field differences')
for item in differing[:20]:
    print('  ' + '\t'.join(item))
if differing:
    problems.append(f'the C# arms differ on {len(differing)} case fields')
for arm in ('nearest', 'chain'):
    skipped = (out / f'skipped-{arm}.txt').read_text(encoding='utf-8').strip()
    if skipped:
        problems.append(f'Skipped {arm} sources: {skipped}')
print((out / 'representability-nearest.txt').read_text(encoding='utf-8').strip())

# ---- Lean -------------------------------------------------------------------------------------------------------
manifest = read_tsv('lean-cases.tsv')
trace_path = out / 'lean-trace.log'
lean_out_path = out / 'lean-out.tsv'
expected_cases = {(r['corpus'], r['id']) for r in nearest if int(r['visits']) > 0}
if {(r['corpus'], r['id']) for r in manifest} != expected_cases or any(r['lean'] != '1' for r in manifest):
    sys.exit('Lean manifest does not cover every case with C# visits')
ids = [r['id'] for r in manifest]
if len(ids) != len(set(ids)):
    sys.exit('Duplicate Lean driver ID')
print(f'== Lean driver: {len(ids)} cases with C# visits')
akey = re.compile(r'^AKEY (\d+) (\d+) (true|false) \[(.*?)\] (none|some \d+) ctl=(\S+)$')
runs = []
current = None
ends = []
for line in trace_path.read_text(encoding='utf-8', errors='replace').splitlines():
    if line.startswith('RUN '):
        parts = line.split(' ')
        current = {'case': parts[1], 'route': parts[2], 'visits': []}
        runs.append(current)
    elif line.startswith('END '):
        ends.append(line[4:])
        if current is None or current['case'] != line[4:] or current['route'] != 'plain':
            sys.exit(f'Unexpected trace marker: {line}')
        current = None
    elif line.startswith('AKEY '):
        match = akey.match(line)
        if match is None:
            problems.append(f'unparsed trace line: {line[:120]}')
            continue
        if current is None:
            problems.append('a chase visit outside any RUN marker')
            continue
        chain_items = [item.strip() for item in match.group(4).split(',')] if match.group(4) else []
        chain_ids = [None if item == 'none' else int(item.split(' ')[1]) for item in chain_items]
        current['visits'].append({'lean': match.group(1), 'nearest': match.group(2), 'cycle': match.group(3) == 'true',
                                  'chain': chain_ids, 'control': match.group(6)})
if [(r['case'], r['route']) for r in runs] != [(i, route) for i in ids for route in ('counted', 'plain')] or ends != ids:
    sys.exit('Lean trace is incomplete or in the wrong order')
totals = defaultdict(int)
corpus_of = {m['id']: m['corpus'] for m in manifest}
per_corpus = defaultdict(lambda: defaultdict(int))
for run in runs:
    nearest_to_lean = defaultdict(set)
    lean_to_nearest = defaultdict(set)
    minted = {}
    stats = per_corpus[corpus_of[run['case']]]
    stats['runs'] += 1
    for visit in run['visits']:
        stats['visits'] += 1
        stats['cycles'] += visit['cycle']
        activations = sum(1 for k in visit['chain'] if k is not None)
        stats['activatedVisits'] += activations > 0
        stats['multiActivationVisits'] += activations > 1
        stats['maxActivations'] = max(stats['maxActivations'], activations)
        nearest_to_lean[visit['nearest']].add(visit['lean'])
        lean_to_nearest[visit['lean']].add(visit['nearest'])
        for index, k in enumerate(visit['chain']):
            if k is None:
                continue
            above = tuple(visit['chain'][index + 1:])
            if minted.setdefault(k, above) != above:
                stats['mintViolations'] += 1
        if visit['control'] == 'none':
            stats['controlsNone'] += 1
        else:
            stats['controlsBuilt'] += 1
            stats['controlsSensitive'] += visit['control'] == 'lean:true,nearest:true'
    stats['fdViolations'] += sum(len(v) - 1 for v in nearest_to_lean.values())
    stats['reverseFdViolations'] += sum(len(v) - 1 for v in lean_to_nearest.values())
columns = ['runs', 'visits', 'cycles', 'activatedVisits', 'multiActivationVisits', 'maxActivations', 'fdViolations',
           'reverseFdViolations', 'mintViolations', 'controlsBuilt', 'controlsSensitive', 'controlsNone']
print('== Lean census (instrumented KatLang.lean, counted and plain run per case)')
print('corpus\t' + '\t'.join(columns))
for name in sorted(per_corpus):
    print(name + '\t' + '\t'.join(str(per_corpus[name][c]) for c in columns))
    for c in columns:
        totals[c] = max(totals[c], per_corpus[name][c]) if c == 'maxActivations' else totals[c] + per_corpus[name][c]
print('all\t' + '\t'.join(str(totals[c]) for c in columns))
for key in ('fdViolations', 'reverseFdViolations', 'mintViolations'):
    if totals[key]:
        problems.append(f'Lean: {key} = {totals[key]}')
if not totals['cycles'] or not totals['multiActivationVisits'] or totals['controlsBuilt'] != totals['activatedVisits']:
    problems.append('Lean trace has incomplete cycle, nested activation or control coverage')
if totals['controlsBuilt'] != totals['controlsSensitive']:
    problems.append(f'Lean: {totals["controlsBuilt"] - totals["controlsSensitive"]} controls were not sensitive')

lean_outcomes = {}
for line in lean_out_path.read_text(encoding='utf-8', errors='replace').splitlines():
    if '\t' in line:
        case, outcome = line.split('\t', 1)
        if case in lean_outcomes:
            sys.exit(f'Duplicate Lean outcome: {case}')
        lean_outcomes[case] = outcome
if set(lean_outcomes) != set(ids):
    sys.exit('Lean outcomes differ from the driver manifest')
csharp_outcome = {(r['corpus'], r['id']): (r['outcome'], r['divergence']) for r in nearest}
reviewed_cases = {('host-parent', f'HP-25{suffix}') for suffix in 'abcdefgh'}
agree = differ = reviewed = 0
differing = []
for m in manifest:
    outcome, divergence = csharp_outcome[(m['corpus'], m['id'])]
    known = (m['corpus'], m['id']) in reviewed_cases
    if (divergence == '1') != known or lean_outcomes[m['id']].startswith('internalMismatch'):
        problems.append(f'Unexpected outcome or divergence classification for {m["id"]}')
    if known:
        reviewed += 1
    elif outcome == lean_outcomes[m['id']]:
        agree += 1
    else:
        differ += 1
        differing.append((m['corpus'], m['id'], outcome, lean_outcomes[m['id']]))
print(f'== Engines compared on the driver cases: {agree} same outcome, {differ} different, {reviewed} reviewed divergences (excluded)')
for item in differing[:20]:
    print('  ' + '\t'.join(item))
if differ or reviewed != len(reviewed_cases):
    problems.append(f'{differ} unexpected engine differences, {reviewed} reviewed cases')
print('== verdict: ' + ('the two keys decide alike on every visit of every run' if not problems else 'DIFFERENCES: ' + '; '.join(problems)))
sys.exit(1 if problems else 0)

"""Alias scope identity experiment: tables, checks and the verdict line.

Usage: python -I summarize.py <out-directory>

Reads csharp.tsv (the C# census), csharp-events.tsv (every C# visit and store lookup, per run), lean-cases.tsv (the
driver manifest), lean-out.tsv (the Lean driver's output from the instrumented scratch build), lean-out-repository.tsv
(the same driver's output from the repository's build) and lean-trace.log (the instrumented build's trace of the same
decisions). Exits 1 when a check fails.

The census checks (4 December 2026): the witness rows and the proxy's host-graph control (HP-14q) are checked against
their expected values. Every other row must show no proxy flip, no replay mismatch, no proxy refinement and no premise
violation. Every driver case must record the same cell count in both Lean routes and in every C# run, and the same
outcome (a reviewed divergence is checked against the corpus's exact outcome for each engine).

The per-decision comparison (6 December 2026): every C# run of a driver case is compared with each Lean run of the
same case (`Comparison`). Each run becomes sets over its own tokens (`Trace`): visit decisions, chase steps, visited
sets, establishments and reads, a read identified by its alias's declaration, own property, activation chain and visit
key. One renaming of declarations, activations, visit keys and cells must map C#'s establishments, reads and visit
decisions onto Lean's one to one, so the activation at every level of every declaring chain is held fixed and the same
reads share each binding cell. Repetitions are not compared: C#'s memos and asynchronous retries and Lean's re-walks
repeat decisions any number of times. Every C# chase step must be a Lean step. A Lean step that C# lacks must enter an
alias whose visit C#'s static-end memo replaced, or leave one whose settled route decision C# reused; the C# trace
records both (J, R). Every ordered C# visit prefix must occur in Lean, allowing only keys recorded at J skips to be
omitted. Six named single-visit C# traces against empty Lean runs are checked separately. Read-only misses have no
cell and are counted separately. The negative controls change a matching trace, keep its cell count and must be rejected.
"""
from collections import Counter, OrderedDict
from pathlib import Path
import csv
import sys

out = Path(sys.argv[1])
failures = []


def read(name):
    with open(out / name, encoding='utf-8', newline='') as handle:
        return list(csv.DictReader(handle, delimiter='\t', quoting=csv.QUOTE_NONE))


def ident(corpus, case_id):
    return corpus + '/' + case_id


rows = read('csharp.tsv')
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
# The instrumentation is observation-only: the driver's output from the traced scratch build must equal its output
# from the repository's own build of KatLang.lean.
if (out / 'lean-out.tsv').read_bytes() != (out / 'lean-out-repository.tsv').read_bytes():
    failures.append('the traced Lean build and the repository build print different driver output')

INT_FIELDS = ['runs', 'visits', 'cycles', 'visitMerges', 'visitPotentialFlips', 'cellEvents', 'viewCellEvents', 'cellHits',
              'cellsEstablished', 'minRunCells', 'maxRunCells', 'cellFlipsToHit', 'cellReplayMismatches', 'proxyRefinements',
              'premiseViolations', 'hostLevels', 'maxDepth', 'visitReplayMismatches', 'literalAliases', 'sharedLiteralAliases']
for row in rows:
    for field in INT_FIELDS:
        row[field] = int(row[field])

# This snapshot supports the dated coverage report (README § 6 December 2026). Losing a corpus or a driver row
# invalidates it.
expected_counts = {'witness': 3, 'host-parent': 328, 'host-built': 2, 'module': 12, 'open-module': 16,
                   'consulted-level': 98, 'targeted': 12, 'language-spec': 755, 'semantic-explorer': 2808}
if Counter(r['corpus'] for r in rows) != expected_counts:
    failures.append(f"C# corpus sizes differ from the reported snapshot: {dict(Counter(r['corpus'] for r in rows))}")
case_keys = {(r['corpus'], r['id']) for r in rows}
needed = {(r['corpus'], r['id']) for r in rows if r['visits'] + r['cellEvents'] + r['viewCellEvents'] > 0}
manifest_keys = {(e['corpus'], e['id']) for e in manifest}
if len(case_keys) != len(rows) or len(manifest_keys) != len(manifest) or manifest_keys != needed:
    failures.append('duplicate C# cases or incomplete/duplicate Lean manifest')
driver_keys = {ident(e['corpus'], e['id']) for e in manifest if e['lean'] == '1'}
CONTROLS = ['control/unmarked-c3', 'control/fresh-c3', 'control/views-c3', 'control/unmarked-copy', 'control/views-copy']
if set(lean_rows) != driver_keys | set(CONTROLS) or len(lean_rows) != len(driver_keys) + len(CONTROLS):
    failures.append('Lean output does not cover exactly the driver cases and the controls')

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
    lean = lean_rows.get(ident(corpus, case_id))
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
if sorted(views) != ['HP-14k', 'HP-14l', 'HP-14n', 'HP-14o', 'HP-14q', 'HP-14r', 'HP-15e', 'HP-34x']:
    failures.append(f'component-view cases differ from the reported snapshot: {views}')
print(f"encoded with component views: {', '.join(views) or 'none'}")
open_module_cells = [r['id'] for r in corpora.get('open-module', []) if r['cellEvents'] > 0]
if len(open_module_cells) != len(corpora.get('open-module', [])):
    failures.append('an open/module source case reaches no binding-cell lookup')
print()

# --- Lean: binding-cell counts and outcomes --------------------------------------------------------------------------
print('Lean driver: binding cells recorded per run (plain, counted) against every C# run; outcomes against C#')
print('corpus\tdriver cases\tw/ cells\tnot encodable\tplain=counted\tLean=C# cells\tsame outcome\treviewed divergences')
by_key = {(r['corpus'], r['id']): r for r in rows}
ordinary_hp = {r['id'] for r in rows if r['corpus'] == 'host-parent' and r['inputDomain'] == 'source'}
confirmed_source = {'HP-19g', 'HP-29a', 'HP-29b', 'HP-30a', 'HP-30b', 'HP-30c', 'HP-31a', 'HP-31b', 'HP-31c', 'HP-31d'}
if len(ordinary_hp) != 90 or not confirmed_source <= ordinary_hp or {'HP-19a', 'HP-29c', 'HP-34x'} & ordinary_hp:
    failures.append('the original parse roots in the host-parent corpus differ from the dated provenance snapshot')
if any(r['inputDomain'] not in ('host', 'source') or r['inputDomain'] == 'source' and r['encoding'] != 'plain' for r in rows):
    failures.append('unknown input provenance or an ordinary source case with component views')
for case_id, cycles in [('host-cycle-through-open', 6), ('host-shared-alias-revisit', 0)]:
    row = by_key.get(('host-built', case_id))
    if not row or row['runs'] != 6 or row['visits'] <= 6 or row['cycles'] != cycles:
        failures.append(f'{case_id}: live visit control failed')
lean_corpora = OrderedDict()
for entry in manifest:
    lean_corpora.setdefault(entry['corpus'], []).append(entry)
for corpus, entries in lean_corpora.items():
    driver = [e for e in entries if e['lean'] == '1']
    refused = [e for e in entries if e['lean'] != '1']
    same_routes = equal = same_outcome = with_cells = 0
    divergent = []
    for entry in driver:
        row = by_key[(corpus, entry['id'])]
        lean = lean_rows.get(ident(corpus, entry['id']))
        if lean is None:
            failures.append(f"{corpus} {entry['id']}: no Lean output")
            continue
        plain, counted, observation = lean
        with_cells += row['cellEvents'] + row['viewCellEvents'] > 0
        if plain == counted:
            same_routes += 1
        else:
            failures.append(f"{corpus} {entry['id']}: Lean plain {plain} counted {counted}")
        min_cells = row['minRunCells'] if row['cellEvents'] + row['viewCellEvents'] > 0 else 0
        if plain == min_cells == row['maxRunCells']:
            equal += 1
        else:
            failures.append(f"{corpus} {entry['id']}: cells Lean {plain}, C# {min_cells}..{row['maxRunCells']}")
        if row['expectedLean'] and observation != row['expectedLean']:
            failures.append(f"{corpus} {entry['id']}: expected reviewed outcome {row['expectedLean']}, got {observation}")
        elif observation == row['outcome']:
            same_outcome += 1
        elif row['expectedLean']:
            divergent.append(entry['id'])
        else:
            failures.append(f"{corpus} {entry['id']}: outcome Lean {observation}, C# {row['outcome']}")
    print(f"{corpus}\t{len(driver)}\t{with_cells}\t{len(refused)}\t{same_routes}\t{equal}\t{same_outcome}\t{', '.join(divergent) or '-'}")
    for entry in refused:
        failures.append(f"{corpus} {entry['id']}: not encodable: {entry['reason'][:160]}")
print()


# =====================================================================================================================
# The per-decision comparison (6 December 2026)
# =====================================================================================================================
sys.setrecursionlimit(20000)
SEARCH_LIMIT = 200_000


class Event:
    """One traced decision. kind: V (chase visit), C (binding-cell store lookup), W (value-view lookup), and in C# only
    J (a visit the static-end memo replaced) and R (a settled route decision reused). flag: V 1 for a first visit, 0 for
    a cycle; C and W 1 when the store held the key. key: V, J and R the visit key; C and W the cell (None for a W miss).
    active: V only, the keys in the visited set just before. chase: C and W, the visit key of the alias whose cell is
    read."""
    __slots__ = ('kind', 'decl', 'own', 'chain', 'flag', 'key', 'active', 'chase')

    def __init__(self, kind, decl, own, chain, flag, key, active, chase):
        self.kind, self.decl, self.own, self.chain, self.flag, self.key, self.active, self.chase = \
            kind, decl, own, chain, flag, key, active, chase

    def text(self):
        return (self.kind, self.decl, self.own, self.chain, self.flag, self.key, self.active, self.chase)


def split_list(text):
    return tuple(text.split(',')) if text else ()


def read_csharp_events():
    runs = OrderedDict()
    with open(out / 'csharp-events.tsv', encoding='utf-8') as handle:
        header = handle.readline().rstrip('\n').split('\t')
        if header[-1] != 'chase':
            failures.append('csharp-events.tsv has no chase column')
            return runs
        for line in handle:
            corpus, case_id, run, route, kind, decl, own, chain, flag, key, active, chase = line.rstrip('\n').split('\t')
            group = runs.setdefault(ident(corpus, case_id), OrderedDict())
            group.setdefault((int(run), route), []).append(Event(
                kind, decl, own, split_list(chain), int(flag), None if kind == 'W' and flag == '0' else key,
                split_list(active), None if kind == 'V' else chase))
    return OrderedDict((name, [(route, events) for (_, route), events in group.items()]) for name, group in runs.items())


def read_lean_trace():
    """The trace, split into runs by the driver's RUN lines. One printed cell key per address, and one address per
    printed key, in every run: the store's bookkeeping, checked on the trace."""
    runs = OrderedDict()
    stray = 0
    inconsistent = set()
    events = None
    name = None
    with open(out / 'lean-trace.log', encoding='utf-8') as handle:
        for line in handle:
            parts = line.rstrip('\n').split('\t')
            if parts[0] != 'ASI' or len(parts) < 2:
                stray += bool(line.strip())
            elif parts[1] == 'RUN' and len(parts) == 4:
                name = parts[2]
                events = []
                routes = runs.setdefault(name, OrderedDict())
                if parts[3] in routes:
                    failures.append(f'duplicate Lean trace run: {name} {parts[3]}')
                routes[parts[3]] = events
                key_of, address_of = {}, {}
            elif parts[1] == 'V' and len(parts) == 8 and events is not None:
                _, _, decl, own, chain, flag, key, active = parts
                # Lean prepends each first visit. Store both engines' paths in root-to-current order.
                events.append(Event('V', decl, own, split_list(chain), int(flag), key, split_list(active)[::-1], None))
            elif parts[1] in ('C', 'W') and len(parts) == 9 and events is not None:
                _, kind, decl, own, chain, flag, address, key_hash, chase = parts
                found = flag == '1'
                if found != (key_hash in address_of) or (address == '-') != (kind == 'W' and not found):
                    inconsistent.add(name)
                if kind == 'C' or found:
                    if key_of.setdefault(address, key_hash) != key_hash or address_of.setdefault(key_hash, address) != address:
                        inconsistent.add(name)
                events.append(Event(kind, decl, own, split_list(chain), int(flag), address if kind == 'C' or found else None,
                                    (), chase))
            else:
                stray += 1
    return runs, stray, inconsistent


def bump(counts, item):
    counts[item] = counts.get(item, 0) + 1


class Trace:
    """The decisions of one run as sets over the run's own tokens. A read's IDENTITY is its kind, declaration, own
    property, activation chain and the visit key of its alias; its cells are listed in order with consecutive repeats
    merged. The ordered active path supplies the predecessor directly. C# alone records skipped decisions:
    J where the static-end memo replaced a visit, R where a settled route
    decision was reused."""

    def __init__(self, events):
        self.events = sum(1 for e in events if e.kind in ('V', 'C', 'W'))
        self.visits = {}       # (decl, own, chain, key, flag)
        self.contexts = {}     # (key, first visit or cycle, visited set)
        self.paths = set()     # (key, decision, ordered active prefix)
        self.steps = {}        # (predecessor key, key)
        self.reads = {}        # (kind, decl, own, chain, chase, cell)
        self.sequences = {}    # read identity -> its cells
        self.established = []  # (decl, own, chain, chase, cell), in order
        self.skips = {}        # (J or R, decl, own, chain, key)
        self.view_misses = self.inconsistent = 0
        entered = set()
        published_cells = set()
        for e in events:
            if e.kind == 'V':
                bump(self.visits, (e.decl, e.own, e.chain, e.key, e.flag))
                active = frozenset(e.active)
                # The decision is the visited set's: a first visit exactly when the key is not in it.
                self.inconsistent += (e.flag == 1) == (e.key in active)
                self.inconsistent += len(active) != len(e.active)
                bump(self.contexts, (e.key, e.flag, active))
                self.paths.add((e.key, e.flag, e.active))
                if e.active:
                    self.inconsistent += e.active not in entered
                    bump(self.steps, (e.active[-1], e.key))
                if e.flag:
                    entered.add(e.active + (e.key,))
            elif e.kind in ('J', 'R'):
                bump(self.skips, (e.kind, e.decl, e.own, e.chain, e.key))
            elif e.key is None:
                self.view_misses += 1
            else:
                self.inconsistent += bool(e.flag) != (e.key in published_cells)
                published_cells.add(e.key)
                identity = (e.kind, e.decl, e.own, e.chain, e.chase)
                bump(self.reads, identity + (e.key,))
                cells = self.sequences.setdefault(identity, [])
                if not cells or cells[-1] != e.key:
                    cells.append(e.key)
                if e.kind == 'C' and e.flag == 0:
                    entry = (e.decl, e.own, e.chain, e.chase, e.key)
                    self.established.append(entry)

    def items(self):
        return [('V', t) for t in self.visits] + [('S', t) for t in self.skips] + [('G', t) for t in self.steps]


def shape(chain):
    return tuple(level == '.' for level in chain)


def name_tokens(decl, chain):
    return ([] if decl == '-' else [('decl', decl)]) + [('act', level) for level in chain if level != '.']


def signature(kind, item):
    """The fields that must be equal, and the tokens the renaming maps, of one tuple. A skip is matched with a Lean
    visit of the same alias (any flag), so its fixed fields are a visit's without the flag."""
    if kind == 'E':
        decl, own, chain, chase, cell = item
        return ('E', decl == '-', own, shape(chain)), name_tokens(decl, chain) + [('visit', chase), ('cell', cell)]
    if kind == 'R':
        read, decl, own, chain, chase, cell = item
        return ('R', read, decl == '-', own, shape(chain)), name_tokens(decl, chain) + [('visit', chase), ('cell', cell)]
    if kind == 'V':
        decl, own, chain, key, flag = item
        return ('V', flag, decl == '-', own, shape(chain)), name_tokens(decl, chain) + [('visit', key)]
    if kind == 'S':
        _, decl, own, chain, key = item
        return ('S', decl == '-', own, shape(chain)), name_tokens(decl, chain) + [('visit', key)]
    prior, key = item
    return ('G',), [('visit', prior), ('visit', key)]


# In each of these six source cases C# records exactly one first visit of A, with an empty
# active path. Lean records nothing. Keep that observed difference separate from ordinary matches.
ROW_ALIAS = {'consulted-level/clr/' + location + '/row-alias' for location in (
    'root-level/alias-outside-argument', 'wrapped-level/alias-inside-member',
    'wrapped-outer/alias-inside-member', 'wrapped-outer/alias-outside-argument',
    'wrapped-outer/name-list', 'wrapped-outer/qualified-argument')}


class Renaming:
    """One-to-one maps from C# tokens to Lean tokens, one per token space, with an undo log."""
    SPACES = ('decl', 'act', 'visit', 'cell')

    def __init__(self):
        self.forward = {space: {} for space in self.SPACES}
        self.backward = {space: {} for space in self.SPACES}
        self.log = []

    def bind(self, pairs):
        mark = len(self.log)
        for (space, left), (_, right) in pairs:
            known = self.forward[space].get(left)
            if known is None:
                if right in self.backward[space]:
                    self.undo(mark)
                    return False
                self.forward[space][left] = right
                self.backward[space][right] = left
                self.log.append((space, left, right))
            elif known != right:
                self.undo(mark)
                return False
        return True

    def undo(self, mark):
        while len(self.log) > mark:
            space, left, right = self.log.pop()
            del self.forward[space][left]
            del self.backward[space][right]

    def visit(self, key):
        return self.forward['visit'].get(key)


class Comparison:
    """Anchor a bijection on establishments and first distinct reads. Extend it to decisions, ordered paths
    and memo keys, or recognize the exact recorded single-visit discrepancy in a named source case."""

    def __init__(self, csharp, lean, case=None):
        self.c, self.l = csharp, lean
        self.renaming = Renaming()
        self.failure = None
        self.leaf_failure = None
        self.stats = Counter()
        self.same_order = False
        if csharp.inconsistent or lean.inconsistent:
            self.failure = 'a visit path or cell lookup contradicts its trace'
            return
        if case in ROW_ALIAS:
            absent = (True, True) if '/root-level/' in case else (False, True, True)
            if csharp.events == 1 and not csharp.skips and lean.events == 0 and len(csharp.visits) == 1:
                decl, own, chain, key, first = next(iter(csharp.visits))
                if decl != '-' and own == 'A' and shape(chain) == absent and first == 1 and (key, first, ()) in csharp.paths:
                    self.stats['one-sided C#'] = 1
                    self.same_order = True
                    return
            self.failure = 'the recorded single C# visit of A against an empty Lean run changed'
            return
        if len(csharp.established) != len(lean.established) or len(csharp.reads) != len(lean.reads):
            self.failure = (f'{len(csharp.established)} C# cells and {len(lean.established)} Lean cells, '
                            f'{len(csharp.reads)} C# and {len(lean.reads)} Lean read-cell pairs')
            return
        # Anchor the renaming to the actual observations, including distinct activations of a
        # same-named declaration. Async retries can repeat earlier reads in a different order.
        for kind, left, right in [('E', csharp.established, lean.established), ('R', csharp.reads, lean.reads)]:
            for c_item, l_item in zip(left, right):
                c_fixed, c_tokens = signature(kind, c_item)
                l_fixed, l_tokens = signature(kind, l_item)
                if c_fixed != l_fixed or not self.renaming.bind(zip(c_tokens, l_tokens)):
                    self.failure = 'the order of cell establishments or first distinct read-cell pairs differs'
                    return
        c_items, l_items = csharp.items(), lean.items()
        candidates = {}
        for j, (kind, item) in enumerate(l_items):
            fixed, tokens = signature(kind, item)
            candidates.setdefault(fixed, []).append((j, tokens))
            if kind == 'V':
                # A skipped C# decision names the alias a Lean visit of either flag has.
                candidates.setdefault(('S',) + fixed[2:], []).append((None, tokens))
        self.steps = 0
        try:
            found = self.search(0, [signature(kind, item) for kind, item in c_items], l_items, candidates, set())
        except RecursionError:
            found, self.leaf_failure = False, 'search too deep'
        if self.steps > SEARCH_LIMIT:
            self.failure = 'search limit'
        elif not found:
            self.failure = self.leaf_failure or 'no renaming matches the C# tuples with the Lean tuples'

    def search(self, i, signatures, l_items, candidates, used):
        self.steps += 1
        if self.steps > SEARCH_LIMIT:
            return False
        if i == len(signatures):
            return self.leaf(l_items, used)
        fixed, tokens = signatures[i]
        tried = set()
        for j, l_tokens in candidates.get(fixed, ()):
            if j is not None and j in used:
                continue
            if j is None:
                # Skips: one attempt per distinct Lean naming.
                if tuple(l_tokens) in tried:
                    continue
                tried.add(tuple(l_tokens))
            mark = len(self.renaming.log)
            if self.renaming.bind(zip(tokens, l_tokens)):
                if j is not None:
                    used.add(j)
                if self.search(i + 1, signatures, l_items, candidates, used):
                    return True
                if j is not None:
                    used.discard(j)
                self.renaming.undo(mark)
        return False

    def fail(self, text):
        self.leaf_failure = text
        return False

    def leaf(self, l_items, used):
        """Checks a complete match: Lean's unmatched tuples, every read identity's cells, the steps and the visited
        sets."""
        names = self.renaming.forward
        backward = self.renaming.backward['visit']
        skipped = {}
        for kind, _, _, _, key in self.c.skips:
            image = self.renaming.visit(key)
            if image is not None:
                skipped.setdefault(kind, set()).add(image)
        lean_steps = []
        for j, (kind, item) in enumerate(l_items):
            if j in used:
                continue
            if kind == 'G' and item[0] in backward and item[1] in backward:
                lean_steps.append(item)
                continue
            return self.fail(f'Lean {kind} {item[:2]} has no C# counterpart')
        for identity, cells in self.c.sequences.items():
            read, decl, own, chain, chase = identity
            mapped = (read, names['decl'][decl] if decl != '-' else '-', own,
                      tuple(names['act'][level] if level != '.' else '.' for level in chain), self.renaming.visit(chase))
            if [names['cell'][cell] for cell in cells] != self.l.sequences.get(mapped):
                return self.fail(f'the reads of {own} use their cells in another order')
        for source, target in lean_steps:
            if target not in skipped.get('J', ()) and source not in skipped.get('R', ()):
                return self.fail('a Lean chase step that C# neither takes nor skips')
        # Compare whole ordered prefixes from the live traces, beyond their individual edges
        # and unordered sets. Only J keys absent from the C# path may be omitted from Lean's.
        for key, flag, active in self.c.paths:
            image = self.renaming.visit(key)
            prefix = tuple(names['visit'][k] for k in active)
            if (image, flag, prefix) in self.l.paths:
                continue
            optional = skipped.get('J', set()) - set(prefix)
            if not any(k == image and f == flag and tuple(v for v in path if v not in optional) == prefix
                       for k, f, path in self.l.paths):
                return self.fail('no Lean path has the ordered C# prefix after memo skips')
        mapped_sets = {}
        for key, flag, active in self.c.contexts:
            decision = (self.renaming.visit(key), flag)
            images = frozenset(names['visit'][k] for k in active)
            mapped_sets.setdefault(decision, set()).add(images)
            if (*decision, images) not in self.l.contexts:
                self.stats['sets contained'] += 1
                self.stats['missing J keys'] += min(len(path) - len(images) for k, f, path in self.l.paths
                    if (k, f) == decision and images < set(path) and set(path) - images <= skipped.get('J', set()))
        for key, flag, active in self.l.contexts:
            counterparts = mapped_sets[key, flag]
            if active not in counterparts:
                self.stats['Lean-only sets'] += 1
                relation = ('larger' if any(s < active for s in counterparts) else
                            'smaller' if any(active < s for s in counterparts) else 'incomparable')
                self.stats[relation] += 1
        self.stats['Lean steps C# skips'] = len(lean_steps)
        self.stats['by jump'] = sum(1 for _, target in lean_steps if target in skipped.get('J', ()))
        self.same_order = [names['cell'][e[4]] for e in self.c.established] == [e[4] for e in self.l.established]
        return True


csharp_runs = read_csharp_events()
lean_runs, stray, inconsistent = read_lean_trace()
if set(lean_runs) != driver_keys | set(CONTROLS) or any(set(runs) != {'plain', 'counted'} for runs in lean_runs.values()):
    failures.append('the Lean trace does not cover exactly both runs of every driver case and control')
if set(csharp_runs) != driver_keys:
    failures.append('the C# events and driver cases do not cover the same inputs')
if stray:
    failures.append(f'{stray} trace lines outside the ASI format')
if inconsistent:
    failures.append(f'Lean cell addresses and printed keys not one-to-one: {sorted(inconsistent)[:5]}')

# Structure: C#'s first run against Lean's plain run, once per case. Pairs: the run pairs that show each difference.
STRUCTURE = ['visit decisions', 'cycles', 'chase steps', 'read identities', 'cells', 'shared cells', 'multi-cell reads',
             'C# events', 'Lean events']
PAIRS = ['one-sided C#', 'one-sided Lean', 'Lean visits C# skips', 'Lean steps C# skips',
         'sets contained', 'Lean-only sets', 'other order']
COLUMNS = ['cases', 'pairs', 'failed'] + STRUCTURE + PAIRS
table = OrderedDict()
example_failures = []
equal_totals_different = 0
lean_routes_differ = []
skipped_steps = Counter()
context_counts = Counter()
shared_readers = []
one_sided_cases = set()
view_misses = Counter()
lean_extra_view_misses = set()
for name in sorted(driver_keys):
    corpus = name.split('/')[0]
    lean = lean_runs.get(name)
    if lean is None or set(lean) != {'plain', 'counted'}:
        failures.append(f'{name}: Lean trace runs {list(lean or [])}')
        continue
    if [e.text() for e in lean['plain']] != [e.text() for e in lean['counted']]:
        lean_routes_differ.append(name)
    csharp = csharp_runs.get(name, [])
    row = by_key[(corpus, name.split('/', 1)[1])]
    stats = table.setdefault((row['inputDomain'], corpus), Counter())
    stats['cases'] += 1
    if Counter(route for route, _ in csharp) != Counter(['sync1', 'sync2', 'sync3', 'sync4', 'async1', 'async2']):
        failures.append(f'{name}: C# event stream does not cover each of the six routes once')
    actual = Counter((e.kind, e.flag) for _, events in csharp for e in events)
    if (actual['V', 0] + actual['V', 1], actual['V', 0], actual['C', 0] + actual['C', 1],
            actual['W', 0] + actual['W', 1], actual['C', 1] + actual['W', 1], actual['C', 0]) != (
            row['visits'], row['cycles'], row['cellEvents'], row['viewCellEvents'], row['cellHits'], row['cellsEstablished']):
        failures.append(f'{name}: C# event stream disagrees with the independent census')
    lean_traces = {route: Trace(events) for route, events in lean.items()}
    if any(len(trace.established) != lean_rows[name][0] for trace in lean_traces.values()):
        failures.append(f'{name}: the Lean trace omits or adds an established cell')
    view_misses['C# cases'] += actual['W', 0] > 0
    view_misses['Lean cases'] += lean_traces['plain'].view_misses > 0
    view_misses['C# events'] += actual['W', 0]
    view_misses['Lean events'] += sum(trace.view_misses for trace in lean_traces.values())
    if not actual['W', 0] and lean_traces['plain'].view_misses:
        lean_extra_view_misses.add(name)
    for index, (route, events) in enumerate(csharp):
        trace = Trace(events)
        for lean_route, lean_trace in lean_traces.items():
            result = Comparison(trace, lean_trace, name)
            stats['pairs'] += 1
            if result.failure:
                stats['failed'] += 1
                example_failures.append(f'{name} C# {route} / Lean {lean_route}: {result.failure}')
                if len(trace.established) == len(lean_trace.established):
                    equal_totals_different += 1
                continue
            for column in PAIRS[:-1]:
                stats[column] += result.stats[column] > 0
            skipped_steps['steps'] += result.stats['Lean steps C# skips']
            skipped_steps['by jump'] += result.stats['by jump']
            for key in ('missing J keys', 'larger', 'smaller', 'incomparable'):
                context_counts[key] += result.stats[key]
            if result.stats['one-sided C#'] or result.stats['one-sided Lean']:
                one_sided_cases.add(name)
            stats['other order'] += not result.same_order
            if index == 0 and lean_route == 'plain':
                # The structure of the case, counted once: C#'s first run against Lean's plain run.
                stats['visit decisions'] += len(trace.visits)
                stats['cycles'] += sum(1 for t in trace.visits if t[4] == 0)
                stats['chase steps'] += len(trace.steps)
                stats['read identities'] += len(trace.sequences)
                stats['cells'] += len(trace.established)
                by_cell = {}
                for read in trace.reads:
                    by_cell.setdefault(read[5], set()).add(read[:5])
                stats['shared cells'] += sum(1 for readers in by_cell.values() if len(readers) > 1)
                for cell, readers in by_cell.items():
                    if len(readers) > 1:
                        names = result.renaming.forward
                        shared_readers.append(f"{name}: C# {cell} = Lean {names['cell'][cell]}, C# readers {sorted(readers)}")
                stats['multi-cell reads'] += sum(1 for cells in trace.sequences.values() if len(set(cells)) > 1)
                stats['C# events'] += trace.events
                stats['Lean events'] += lean_trace.events

print('Per-decision comparison: every C# run of a driver case against each of its two Lean runs. The columns from '
      'visit decisions to Lean events count the first C# run against the plain Lean run once per case; the columns from '
      'one-sided C# to other order count the run pairs that show each difference.')
for domain, label in [('host', 'encoded host input'), ('source', 'ordinary source')]:
    print(f'-- {label}')
    print('\t'.join(['corpus'] + COLUMNS))
    total = Counter()
    for corpus in expected_counts:
        stats = table.get((domain, corpus))
        if not stats:
            continue
        total.update(stats)
        print('\t'.join([corpus] + [f'{stats[c]:,}' for c in COLUMNS]))
    print('\t'.join(['all'] + [f'{total[c]:,}' for c in COLUMNS]))
if any(stats['failed'] for stats in table.values()):
    failures.append('a C# run and a Lean run of one case decide differently (see the examples below)')
if lean_routes_differ:
    failures.append(f'Lean plain and counted traces differ: {lean_routes_differ[:5]}')
if example_failures:
    print('First differences:')
    for text in example_failures[:20]:
        print('  ' + text)
print(f'Failed pairs with equal cell totals: {equal_totals_different}')
print('Shared cells in the first C# run and plain Lean run (kind, declaration, own property, activation chain, visit key):')
for entry in shared_readers:
    print('  ' + entry)
print(f"Lean steps C# skips, over all pairs: {skipped_steps['steps']:,}, of which {skipped_steps['by jump']:,} enter an "
      f"alias whose visit a C# jump replaced and {skipped_steps['steps'] - skipped_steps['by jump']:,} leave an alias "
      f"whose route decision C# reused")
print(f"Cases with a chase only one engine makes: {', '.join(sorted(one_sided_cases)) or 'none'}")
print(f"Keys absent in contained C# sets: {context_counts['missing J keys']} J keys. Extra Lean sets: "
      f"{context_counts['larger']} larger, {context_counts['smaller']} smaller, {context_counts['incomparable']} incomparable.")
print(f"Value-view misses (no cell read): C# {view_misses['C# events']} on six routes in {view_misses['C# cases']} cases; "
      f"Lean {view_misses['Lean events']} on two routes in {view_misses['Lean cases']} cases.")
print(f"Only Lean probes a missing value-view cell in: {', '.join(sorted(lean_extra_view_misses)) or 'none'}")
print()

# --- The Lean-only controls ------------------------------------------------------------------------------------------
# Option D refuses the permutation and both partial repairs before either evaluator route makes an alias decision.
for control in ('control/unmarked-c3', 'control/fresh-c3', 'control/views-c3'):
    if lean_rows.get(control) != (0, 0, 'err illegalInEval'):
        failures.append(f'{control}: expected an admission refusal with no binding cells')
    if any(lean_runs.get(control, {}).values()):
        failures.append(f'{control}: an alias decision was traced after admission refused this tree')

# Compare the admitted copies with every C# run of the corresponding witness graph.
CONTROL_PAIRS = [
    ('control/unmarked-copy', 'witness/witness-copy', False),
    ('control/views-copy', 'witness/witness-copy', True),
    ('control/unmarked-copy', 'witness/witness-dag', True),
]
print('Lean-only controls (unmarked Lean trees) against every C# run of a witness graph')
print('Lean tree\tC# graph\tLean reads (+ hit, * miss; cell)\texpected\tresult')
for control, witness, expect in CONTROL_PAIRS:
    lean = lean_runs.get(control, {})
    single_cell = control == 'control/unmarked-copy'
    expected_cells = 1 if single_cell else 2
    expected_outcome = 'ok raw=S[10, 10] n=1' if single_cell else 'ok raw=S[10, 100] n=1'
    if lean_rows.get(control) != (expected_cells, expected_cells, expected_outcome):
        failures.append(f'{control}: unexpected control result or store size')
    for route, events in lean.items():
        reads = [(e.own, e.flag, e.key) for e in events if e.kind == 'C']
        if (len(reads) != 2 or [r[:2] for r in reads] != [('A', 0), ('A', int(single_cell))]
                or (reads[0][2] == reads[1][2]) != single_cell or Trace(events).inconsistent):
            failures.append(f'{control} {route}: unexpected control reads {reads}')
    reads = ' '.join(f"{e.own}{'+' if e.flag else '*'}{e.key}" for e in lean.get('plain', []) if e.kind != 'V')
    outcomes = set()
    for route, events in csharp_runs.get(witness, []):
        for lean_route, lean_events in lean.items():
            outcomes.add(Comparison(Trace(events), Trace(lean_events)).failure is None)
    verdict = 'matches' if outcomes == {True} else 'differs' if outcomes == {False} else f'mixed {outcomes}'
    print(f'{control}\t{witness}\t{reads}\t{"matches" if expect else "differs"}\t{verdict}')
    if outcomes != {expect}:
        failures.append(f'control {control} against {witness}: {verdict}')
print()

# --- The comparison rejects changed decisions with equal cell totals -------------------------------------------------
# Each family edits eligible Lean plain runs while keeping the cell count:
# PARTITION: the last hits of the first two cells that are hit exchange cells (hit count and every cell's read count
# also unchanged); DECISION: the first visit of an alias that never cycles in the run becomes a cycle (its key added to
# its visited set); PATH: in every chase of the run that passes k1, k2, k3 in a row (the first such triple), k2 and k3
# change places. ACTIVATION drops an active level from one read. EXTRA FIRST VISIT adds a cell-free first visit.
def partition_mutant(events):
    last_hit = OrderedDict()
    for index, e in enumerate(events):
        if e.kind != 'V' and e.flag == 1 and e.key is not None:
            last_hit[e.key] = index
    if len(last_hit) < 2:
        return None
    (first_cell, first), (second_cell, second) = list(last_hit.items())[:2]
    return [Event(e.kind, e.decl, e.own, e.chain, e.flag,
                  second_cell if index == first else first_cell if index == second else e.key, e.active, e.chase)
            for index, e in enumerate(events)]


def decision_mutant(events):
    cycling = {e.key for e in events if e.kind == 'V' and e.flag == 0}
    index = next((i for i, e in enumerate(events) if e.kind == 'V' and e.flag == 1 and e.key not in cycling), None)
    if index is None:
        return None
    return [Event(e.kind, e.decl, e.own, e.chain, 0, e.key, e.active + (e.key,), e.chase) if i == index else e
            for i, e in enumerate(events)]


def path_mutant(events):
    def follows(a, b):
        return b.kind == 'V' and a.kind == 'V' and frozenset(b.active) == frozenset(a.active) | {a.key}
    triples = [i for i in range(len(events) - 2) if follows(events[i], events[i + 1]) and follows(events[i + 1], events[i + 2])
               and events[i + 1].key != events[i + 2].key]
    if not triples:
        return None
    first = events[triples[0]]
    second, third = events[triples[0] + 1], events[triples[0] + 2]
    mutated = list(events)
    for i in triples:
        a, b, c = events[i], events[i + 1], events[i + 2]
        if (a.key, b.key, c.key) != (first.key, second.key, third.key):
            continue
        mutated[i + 1] = Event('V', c.decl, c.own, c.chain, c.flag, c.key, b.active, None)
        mutated[i + 2] = Event('V', b.decl, b.own, b.chain, b.flag, b.key, tuple(b.active) + (c.key,), None)
    return mutated


def activation_mutant(events):
    for i, e in enumerate(events):
        if e.kind in ('C', 'W') and e.key is not None and any(level != '.' for level in e.chain):
            chain = list(e.chain)
            chain[next(j for j, level in enumerate(chain) if level != '.')] = '.'
            changed = Event(e.kind, e.decl, e.own, tuple(chain), e.flag, e.key, e.active, e.chase)
            return events[:i] + [changed] + events[i + 1:]
    return None


def extra_visit_mutant(events):
    return events + [Event('V', 'extra-declaration', 'Extra', ('.',), 1, 'extra-visit', (), None)]


FAMILIES = [('partition', partition_mutant), ('decision', decision_mutant), ('path', path_mutant),
            ('activation', activation_mutant), ('extra first visit', extra_visit_mutant)]
mutants = Counter()
rejected = Counter()
for name in sorted(driver_keys):
    lean = lean_runs.get(name)
    csharp = csharp_runs.get(name)
    if not lean or not csharp:
        continue
    reference = Trace(csharp[0][1])
    if Comparison(reference, Trace(lean['plain']), name).failure:
        continue
    for family, mutate in FAMILIES:
        mutated = mutate(lean['plain'])
        if mutated is None:
            continue
        mutants[family] += 1
        rejected[family] += Comparison(reference, Trace(mutated), name).failure is not None
print('Mutants of the Lean plain run (cell totals unchanged): family, mutants, rejected')
for family, _ in FAMILIES:
    print(f'{family}\t{mutants[family]}\t{rejected[family]}')
    if mutants[family] == 0 or rejected[family] != mutants[family]:
        failures.append(f'the comparison accepted {mutants[family] - rejected[family]} of {mutants[family]} {family} mutants')
print()

if failures:
    print('DIFFERENCES:')
    for failure in failures:
        print('  ' + failure)
    sys.exit(1)
print('verdict: zero live visit flips; only witness-copy and HP-14q have proxy cell flips; Lean and C# cell counts '
      'and outcomes agree on every driver case; read partitions and ordered C# paths pass the comparison, with the six '
      'recorded C#-only chases; the unmarked Lean controls differ from their C# witnesses where expected')

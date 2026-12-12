"""The without-detachment replay's Lean side and summary.

    python -I replay.py lean <out-dir> <repo-lean-dir> [--chunk N] [--workers N]
    python -I replay.py summarize <out-dir>

`lean` reads every `*.jsonl` record of <out-dir> written by the C# side that carries a Lean program (its encoded text, or
the name of a host-parent corpus definition), writes Lean drivers <out-dir>/lean/chunk-NNN.lean and runs each with
`lake env lean` from the repository's `lean` directory. Every program is run four times: today's evaluator
(`runCountedM`), the model without detachment in its two variants (`WithoutDetachmentModel`, `.none` and `.tiersOnly`),
and the owner establishment model of C1-c2 with required owners (`OwnerEstablishmentModel`, `.requiredOwners`). The
observations go to <out-dir>/lean.tsv.

`summarize` joins both sides into <out-dir>/summary.md (counts per group and class, the claims' checks, every program
that changes or disagrees) and <out-dir>/table.tsv (one row per program).
"""
import json
import os
import subprocess
import sys
from collections import Counter, OrderedDict, defaultdict
from concurrent.futures import ThreadPoolExecutor

PRELUDE = """import CoreTests.HostParentDifferential
import KatLangArityLaws.WithoutDetachmentModel
import KatLangArityLaws.OwnerEstablishmentModel
open KatLang HostParentDifferential
set_option maxRecDepth 8192

def wdPayload : Option SharedErrorPayload → String
  | some p => s!"{p.kind}[{String.intercalate "," p.names}]"
  | none => "-"

def wdOutcome : Except Error CountedResult → String
  | .ok (r, n) => s!"ok raw={neutral r} n={n}\\t-"
  | .error e => s!"err {errCategory e}\\t{wdPayload (sharedError e)}"

def wdRetention (r : KatLang.WithoutDetachmentModel.Retention) : String :=
  s!"act={r.activations} cells={r.aliasCells} props={r.propertyEntries} r1={r.r1Records} r1items={r.r1Items}"

def wdReport (id : String) (c : ProgramCase) : IO Unit := do
  let (lo, ls) := (runCountedM c.expr c.rootRows).runState EvalState.empty
  IO.println s!"WD\\t{id}\\tlive\\t{wdOutcome lo}\\t{ls.tickCounter}\\t{wdRetention (KatLang.WithoutDetachmentModel.retention ls)}"
  let (no, ns) := KatLang.WithoutDetachmentModel.modelRunCountedWithState .none c.expr c.rootRows
  IO.println s!"WD\\t{id}\\tnone\\t{wdOutcome no}\\t{ns.tickCounter}\\t{wdRetention (KatLang.WithoutDetachmentModel.retention ns)}"
  let (to, ts) := KatLang.WithoutDetachmentModel.modelRunCountedWithState .tiersOnly c.expr c.rootRows
  IO.println s!"WD\\t{id}\\ttiers\\t{wdOutcome to}\\t{ts.tickCounter}\\t{wdRetention (KatLang.WithoutDetachmentModel.retention ts)}"
  let (ro, rs) := KatLang.OwnerEstablishmentModel.modelRunCountedWithState .requiredOwners c.expr c.rootRows
  IO.println s!"WD\\t{id}\\tc2r\\t{wdOutcome ro}\\t{rs.tickCounter}\\t-"
"""

KINDS = ("live", "none", "tiers", "c2r")
MODES = ("today", "none", "tiers")
ROUTES = ("gen", "opt", "asy")


def load_records(out):
    records = []
    for name in sorted(os.listdir(out)):
        if not name.endswith(".jsonl"):
            continue
        with open(os.path.join(out, name), encoding="utf-8") as handle:
            for line in handle:
                if line.strip():
                    record = json.loads(line)
                    record["part"] = name[:-len(".jsonl")]
                    records.append(record)
    # Two test literals written on one line share their `path:line` id: the later ones are numbered, in file order.
    seen = Counter()
    for r in records:
        seen[(r["g"], r["id"])] += 1
        if seen[(r["g"], r["id"])] > 1 and r["g"] == "test-literal":
            r["id"] = f"{r['id']}#{seen[(r['g'], r['id'])]}"
            r["fam"] = r["id"]
    # The owner establishment replay lists each order of a family as its own witness (`N1p.1` … `N1p.6`, its note
    # ending "— rows A, B, C"): those are one family, each order mapped to the rows of the family's first witness.
    first_rows = {}
    for r in records:
        family, rows = oe_family(r)
        if family and r["id"].endswith(".1"):
            first_rows[(r["g"], family)] = rows
    for r in records:
        family, rows = oe_family(r)
        canonical = first_rows.get((r["g"], family)) if family else None
        if canonical and sorted(canonical) == sorted(rows) and len(set(canonical)) == len(canonical):
            r["fam"] = family
            r["ord"] = [canonical.index(row) for row in rows]
    keys = Counter((r["g"], r["id"]) for r in records)
    repeated = [k for k, n in keys.items() if n > 1]
    if repeated:
        raise ValueError(f"repeated witness ids: {repeated[:5]}")
    return records


def split_rows(line):
    rows, depth, start = [], 0, 0
    for i, c in enumerate(line):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "," and depth == 0:
            rows.append(line[start:i].strip())
            start = i + 1
    rows.append(line[start:].strip())
    return rows


def oe_family(record):
    """The owner establishment family of a witness listed per order (`N1p.3`) and its rows, or (None, None)."""
    note = record.get("note") or ""
    if record["g"] not in ("NEW", "DEFECT", "RETRY") or " — rows " not in note or "." not in record["id"] or "@" in record["id"]:
        return None, None
    prefix, _, number = record["id"].rpartition(".")
    if not number.isdigit():
        return None, None
    return prefix, split_rows(note.split(" — rows ", 1)[1])


def lean_string(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def lean_id(record):
    return record["g"] + "/" + record["id"]


HOST_LIMITS = ("LimitExceeded", "StackExhausted", "DepthExceeded", "timeout", "exception")


def lean_excluded(record):
    """Why a program with a Lean text is not run in Lean, or None. Lean has no host limits (RUN-03): a run that C#
    stops at one (`range(1, 999999999)` stopped at CollectionSizeLimitExceeded) would not stop in Lean; and a run
    C# charges more than 100,000 steps or materialized items is beyond the reach of the reference evaluator here."""
    for mode in ("today", "none", "tiers"):
        for route in ("gen", "opt", "asy"):
            r = record[mode][route]
            if any(marker in r["o"] for marker in HOST_LIMITS) and not r["o"].startswith(
                    "exception InvalidOperationException: The program contains conditional branches"):
                return "host limit or resource bound in C#: " + r["o"][:80]
            if r["s"] > 100_000 or r["m"] > 100_000:
                return f"heavy in C# (steps {r['s']}, materialized {r['m']})"
    return None


def runnable(record):
    return bool(record.get("lean") or record.get("leanName")) and not record.get("le") and lean_excluded(record) is None


def program_lines(index, record):
    if record.get("leanName"):
        name = record["leanName"]
        lines = []
    else:
        name = f"wdW{index}"
        lines = [f"def {name} : Expr := {record['lean']}"]
    reference = f"(withRootRows {name} {record['rr']})" if record.get("rr") else name
    lines.append(f"#eval wdReport {lean_string(lean_id(record))} {reference}")
    return lines


def run_chunk(path, lean_dir):
    log = path + ".log"
    with open(log, "wb") as handle:
        done = subprocess.run(["lake", "env", "lean", path], cwd=lean_dir, stdout=handle, stderr=subprocess.STDOUT)
    return path, log, done.returncode


def lean_phase(out, lean_dir, chunk, workers):
    records = [r for r in load_records(out) if runnable(r)]
    if not records or chunk < 1:
        raise ValueError("No runnable witnesses or invalid chunk size")
    drivers = os.path.abspath(os.path.join(out, "lean"))
    os.makedirs(drivers, exist_ok=True)
    chunks = []
    for start in range(0, len(records), chunk):
        part = records[start:start + chunk]
        path = os.path.join(drivers, f"chunk-{start // chunk:04d}.lean")
        with open(path, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(PRELUDE + "\n")
            for offset, r in enumerate(part):
                handle.write("\n".join(program_lines(start + offset, r)) + "\n")
        chunks.append((path, part))
    results = {}
    failed = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for path, log, code in pool.map(lambda c: run_chunk(c[0], lean_dir), chunks):
            part = dict(chunks)[path]
            with open(log, encoding="utf-8", errors="replace") as handle:
                lines = [line.rstrip("\n") for line in handle if line.startswith("WD\t")]
            expected = [(lean_id(r), kind) for r in part for kind in KINDS]
            actual = [tuple(line.split("\t")[1:3]) for line in lines]
            if code or actual != expected:
                failed.append((path, code, len(actual), len(expected)))
            results[path] = lines
            print(f"{os.path.basename(path)}: exit {code}, {len(actual)}/{len(expected)} observations", flush=True)
    with open(os.path.join(out, "lean.tsv"), "w", encoding="utf-8", newline="\n") as handle:
        for path, _ in chunks:
            for line in results.get(path, []):
                handle.write(line + "\n")
    with open(os.path.join(out, "lean-failures.txt"), "w", encoding="utf-8", newline="\n") as handle:
        for f in failed:
            handle.write("\t".join(str(x) for x in f) + "\n")
    print(f"{sum(len(v) for v in results.values())} Lean observations over {len(records)} programs; {len(failed)} failed chunks",
          flush=True)
    if failed:
        raise SystemExit("Incomplete Lean replay. See lean-failures.txt and the chunk logs.")


# ── Summary ────────────────────────────────────────────────────────────────────────────────────────────

def outcome(route):
    o = route["o"]
    if o.startswith("ok "):
        return o
    return f"{o} {route['p']}" if route.get("p") not in (None, "-") else o


def kind_of(text):
    if text.startswith("ok "):
        return "value"
    if text.startswith("err "):
        return "refusal"
    return "other"


def classify(before, after):
    if before == after:
        return "same"
    a, b = kind_of(before), kind_of(after)
    if a == "refusal" and b == "value":
        return "refusal→value"
    if a == "value" and b == "refusal":
        return "value→refusal"
    if a == "value" and b == "value":
        return "value→other value"
    if a == "refusal" and b == "refusal":
        return "refusal→other refusal"
    return f"{a}→{b}"


def full_outcome(record, mode):
    """The mode's outcome with the representative route's formatted diagnostic: two refusals are the same refusal only
    when their kind, payload and diagnostic text agree (a refusal at another row or with another frame is another one)."""
    text = mode_outcome(record, mode)
    if text.startswith("err "):
        return text + " :: " + (rep(record, mode).get("e") or "")
    return text


def charges(route):
    return (route["s"], route["c"], route["d"], route["m"])


# A program holding a deferred module region runs on the asynchronous route only: the synchronous entries refuse it
# before evaluation, by design (evaluator-and-hosting.md § Source loading and deferred modules).
DEFERRED_SYNC = "exception InvalidOperationException: The program contains conditional branches whose module dependencies"


def routes_of(record, mode):
    """The routes that evaluate the program: all three, or only the asynchronous twin for a deferred-region program."""
    if all(record[mode][r]["o"].startswith(DEFERRED_SYNC) for r in ("gen", "opt")):
        return ("asy",)
    return ROUTES


def rep(record, mode):
    """The representative route of a mode: the generic route, or the asynchronous one for a deferred-region program."""
    return record[mode][routes_of(record, mode)[0]]


def mode_outcome(record, mode):
    """The mode's outcome if its routes agree on outcome and payload, otherwise a disagreement marker."""
    routes = record[mode]
    names = routes_of(record, mode)
    texts = {outcome(routes[r]) for r in names}
    if len(texts) == 1:
        return next(iter(texts))
    return "ROUTES-DISAGREE " + " / ".join(outcome(routes[r]) for r in names)


def effects(record, mode, route="gen"):
    r = record[mode][route]
    return r["t"], r["rd"]


def lean_table(out, records):
    table = {}
    path = os.path.join(out, "lean.tsv")
    failures = os.path.join(out, "lean-failures.txt")
    if os.path.exists(failures) and os.path.getsize(failures):
        raise ValueError("A Lean driver failed. See lean-failures.txt.")
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            parts = line.rstrip("\n").split("\t")
            if len(parts) != 7 or parts[0] != "WD":
                raise ValueError(f"malformed Lean observation: {line[:120]}")
            _, wid, kind, neutral, payload, ticks, retention = parts
            if (wid, kind) in table:
                raise ValueError(f"duplicate Lean observation: {wid} {kind}")
            if kind in ("none", "tiers") and not retention.endswith(" r1=0 r1items=0"):
                raise ValueError(f"unexpected R-1 state: {wid} {kind} {retention}")
            text = neutral if neutral.startswith("ok ") else (f"{neutral} {payload}" if payload != "-" else neutral)
            table[(wid, kind)] = (text, ticks, retention)
    expected = {(lean_id(r), kind) for r in records if runnable(r) for kind in KINDS}
    if not expected or expected != table.keys():
        raise ValueError(f"incomplete or unexpected Lean observations: {sorted(expected ^ table.keys())[:5]}")
    return table


def check_counterexample(records, lean):
    """Verify both orders of the two host counterexamples and the ordinary-source control independently."""
    x, y = ("err unknownName unknownName[" + name + "]" for name in ("x", "y"))
    q, pair = "err localOnlyProperty localOnlyProperty[Q,captured]", "ok raw=S[2, 2] n=2"
    # C# today / none / tiers, then Lean required owners. Lean live and tiers differ from C# on the alias.
    expected = {
        "HP/HP-18a": (x, "ok raw=S[1, 1] n=1", x, x),
        "C5/Free": (x, "ok raw=S[7, 7] n=2", x, x),
        "C5/Free@2.1": (x, "ok raw=S[9, 9] n=2", x, x),
        "DE/RunScopedReader": (y, "ok raw=S[S[6, 6], S[10, 6]] n=2", y, y),
        "DE/RunScopedReader@2.1": (y, "ok raw=S[S[10, 10], S[6, 10]] n=2", y, y),
        "DEFECT/D2.1": (pair, pair, pair, q),
        "DEFECT/D2.2": (y, pair, pair, q),
    }
    if {lean_id(r) for r in records} != expected.keys():
        raise ValueError("Counterexample replay is missing a witness or has unexpected inputs")
    for r in records:
        wid = lean_id(r)
        today, none, tiers, required = expected[wid]
        if r.get("today2") != r["today"]:
            raise ValueError(f"unstable baseline for {wid}")
        for mode, value in zip(MODES, (today, none, tiers)):
            observations = [r[mode][route] for route in ROUTES]
            if any(outcome(a) != value or a["t"] or a["rd"] or min(charges(a)) < 0 for a in observations):
                raise ValueError(f"unexpected C# outcome, effects or charges for {wid} {mode}")
            if len({(a.get("e"), charges(a)) for a in observations}) != 1:
                raise ValueError(f"inconsistent route diagnostics or charges for {wid} {mode}")
        if wid.startswith("DE/"):
            today = tiers = none
        for kind, value in zip(KINDS, (today, none, tiers, required)):
            if lean[wid, kind][:2] != (value, "0"):
                raise ValueError(f"unexpected Lean outcome or ticks for {wid} {kind}")
        if wid.startswith(("C5/", "DE/")):
            baseline, candidate = (((2, 3, 2, 0), (4, 6, 2, 2)) if wid.startswith("C5/")
                                   else ((7, 28, 4, 0), (12, 61, 4, 6)))
            if tuple(charges(rep(r, m)) for m in MODES) != (baseline, candidate, baseline):
                raise ValueError(f"charges differ from the report for {wid}")
    print("Confirmed both effect-free C1/C4 counterexamples and their charges, HP-18a and both D2 orders (7 programs).")


RESOURCE = ("evaluationStackExhausted", "evaluationDepthExceeded", "evaluationStepLimitExceeded", "timeout")


def resource_bound(text):
    """An outcome a host limit decides (the stack backstop, the depth or step limit, the probe's timeout): it can differ
    between runs and routes with the host stack and the machine's load, never with the rule."""
    return any(marker in text for marker in RESOURCE)


def split_items(raw):
    """The top-level items of a neutral `S[...]` value, or None when the value is not a sequence."""
    if not raw.startswith("S[") or not raw.endswith("]"):
        return None
    body, items, depth, start = raw[2:-1], [], 0, 0
    for i, c in enumerate(body):
        if c in "[":
            depth += 1
        elif c == "]":
            depth -= 1
        elif c == "," and depth == 0:
            items.append(body[start:i].strip())
            start = i + 1
    items.append(body[start:].strip())
    return items


def unpermute_text(record, text):
    """A neutral `ok raw=... n=k` outcome's row values in their ORIGINAL order, or the text itself."""
    order = record.get("ord") or list(range(record.get("rows", 1)))
    if not order or not text.startswith("ok raw="):
        return text
    raw = text[len("ok raw="):text.rfind(" n=")]
    items = split_items(raw) if len(order) > 1 else [raw]
    if items is None or len(items) != len(order):
        return text
    values = [None] * len(order)
    for position, original in enumerate(order):
        values[original] = items[position]
    return "rows " + " | ".join(values)


def effect_bearing(members):
    texts = " ".join((m.get("src") or "") + (m.get("lean") or "") for m in members)
    return "tick" in texts or "Random" in texts or "random" in texts


def unpermute(record, mode):
    """The rows' values in their ORIGINAL order (for an order variant), or None when the run failed or is not row-split."""
    route = rep(record, mode)
    rows = route.get("r")
    if not route["o"].startswith("ok ") or rows is None:
        return None
    order = record.get("ord")
    if not order:
        return tuple(rows)
    values = [None] * len(rows)
    for position, original in enumerate(order):
        values[original] = rows[position]
    return tuple(values)


def order_dependencies(members, lean):
    """Compare readers within each engine. In particular, Lean live and tiers can disagree with C#."""
    if len(members) < 2:
        return
    for mode in MODES:
        seen = set()
        for r in members:
            text = mode_outcome(r, mode)
            if not resource_bound(text):
                values = unpermute(r, mode)
                seen.add(values if values is not None else text)
        if len(seen) > 1:
            yield "C# " + mode
    for kind in KINDS:
        if all((lean_id(r), kind) in lean for r in members):
            seen = {unpermute_text(r, lean[lean_id(r), kind][0]) for r in members}
            if len(seen) > 1:
                yield "Lean " + kind


def summarize_phase(out):
    records = load_records(out)
    lean = lean_table(out, records)
    if any(r["part"] == "counterexample" for r in records):
        check_counterexample(records, lean)
    counts = Counter()
    by_group = defaultdict(Counter)
    lines = []
    rows_tsv = []
    stability = []
    route_disagreements = []
    c3 = []
    c2_counter = []
    lean_disagreements = []
    tiers_vs_none = []
    resource_bound_records = []
    forced_trees = []
    boundary_disagreements = []
    families = defaultdict(list)
    for r in records:
        today, none, tiers = (mode_outcome(r, m) for m in MODES)
        k_none = classify(full_outcome(r, "today"), full_outcome(r, "none"))
        k_tiers = classify(full_outcome(r, "today"), full_outcome(r, "tiers"))
        resource = resource_bound(today + " " + none + " " + tiers)
        lid = lean_id(r)
        live = lean.get((lid, "live"))
        lnone = lean.get((lid, "none"))
        ltiers = lean.get((lid, "tiers"))
        c2r = lean.get((lid, "c2r"))
        agree_today = "n/a" if live is None else ("yes" if live[0] == today and str(rep(r, "today")["t"]) == live[1] else "NO")
        agree_none = "n/a" if lnone is None else ("yes" if lnone[0] == none and str(rep(r, "none")["t"]) == lnone[1] else "NO")
        agree_tiers = "n/a" if ltiers is None else ("yes" if ltiers[0] == tiers and str(rep(r, "tiers")["t"]) == ltiers[1] else "NO")
        if "NO" in (agree_today, agree_none, agree_tiers):
            # A difference the same in every mode is the engines' existing boundary (Lean has no Math or host surface
            # and Int numerics), independent of detachment; only a mode-dependent one belongs to this comparison.
            same_everywhere = (agree_today, agree_none, agree_tiers) == ("NO", "NO", "NO") and today == none == tiers \
                and live and lnone and ltiers and live[0] == lnone[0] == ltiers[0]
            (boundary_disagreements if same_everywhere else lean_disagreements).append((r, today, none, tiers, live, lnone, ltiers))
        by_group[r["g"]][(k_none, k_tiers)] += 1
        counts[k_none] += 1
        if r.get("today2") and json.dumps(r["today2"], sort_keys=True) != json.dumps(r["today"], sort_keys=True):
            stability.append(r)
        for m in MODES:
            if not resource and ("ROUTES-DISAGREE" in mode_outcome(r, m)
                                 or len({(r[m][x].get("e"), effects(r, m, x), charges(r[m][x])) for x in routes_of(r, m)}) != 1):
                route_disagreements.append((r, m))
        # C3: a program that keeps its outcome must keep its ticks, draws and charges (per route).
        if resource:
            resource_bound_records.append(r)
        if k_none == "same" and not resource:
            for route in routes_of(r, "today"):
                a, b = r["today"][route], r["none"][route]
                if (a["t"], a["rd"]) != (b["t"], b["rd"]) or charges(a) != charges(b):
                    c3.append((r, route, a, b))
        if k_none in ("value→refusal", "value→other value") and not resource:
            c2_counter.append((r, today, none))
        if r.get("twin"):
            forced_trees.append(r)
        if full_outcome(r, "none") != full_outcome(r, "tiers") and not resource:
            tiers_vs_none.append((r, none, tiers))
        families[(r["g"], r["fam"])].append(r)
        rows_tsv.append("\t".join(str(x) for x in (
            r["g"], r["id"], r["fam"], today, rep(r, "today")["t"], rep(r, "today")["rd"], none, rep(r, "none")["t"],
            tiers, k_none, k_tiers, live[0] if live else "-", lnone[0] if lnone else "-", ltiers[0] if ltiers else "-",
            c2r[0] if c2r else "-", agree_today, agree_none, agree_tiers)).replace("\n", " "))

    # C4: every order of a family must give the same per-row outcome (values un-permuted; a failure compared whole).
    order_dependent = {"C# " + m: [] for m in MODES}
    order_dependent.update({"Lean " + k: [] for k in KINDS})
    for (group, fam), members in families.items():
        for policy in order_dependencies(members, lean):
            order_dependent[policy].append((group, fam, members))

    with open(os.path.join(out, "table.tsv"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("group\tid\tfamily\ttoday\tticks\tdraws\tnone\tticks\ttiers\ttoday→none\ttoday→tiers\tlean live\tlean none"
                     "\tlean tiers\tlean c2+req\tC#=Lean today\tC#=Lean none\tC#=Lean tiers\n")
        handle.write("\n".join(rows_tsv) + "\n")

    def src(r):
        return ("\n```katlang\n" + r["src"].rstrip("\n") + "\n```\n") if r.get("src") else ""

    with open(os.path.join(out, "summary.md"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write(f"{len(records)} programs; {sum(1 for r in records if runnable(r))} with a Lean program; "
                     f"{len(lean) // 4 if lean else 0} run in Lean.\n\n")
        handle.write("## today → none, today → tiers, by group\n\n| Group | today→none | today→tiers | Programs |\n| --- | --- | --- | --- |\n")
        for group in sorted(by_group):
            for (kn, kt), n in sorted(by_group[group].items()):
                handle.write(f"| {group} | {kn} | {kt} | {n} |\n")
        handle.write(f"\n## C2: value → refusal or value → other value under none ({len(c2_counter)})\n\n")
        for r, a, b in c2_counter:
            handle.write(f"### {r['g']} {r['id']}\n\n- today: `{a}`\n- none: `{b}`\n{src(r)}\n")
        handle.write(f"\n## C3: same outcome, different ticks, draws or charges ({len(c3)})\n\n")
        for r, route, a, b in c3:
            handle.write(f"- {r['g']} {r['id']} [{route}]: ticks {a['t']}→{b['t']}, draws {a['rd']}→{b['rd']}, "
                         f"charges {charges(a)}→{charges(b)}\n")
        for policy, dependent in order_dependent.items():
            engine, mode = policy.split()
            handle.write(f"\n## C4: order-dependent families under {policy} ({len(dependent)})\n\n")
            for group, fam, members in dependent:
                flag = "effects (tick or Random)" if effect_bearing(members) else "NO EFFECT IN THE SOURCE"
                handle.write(f"### {group} {fam} ({len(members)} orders) — {flag}\n\n")
                for r in members:
                    if engine == "Lean":
                        value, ticks, _ = lean[lean_id(r), mode]
                    else:
                        value, ticks = mode_outcome(r, mode), rep(r, mode)["t"]
                    text = unpermute_text(r, value)
                    handle.write(f"- {r['id']}: `{text}` ticks {ticks}\n")
                handle.write(src(members[0]) + "\n")
        handle.write(f"\n## none ≠ tiers ({len(tiers_vs_none)})\n\n")
        for r, a, b in tiers_vs_none:
            handle.write(f"- {r['g']} {r['id']}: none `{a}`, tiers `{b}`\n")
        handle.write(f"\n## C5: forced-exported trees against their correctly classified twin, under none ({len(forced_trees)})\n\n")
        c5 = Counter()
        for r in forced_trees:
            twin = r["twin"]
            forced_none, twin_none = mode_outcome(r, "none"), mode_outcome(twin, "none")
            forced_tiers = mode_outcome(r, "tiers")
            if forced_none == twin_none:
                kind = "same as the correctly classified program"
            elif kind_of(forced_none) == "value" and kind_of(twin_none) == "refusal":
                kind = "VALUE where the correct classification refuses"
            elif kind_of(forced_none) == "refusal" and kind_of(twin_none) == "value":
                kind = "refusal where the correct classification has a value"
            elif kind_of(forced_none) == "value" and kind_of(twin_none) == "value":
                kind = "DIFFERENT VALUE"
            else:
                kind = "another refusal"
            c5[kind] += 1
            if kind != "same as the correctly classified program":
                handle.write(f"- {r['id']} ({r.get('note')}): {kind}: forced none `{forced_none}` (tiers `{forced_tiers}`, "
                             f"today `{mode_outcome(r, 'today')}`); correct none `{twin_none}` (today `{mode_outcome(twin, 'today')}`)\n")
        handle.write("\n" + "".join(f"- {k}: {n}\n" for k, n in sorted(c5.items())))
        handle.write(f"\n## Resource-bound outcomes (host stack, depth, steps or the probe's timeout) ({len(resource_bound_records)})\n\n")
        for r in resource_bound_records:
            handle.write(f"- {r['g']} {r['id']}: today `{mode_outcome(r, 'today')}`, none `{mode_outcome(r, 'none')}`, "
                         f"tiers `{mode_outcome(r, 'tiers')}`, detachment points today {rep(r, 'today')['dp']}\n")
        handle.write(f"\n## Route disagreements within a mode ({len(route_disagreements)})\n\n")
        for r, m in route_disagreements:
            handle.write(f"- {r['g']} {r['id']} [{m}]: " + " / ".join(
                f"{x}: {outcome(r[m][x])} t={r[m][x]['t']} rd={r[m][x]['rd']}" for x in routes_of(r, m)) + "\n")
        handle.write(f"\n## Unstable today (second today run differs) ({len(stability)})\n\n")
        for r in stability:
            handle.write(f"- {r['g']} {r['id']}\n")
        handle.write(f"\n## C# / Lean differences that are the same in every mode (the engines' boundary) ({len(boundary_disagreements)})\n\n")
        for r, today, none, tiers, live, lnone, ltiers in boundary_disagreements:
            handle.write(f"- {r['g']} {r['id']}: C# `{today}`; Lean `{live[0]}`\n")
        handle.write(f"\n## C# / Lean disagreements that depend on the mode ({len(lean_disagreements)})\n\n")
        for r, today, none, tiers, live, lnone, ltiers in lean_disagreements:
            handle.write(f"### {r['g']} {r['id']}\n\n- C# today `{today}` t={r['today']['gen']['t']}; Lean live `{live}`\n"
                         f"- C# none `{none}` t={r['none']['gen']['t']}; Lean none `{lnone}`\n"
                         f"- C# tiers `{tiers}` t={r['tiers']['gen']['t']}; Lean tiers `{ltiers}`\n{src(r)}\n")
        handle.write("\n## Every program that changes under none\n\n")
        for r in records:
            today, none = mode_outcome(r, "today"), mode_outcome(r, "none")
            if today != none:
                c2r = lean.get((lean_id(r), "c2r"), ("-",))[0]
                handle.write(f"- {r['g']} {r['id']}: today `{today}` → none `{none}` (tiers `{mode_outcome(r, 'tiers')}`, "
                             f"c2+req `{c2r}`)\n")
    c4 = ", ".join(f"{policy} {len(dependent)}" for policy, dependent in order_dependent.items())
    print(f"wrote summary.md and table.tsv: {len(records)} programs; today→none {dict(counts)}; "
          f"C2 counterexamples {len(c2_counter)}; C3 {len(c3)}; C4 {c4}; "
          f"none≠tiers {len(tiers_vs_none)}; route disagreements {len(route_disagreements)}; unstable {len(stability)}; "
          f"C#/Lean mode-dependent disagreements {len(lean_disagreements)}, boundary differences {len(boundary_disagreements)}",
          flush=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    if len(sys.argv) >= 4 and sys.argv[1] == "lean":
        args = sys.argv[4:]
        chunk = int(args[args.index("--chunk") + 1]) if "--chunk" in args else 25
        workers = int(args[args.index("--workers") + 1]) if "--workers" in args else 1
        lean_phase(sys.argv[2], sys.argv[3], chunk, workers)
    elif len(sys.argv) == 3 and sys.argv[1] == "summarize":
        summarize_phase(sys.argv[2])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()

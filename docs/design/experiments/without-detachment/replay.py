"""The without-detachment replay's Lean side and summary.

    python -I replay.py lean <out-dir> <repo-lean-dir> [--chunk N] [--workers N]
    python -I replay.py summarize <out-dir>

`lean` reads every `*.jsonl` record of <out-dir> written by the C# side that carries a Lean program (its encoded text, or
the name of a host-parent corpus definition), writes Lean drivers <out-dir>/lean/chunk-NNN.lean and runs each with
`lake env lean` from the repository's `lean` directory. Every program is run five times: today's evaluator
(`runCountedM`), the model without detachment in its three variants (`WithoutDetachmentModel`, `.none`, `.tiersOnly` and
`.freshContext`, owner decision B1 (ii)), and the owner establishment model of C1-c2 with required owners
(`OwnerEstablishmentModel`, `.requiredOwners`). The observations go to <out-dir>/lean.tsv.

`summarize` joins both sides into <out-dir>/summary.md (counts per group and class, the claims' checks, every program
that changes or disagrees; first the five conditions of B1 (ii), `fresh` against `tiers`) and <out-dir>/table.tsv (one
row per program).
"""
import hashlib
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
  let (fo, fs) := KatLang.WithoutDetachmentModel.modelRunCountedWithState .freshContext c.expr c.rootRows
  IO.println s!"WD\\t{id}\\tfresh\\t{wdOutcome fo}\\t{fs.tickCounter}\\t{wdRetention (KatLang.WithoutDetachmentModel.retention fs)}"
  let (ro, rs) := KatLang.OwnerEstablishmentModel.modelRunCountedWithState .requiredOwners c.expr c.rootRows
  IO.println s!"WD\\t{id}\\tc2r\\t{wdOutcome ro}\\t{rs.tickCounter}\\t-"
"""

KINDS = ("live", "none", "tiers", "fresh", "c2r")
MODES = ("today", "none", "tiers", "fresh")
# The Lean observation of each C# mode.
LEAN_OF = {"today": "live", "none": "none", "tiers": "tiers", "fresh": "fresh"}
# Programs that are source text through the front end (the HP corpus's classified trees are the front end's own tree).
SOURCE_KINDS = ("source", "classified")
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
    for mode in MODES:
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
            if kind in ("none", "tiers", "fresh") and not retention.endswith(" r1=0 r1items=0"):
                raise ValueError(f"unexpected R-1 state: {wid} {kind} {retention}")
            text = neutral if neutral.startswith("ok ") else (f"{neutral} {payload}" if payload != "-" else neutral)
            table[(wid, kind)] = (text, ticks, retention)
    expected = {(lean_id(r), kind) for r in records if runnable(r) for kind in KINDS}
    if not expected or expected != table.keys():
        raise ValueError(f"incomplete or unexpected Lean observations: {sorted(expected ^ table.keys())[:5]}")
    return table


def check_counterexample(records, lean):
    """Verify both orders of the two host counterexamples and the ordinary-source control independently, in every C#
    mode and every Lean policy, and the five-way expectation of B1 (ii): `fresh` refuses RunScopedReader with
    UnknownName(y) in both orders and both engines, and keeps the free-name trees refused."""
    x, y = ("err unknownName unknownName[" + name + "]" for name in ("x", "y"))
    q, pair = "err localOnlyProperty localOnlyProperty[Q,captured]", "ok raw=S[2, 2] n=2"
    shared, shared_rev = "ok raw=S[S[6, 6], S[10, 6]] n=2", "ok raw=S[S[10, 10], S[6, 10]] n=2"
    # C# today / none / tiers / fresh, then Lean live / none / tiers / fresh / required owners.
    expected = {
        "HP/HP-18a": ((x, "ok raw=S[1, 1] n=1", x, x), (x, "ok raw=S[1, 1] n=1", x, x, x)),
        "HP/HP-18a@rev": ((x, "ok raw=S[2, 2] n=1", x, x), (x, "ok raw=S[2, 2] n=1", x, x, x)),
        "C5/Free": ((x, "ok raw=S[7, 7] n=2", x, x), (x, "ok raw=S[7, 7] n=2", x, x, x)),
        "C5/Free@2.1": ((x, "ok raw=S[9, 9] n=2", x, x), (x, "ok raw=S[9, 9] n=2", x, x, x)),
        "DE/RunScopedReader": ((y, shared, y, y), (shared, shared, shared, y, y)),
        "DE/RunScopedReader@2.1": ((y, shared_rev, y, y), (shared_rev, shared_rev, shared_rev, y, y)),
        "DEFECT/D2.1": ((pair, pair, pair, pair), (pair, pair, pair, pair, q)),
        "DEFECT/D2.2": ((y, pair, pair, pair), (y, pair, pair, pair, q)),
    }
    ids = {lean_id(r) for r in records}
    if expected.keys() != ids:
        raise ValueError("Counterexample replay is missing a witness or has unexpected inputs")
    for r in records:
        wid = lean_id(r)
        csharp, leans = expected[wid]
        if r.get("today2") != r["today"]:
            raise ValueError(f"unstable baseline for {wid}")
        for mode, value in zip(MODES, csharp):
            observations = [r[mode][route] for route in ROUTES]
            if any(outcome(a) != value or a["t"] or a["rd"] or min(charges(a)) < 0 for a in observations):
                raise ValueError(f"unexpected C# outcome, effects or charges for {wid} {mode}: {[outcome(a) for a in observations]}")
            if len({(a.get("e"), charges(a)) for a in observations}) != 1:
                raise ValueError(f"inconsistent route diagnostics or charges for {wid} {mode}")
        for kind, value in zip(KINDS, leans):
            if lean[wid, kind][:2] != (value, "0"):
                raise ValueError(f"unexpected Lean outcome or ticks for {wid} {kind}: {lean[wid, kind][:2]}")
        if full_outcome(r, "fresh") != full_outcome(r, "tiers") and wid not in ("DE/RunScopedReader", "DE/RunScopedReader@2.1"):
            raise ValueError(f"fresh and tiers differ in C# for {wid}")
        if wid.startswith(("C5/", "DE/")) and charges(rep(r, "fresh")) != charges(rep(r, "tiers")):
            raise ValueError(f"fresh and tiers charge differently for {wid}")
    print("Confirmed both effect-free C1/C4 counterexamples, HP-18a and both D2 orders in every mode and policy "
          f"({len(records)} programs); charges (steps, checkpoints, depth, materialized) by mode: "
          + "; ".join(f"{lean_id(r)} " + " ".join(f"{m}={charges(rep(r, m))}" for m in MODES) for r in records))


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


def unpermute_text(record, text, width=None):
    """A neutral `ok raw=... n=k` outcome's reader-row values in their ORIGINAL order, or the text itself. `width` is the
    family's number of reader rows: a reversed host tree can permute the rows of the root's one value
    (`WithoutDetachment.Reversed`), so a member without an order list is split into that many rows too."""
    order = record.get("ord") or list(range(width or record.get("rows", 1)))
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


def family_width(members):
    """The number of reader rows a family's orders permute: its longest order list, or else its root rows."""
    return max((len(m["ord"]) for m in members if m.get("ord")), default=0) or max(m.get("rows", 1) for m in members)


def effect_bearing(members, policy, lean):
    """Only effects observed in this engine and mode count. Lean has no random stream."""
    engine, mode = policy.split()
    if engine == "Lean":
        return any(int(lean[lean_id(m), mode][1]) > 0 for m in members)
    return any(m[mode][route]["t"] > 0 or m[mode][route]["rd"] > 0 for m in members for route in routes_of(m, mode))


def reaches_exported(members):
    """Whether some member of a family starts an exported calculation: a detachment point (`Evaluator.DetachedEvaluation`,
    counted in every mode before the mode decides anything) on some route in some mode."""
    return any(m[mode][route]["dp"] > 0 for m in members for mode in MODES for route in ROUTES)


def same_in_every_mode(policy, members, lean):
    """Compare each order across the four modes of one engine. Only some members have Lean observations."""
    engine, _ = policy.split()
    if engine == "C#":
        return all(len({mode_outcome(r, m) for m in MODES}) == 1 for r in members)
    return all(len({lean[lean_id(r), LEAN_OF[m]][0] for m in MODES}) == 1
               for r in members if (lean_id(r), "live") in lean)


def unpermute(record, mode):
    """The rows' values in their ORIGINAL order (for an order variant), or None when the run failed or is not row-split."""
    route = rep(record, mode)
    rows = route.get("r")
    if not route["o"].startswith("ok ") or rows is None:
        return None
    order = record.get("ord")
    if not order:
        return tuple(rows)
    if len(order) != len(rows):
        return None
    values = [None] * len(rows)
    for position, original in enumerate(order):
        values[original] = rows[position]
    return tuple(values)


def member_text(record, mode, width):
    """One family member's C# outcome in a form comparable across orders: its reader rows in their original order, or
    its outcome (a failure is compared by kind and shared payload)."""
    text = mode_outcome(record, mode)
    values = unpermute(record, mode)
    if values is not None and width == record.get("rows", 1):
        return "rows " + " | ".join(values)
    return unpermute_text(record, text, width)


def order_dependencies(members, lean):
    """Compare readers within each engine. In particular, Lean live and tiers can disagree with C#."""
    if len(members) < 2:
        return
    width = family_width(members)
    for mode in MODES:
        seen = set()
        for r in members:
            text = mode_outcome(r, mode)
            if not resource_bound(text):
                seen.add(member_text(r, mode, width))
        if len(seen) > 1:
            yield "C# " + mode
    for kind in KINDS:
        if all((lean_id(r), kind) in lean for r in members):
            seen = {unpermute_text(r, lean[lean_id(r), kind][0], width) for r in members}
            if len(seen) > 1:
                yield "Lean " + kind


def route_key(route):
    """Everything a route records that condition 1 of B1 (ii) compares: outcome, payload, diagnostic, effects, charges."""
    return (route["o"], route.get("p"), route.get("e"), route["t"], route["rd"]) + charges(route)


def retention_counts(text):
    """The Lean retention line `act=… cells=… props=… r1=… r1items=…` as a dict of ints, or {} when absent."""
    counts = {}
    for part in (text or "").split():
        name, _, value = part.partition("=")
        if value.lstrip("-").isdigit():
            counts[name] = int(value)
    return counts


def lean_agrees(lean, r, mode):
    found = lean.get((lean_id(r), LEAN_OF[mode]))
    if found is None:
        return "n/a"
    return "yes" if found[0] == mode_outcome(r, mode) and str(rep(r, mode)["t"]) == found[1] else "NO"


FREE_NAME_TREES = ("C5/Free", "C5/Free@2.1", "C5/C5-host-free-exported", "C5/C5-host-free-exported@rev",
                   "C5/C5-host-free-invoked", "C5/C5-host-free-invoked@rev", "HP/HP-18a", "HP/HP-18a@rev",
                   "HP/HP-18b", "HP/HP-18b@rev")


# Fingerprint of the 184 differences in the 2026-12-12 survey (§3). Compare programs and observations, since a
# disagreement in every mode could also be new. A test literal can move within its file. Keep duplicates.
DECEMBER_12_BOUNDARY = "adce516e01fceb177df388ac06685e06955598dec34d6eb652d80774df2757ff"


def boundary_fingerprint(boundary, lean):
    rows = []
    for r in boundary:
        name = r["id"].rsplit(":", 1)[0] if r["g"] == "test-literal" else r["id"]
        rows.append((r["g"], name, (r.get("src") or "").replace("\r\n", "\n"), mode_outcome(r, "today"),
                     str(rep(r, "today")["t"]), *lean[lean_id(r), "live"][:2]))
    return hashlib.sha256(json.dumps(sorted(rows), separators=(",", ":")).encode()).hexdigest()


def same_disagreement(r, lean):
    """A candidate for the historical boundary, subject to the separate fingerprint comparison."""
    csharp = {(mode_outcome(r, m), rep(r, m)["t"]) for m in MODES}
    leans = {lean[lean_id(r), LEAN_OF[m]][:2] for m in MODES}
    return len(csharp) == len(leans) == 1


def fresh_conditions(records, lean, families, plain_counts):
    """The five conditions of owner decision B1 (ii) (an exported calculation also starts in a fresh binding context),
    `fresh` against `tiers`, and the facts task 2 needs: the host-built, forced and captured trees whose outcome
    differs, and the programs whose charges or Lean retention differ. Returns (markdown lines, verdicts, notes)."""
    out = []
    verdicts = OrderedDict()
    notes = {}

    # 1. Source programs keep their tiers outcome, diagnostic, ticks, draws and charges on every route.
    compared = 0
    resource_noise = []
    cond1 = []
    lean_changes = []
    for r in records:
        if r.get("kind", "source") not in SOURCE_KINDS:
            continue
        compared += 1
        keys = [(route, route_key(r["tiers"][route]), route_key(r["fresh"][route])) for route in ROUTES]
        diffs = [(route, a, b) for route, a, b in keys if a != b]
        if diffs and all(resource_bound(a[0]) or resource_bound(b[0]) for _, a, b in diffs):
            resource_noise.append((r, diffs))
        elif diffs:
            cond1.append((r, diffs))
        if (lean_id(r), "fresh") in lean:
            lt, lf = (lean[lean_id(r), k][:2] for k in ("tiers", "fresh"))
            if lt != lf:
                lean_changes.append((lean_id(r), lt, lf))
    plain_total = sum(plain_counts.values())
    verdicts["1"] = not cond1 and not lean_changes
    out.append("### Condition 1: every source program keeps its `tiers` outcome, diagnostic, ticks, draws and charges\n")
    out.append(f"{compared} full records of source programs compared on every route; {len(cond1)} differ "
               f"(plus {len(resource_noise)} whose difference is a host limit or timeout). The {plain_total} compressed "
               "corpus programs reached no detachment point and are identical in all four modes on every route by "
               "construction (the probe compresses only such a program). "
               f"Lean source outcomes or ticks changed in {len(lean_changes)} comparable programs.\n")
    for wid, lt, lf in lean_changes:
        out.append(f"- **Lean {wid}**: tiers `{lt}` → fresh `{lf}`")
    for r, diffs in cond1:
        out.append(f"- **{r['g']} {r['id']}** ({r.get('kind', 'source')}): tiers `{mode_outcome(r, 'tiers')}` → fresh "
                   f"`{mode_outcome(r, 'fresh')}`; " + "; ".join(
                       f"[{route}] t/rd {a[3]}/{a[4]}→{b[3]}/{b[4]}, charges {a[5:]}→{b[5:]}" for route, a, b in diffs))
    for r, diffs in resource_noise:
        out.append(f"- host limit or timeout only: {r['g']} {r['id']}: tiers `{mode_outcome(r, 'tiers')}`, fresh "
                   f"`{mode_outcome(r, 'fresh')}`")
    out.append("")

    # 2. RunScopedReader with F.P forced exported is UnknownName(y) in both orders and both engines. Only the FORCED
    # tree counts: the detached test class also evaluates `RunScopedReader_CorrectlyClassified_…`, the correctly
    # classified twin, which is refused at the local-only P by design.
    y = "err unknownName unknownName[y]"
    candidates = [r for r in records if r["g"] == "DE" and r.get("kind") == "forced"
                  and (r["id"].startswith("RunScopedReader") or "B = F.P + 0" in (r.get("src") or ""))]
    cond2 = []
    for r in candidates:
        lf = lean.get((lean_id(r), "fresh"), ("-",))[0]
        ok = mode_outcome(r, "fresh") == y and lf == y
        cond2.append((r, ok, lf))
    orders = {tuple(r.get("ord") or ()) for r, _, _ in cond2}
    verdicts["2"] = orders == {(), (1, 0)} and all(ok for _, ok, _ in cond2)
    out.append("### Condition 2: `RunScopedReader` with `F.P` forced exported is `UnknownName(y)` in both orders and both engines\n")
    for r, ok, lf in cond2:
        out.append(f"- {r['g']} {r['id']} (order {r.get('ord') or 'as written'}): C# fresh `{mode_outcome(r, 'fresh')}` "
                   f"(tiers `{mode_outcome(r, 'tiers')}`), Lean fresh `{lf}` (Lean tiers "
                   f"`{lean.get((lean_id(r), 'tiers'), ('-',))[0]}`){'' if ok else ' — **FAILS**'}")
    if not cond2:
        out.append("- not in this replay (the counterexample phase and the DE capture carry it)")
    out.append("")

    # 3. The free-name trees and HP-18a stay refused, as under tiers.
    cond3 = []
    for r in records:
        if lean_id(r) not in FREE_NAME_TREES:
            continue
        tiers, fresh = mode_outcome(r, "tiers"), mode_outcome(r, "fresh")
        lt, lf = (lean.get((lean_id(r), k), ("-",))[0] for k in ("tiers", "fresh"))
        ok = fresh == tiers == lf == lt == "err unknownName unknownName[x]"
        cond3.append((r, ok, tiers, fresh, lt, lf))
    needed = set(FREE_NAME_TREES)
    if any(r["part"] == "counterexample" for r in records):
        needed = {wid for wid in needed if wid.startswith(("C5/Free", "HP/HP-18a"))}
    else:
        needed -= {"C5/Free", "C5/Free@2.1"}
    missing = needed - {lean_id(r) for r, *_ in cond3}
    verdicts["3"] = not missing and all(ok for r, ok, *_ in cond3)
    out.append("### Condition 3: the free-name trees and HP-18a stay refused, as under `tiers`\n")
    if missing:
        out.append("- Missing witnesses: " + ", ".join(sorted(missing)))
    for r, ok, tiers, fresh, lt, lf in cond3:
        out.append(f"- {r['g']} {r['id']}: C# tiers `{tiers}`, fresh `{fresh}`; Lean tiers `{lt}`, fresh `{lf}`"
                   f"{'' if ok else ' — **FAILS**'}")
    out.append("")

    # 4. No family that starts an exported calculation is order-dependent without an effect, in either engine (host
    # trees reversed too). The owner read the condition as a test of the rule (2026-12-13). A family that starts no
    # exported calculation is outside the rule's reach: it is counted and listed as a limit of the host contract, and
    # it fails the condition only if a mode changes one of its outcomes.
    dependent = {p: [] for p in ("C# fresh", "Lean fresh", "C# tiers", "Lean tiers")}
    for (group, fam), members in families.items():
        for policy in order_dependencies(members, lean):
            if policy in dependent:
                dependent[policy].append((group, fam, members))
    without = {p: [(g, f, m) for g, f, m in d if not effect_bearing(m, p, lean)] for p, d in dependent.items()}
    outside = {key for key, members in families.items() if len(members) > 1 and not reaches_exported(members)}
    as_written = {(g, f) for policy in ("C# fresh", "Lean fresh") for g, f, _ in without[policy]}
    # Compare modes independently of order dependence. A changed fresh outcome can make the two orders agree.
    changed = {key for key in outside if any(not same_in_every_mode(policy, families[key], lean)
                                             for policy in ("C# fresh", "Lean fresh"))}
    failures = (as_written - outside) | changed
    limits = as_written - failures

    def names(keys):
        return ", ".join(sorted(f"{g}/{f}" for g, f in keys))

    verdicts["4"] = not failures
    if failures:
        notes["4"] = names(failures)
    elif limits:
        notes["4"] = ("as written it FAILS on " + names(limits) + ", which starts no exported calculation: "
                      "a limit of the host contract, the same in every mode")
    reversed_families = sum(1 for members in families.values() if any(m["id"].endswith("@rev") for m in members))
    out.append("### Condition 4: no family that starts an exported calculation is order-dependent without an effect, "
               "in either engine\n")
    literal_result = "fails on " + names(as_written) if as_written else "holds"
    out.append("The owner read the condition as a test of the rule (2026-12-13). As written, over every family, it "
               + literal_result + ".\n")
    if changed:
        out.append("An outcome changed between modes despite zero detachment points in " + names(changed) + ".\n")
    out.append(f"{len(families)} families; {reversed_families} of them include a host, forced or captured tree with its "
               "reader rows reversed.\n")
    for policy in ("C# fresh", "Lean fresh", "C# tiers", "Lean tiers"):
        out.append(f"- {policy}: {len(dependent[policy])} order-dependent, {len(without[policy])} of them without an effect"
                   + (": " + ", ".join(f"{g} {f}" + (" (reaches no exported calculation)" if (g, f) in outside
                                                     else "") for g, f, m in without[policy]) if without[policy] else ""))
    for policy in ("C# fresh", "Lean fresh"):
        for group, fam, members in without[policy]:
            if (group, fam) not in outside:
                continue
            same = same_in_every_mode(policy, members, lean)
            out.append(f"  - {policy} {group} {fam}: no member reaches a detachment point in any mode on any route; "
                       f"every member's outcome is {'the same' if same else 'NOT the same'} in all four modes")
    for policy in ("C# fresh", "Lean fresh"):
        for group, fam, members in dependent[policy]:
            engine, mode = policy.split()
            out.append(f"\n#### {policy}: {group} {fam} ({len(members)} orders) — "
                       f"{'effect' if effect_bearing(members, policy, lean) else 'NO EFFECT'}\n")
            width = family_width(members)
            for r in members:
                if engine == "Lean":
                    value, ticks, _ = lean[lean_id(r), LEAN_OF[mode]]
                    text = unpermute_text(r, value, width)
                else:
                    text, ticks = member_text(r, mode, width), rep(r, mode)["t"]
                out.append(f"- {r['id']}: `{text}` ticks {ticks}")
    out.append("")

    # 5. C# and Lean agree on every program outside the engines' boundary.
    boundary, cond5 = [], []
    for r in records:
        if lean_agrees(lean, r, "fresh") != "NO":
            continue
        if same_disagreement(r, lean):
            boundary.append(r)
        else:
            cond5.append(r)
    counterexample = any(r["part"] == "counterexample" for r in records)
    known = not boundary if counterexample else boundary_fingerprint(boundary, lean) == DECEMBER_12_BOUNDARY
    verdicts["5"] = known and not cond5
    if not known:
        notes["5"] = "unexpected set of cross-engine differences"
    out.append("### Condition 5: C# and Lean agree under `fresh` on every program outside the engines' boundary\n")
    out.append(f"{len(boundary)} programs differ between the engines identically in every mode. "
               f"{len(cond5)} other programs differ under fresh.\n")
    if not counterexample:
        out.append(f"Match to the 184 differences from December 12: {'yes' if known else 'NO'}.\n")
    for r in cond5:
        out.append(f"- **{r['g']} {r['id']}**: C# fresh `{mode_outcome(r, 'fresh')}` t={rep(r, 'fresh')['t']}; Lean fresh "
                   f"`{lean[lean_id(r), 'fresh'][0]}` t={lean[lean_id(r), 'fresh'][1]}")
    out.append("")
    out.append("Boundary programs: " + ", ".join(f"{r['g']} {r['id']}" for r in boundary) + "\n")

    out.append("### Counterexample inputs only\n" if counterexample else "### Survey verdicts\n")
    for number, holds in verdicts.items():
        out.append(f"- condition {number}: {'holds' if holds else 'FAILS'}"
                   + (f" ({notes[number]})" if number in notes else ""))
    if not all(verdicts.values()):
        out.append("\n**Stop. Do not start task 2.**")
    out.append("")

    # For task 2: every host-built, forced or captured tree whose outcome differs from tiers.
    host_diffs = []
    for r in records:
        if r.get("kind", "source") in SOURCE_KINDS:
            continue
        lt, lf = (lean.get((lean_id(r), k), ("-",))[0] for k in ("tiers", "fresh"))
        if full_outcome(r, "tiers") != full_outcome(r, "fresh") or lt != lf:
            host_diffs.append((r, lt, lf))
    out.append(f"## For task 2: host-built, forced and captured trees whose outcome differs from `tiers` ({len(host_diffs)})\n")
    for r, lt, lf in host_diffs:
        out.append(f"- {r['g']} {r['id']} ({r.get('kind')}; {r.get('note') or ''}): C# tiers `{mode_outcome(r, 'tiers')}` → "
                   f"fresh `{mode_outcome(r, 'fresh')}`; Lean tiers `{lt}` → fresh `{lf}`; today `{mode_outcome(r, 'today')}`")
    out.append("")

    # For task 2: charges and retention, fresh against tiers.
    more, less = [], []
    for r in records:
        if full_outcome(r, "tiers") != full_outcome(r, "fresh") or resource_bound(mode_outcome(r, "tiers")):
            continue
        for route in routes_of(r, "tiers"):
            a, b = r["tiers"][route], r["fresh"][route]
            ca, cb = (a["s"], a["c"], a["m"]), (b["s"], b["c"], b["m"])
            if any(y2 > x2 for x2, y2 in zip(ca, cb)):
                more.append((r, route, ca, cb))
            elif any(y2 < x2 for x2, y2 in zip(ca, cb)):
                less.append((r, route, ca, cb))
    out.append("## For task 2: charges, fresh against tiers (same outcome; steps, checkpoints, materialized items)\n")
    out.append(f"Costs more under fresh on some route: {len({lean_id(r) for r, *_ in more})} programs; costs less: "
               f"{len({lean_id(r) for r, *_ in less})}.\n")
    for label, rows in (("more", more), ("less", less)):
        for r, route, ca, cb in rows:
            out.append(f"- {label}: {r['g']} {r['id']} ({r.get('kind', 'source')}) [{route}]: {ca} → {cb}")
    retention_rows = []
    for r in records:
        lt, lf = lean.get((lean_id(r), "tiers")), lean.get((lean_id(r), "fresh"))
        if lt and lf and lt[0] == lf[0]:
            a, b = retention_counts(lt[2]), retention_counts(lf[2])
            if (a.get("cells"), a.get("props")) != (b.get("cells"), b.get("props")):
                retention_rows.append((r, lt[2], lf[2]))
    out.append(f"\nLean retention (alias cells, property entries) differing between tiers and fresh with the same outcome: "
               f"{len(retention_rows)}.\n")
    for r, a, b in retention_rows:
        out.append(f"- {r['g']} {r['id']}: tiers `{a}` → fresh `{b}`")
    out.append("")
    return out, verdicts, notes


def summarize_phase(out):
    records = load_records(out)
    lean = lean_table(out, records)
    if any(r["part"] == "counterexample" for r in records):
        check_counterexample(records, lean)
    plain_counts = Counter()
    for name in os.listdir(out):
        if name.endswith(".plain.tsv"):
            with open(os.path.join(out, name), encoding="utf-8") as handle:
                for line in handle:
                    if line.strip():
                        plain_counts[json.loads(line)["g"]] += 1
    counts = Counter()
    by_group = defaultdict(Counter)
    rows_tsv = []
    stability = []
    route_disagreements = []
    c3 = []
    c2_counter = []
    lean_disagreements = []
    tiers_vs_none = []
    tiers_vs_fresh = []
    resource_bound_records = []
    forced_trees = []
    boundary_disagreements = []
    families = defaultdict(list)
    for r in records:
        today, none, tiers, fresh = (mode_outcome(r, m) for m in MODES)
        k_none = classify(full_outcome(r, "today"), full_outcome(r, "none"))
        k_tiers = classify(full_outcome(r, "today"), full_outcome(r, "tiers"))
        k_fresh = classify(full_outcome(r, "tiers"), full_outcome(r, "fresh"))
        resource = resource_bound(" ".join((today, none, tiers, fresh)))
        lid = lean_id(r)
        observed = {m: lean.get((lid, LEAN_OF[m])) for m in MODES}
        c2r = lean.get((lid, "c2r"))
        agree = {m: lean_agrees(lean, r, m) for m in MODES}
        if "NO" in agree.values():
            (boundary_disagreements if same_disagreement(r, lean) else lean_disagreements).append((r, observed))
        by_group[r["g"]][(k_none, k_tiers, k_fresh)] += 1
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
        if full_outcome(r, "tiers") != full_outcome(r, "fresh") and not resource:
            tiers_vs_fresh.append((r, tiers, fresh))
        families[(r["g"], r["fam"])].append(r)
        rows_tsv.append("\t".join(str(x) for x in (
            r["g"], r["id"], r["fam"], r.get("kind", "source"), today, rep(r, "today")["t"], rep(r, "today")["rd"], none,
            rep(r, "none")["t"], tiers, fresh, rep(r, "fresh")["t"], k_none, k_tiers, k_fresh,
            *((observed[m][0] if observed[m] else "-") for m in MODES), c2r[0] if c2r else "-",
            *(agree[m] for m in MODES))).replace("\n", " "))

    # C4: every order of a family must give the same per-row outcome (values un-permuted; a failure compared whole).
    order_dependent = {"C# " + m: [] for m in MODES}
    order_dependent.update({"Lean " + k: [] for k in KINDS})
    for (group, fam), members in families.items():
        for policy in order_dependencies(members, lean):
            order_dependent[policy].append((group, fam, members))

    fresh_lines, verdicts, notes = fresh_conditions(records, lean, families, plain_counts)

    with open(os.path.join(out, "table.tsv"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("group\tid\tfamily\tkind\ttoday\tticks\tdraws\tnone\tticks\ttiers\tfresh\tticks\ttoday→none\ttoday→tiers"
                     "\ttiers→fresh\tlean live\tlean none\tlean tiers\tlean fresh\tlean c2+req\tC#=Lean today\tC#=Lean none"
                     "\tC#=Lean tiers\tC#=Lean fresh\n")
        handle.write("\n".join(rows_tsv) + "\n")

    def src(r):
        return ("\n```katlang\n" + r["src"].rstrip("\n") + "\n```\n") if r.get("src") else ""

    with open(os.path.join(out, "summary.md"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write(f"{len(records)} programs; {sum(1 for r in records if runnable(r))} with a Lean program; "
                     f"{len(lean) // len(KINDS) if lean else 0} run in Lean; {sum(plain_counts.values())} compressed corpus "
                     "programs (no detachment point, identical in every mode and route).\n\n")
        handle.write("## B1 (ii): an exported calculation inherits nothing from its reader (`fresh` against `tiers`)\n\n")
        handle.write("\n".join(fresh_lines) + "\n")
        handle.write("## today → none, today → tiers, tiers → fresh, by group\n\n"
                     "| Group | today→none | today→tiers | tiers→fresh | Programs |\n| --- | --- | --- | --- | --- |\n")
        for group in sorted(by_group):
            for (kn, kt, kf), n in sorted(by_group[group].items()):
                handle.write(f"| {group} | {kn} | {kt} | {kf} | {n} |\n")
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
                flag = "effects (tick or Random)" if effect_bearing(members, policy, lean) else "NO OBSERVED EFFECT"
                handle.write(f"### {group} {fam} ({len(members)} orders) — {flag}\n\n")
                width = family_width(members)
                for r in members:
                    if engine == "Lean":
                        value, ticks, _ = lean[lean_id(r), mode]
                        text = unpermute_text(r, value, width)
                    else:
                        text, ticks = member_text(r, mode, width), rep(r, mode)["t"]
                    handle.write(f"- {r['id']}: `{text}` ticks {ticks}\n")
                handle.write(src(members[0]) + "\n")
        handle.write(f"\n## none ≠ tiers ({len(tiers_vs_none)})\n\n")
        for r, a, b in tiers_vs_none:
            handle.write(f"- {r['g']} {r['id']}: none `{a}`, tiers `{b}`\n")
        handle.write(f"\n## tiers ≠ fresh in C# ({len(tiers_vs_fresh)})\n\n")
        for r, a, b in tiers_vs_fresh:
            handle.write(f"- {r['g']} {r['id']} ({r.get('kind', 'source')}): tiers `{a}`, fresh `{b}`\n")
        handle.write(f"\n## C5: forced-exported trees against their correctly classified twin, under none ({len(forced_trees)})\n\n")
        c5 = Counter()
        for r in forced_trees:
            twin = r["twin"]
            forced_none, twin_none = mode_outcome(r, "none"), mode_outcome(twin, "none")
            forced_tiers, forced_fresh = mode_outcome(r, "tiers"), mode_outcome(r, "fresh")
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
            if kind != "same as the correctly classified program" or forced_fresh != forced_tiers:
                handle.write(f"- {r['id']} ({r.get('note')}): {kind}: forced none `{forced_none}` (tiers `{forced_tiers}`, "
                             f"fresh `{forced_fresh}`, today `{mode_outcome(r, 'today')}`); correct none `{twin_none}` "
                             f"(today `{mode_outcome(twin, 'today')}`, fresh `{mode_outcome(twin, 'fresh')}`)\n")
        handle.write("\n" + "".join(f"- {k}: {n}\n" for k, n in sorted(c5.items())))
        handle.write(f"\n## Resource-bound outcomes (host stack, depth, steps or the probe's timeout) ({len(resource_bound_records)})\n\n")
        for r in resource_bound_records:
            handle.write(f"- {r['g']} {r['id']}: today `{mode_outcome(r, 'today')}`, none `{mode_outcome(r, 'none')}`, "
                         f"tiers `{mode_outcome(r, 'tiers')}`, fresh `{mode_outcome(r, 'fresh')}`, detachment points today "
                         f"{rep(r, 'today')['dp']}\n")
        handle.write(f"\n## Route disagreements within a mode ({len(route_disagreements)})\n\n")
        for r, m in route_disagreements:
            handle.write(f"- {r['g']} {r['id']} [{m}]: " + " / ".join(
                f"{x}: {outcome(r[m][x])} t={r[m][x]['t']} rd={r[m][x]['rd']}" for x in routes_of(r, m)) + "\n")
        handle.write(f"\n## Unstable today (second today run differs) ({len(stability)})\n\n")
        for r in stability:
            handle.write(f"- {r['g']} {r['id']}\n")
        handle.write(f"\n## C# / Lean differences that are the same in every mode (see condition 5) ({len(boundary_disagreements)})\n\n")
        for r, observed in boundary_disagreements:
            handle.write(f"- {r['g']} {r['id']}: C# `{mode_outcome(r, 'today')}`; Lean `{observed['today'][0]}`\n")
        handle.write(f"\n## C# / Lean disagreements that depend on the mode ({len(lean_disagreements)})\n\n")
        for r, observed in lean_disagreements:
            handle.write(f"### {r['g']} {r['id']}\n\n" + "".join(
                f"- C# {m} `{mode_outcome(r, m)}` t={rep(r, m)['t']}; Lean {LEAN_OF[m]} `{observed[m]}`\n" for m in MODES)
                + src(r) + "\n")
        handle.write("\n## Every program that changes under none\n\n")
        for r in records:
            today, none = mode_outcome(r, "today"), mode_outcome(r, "none")
            if today != none:
                c2r = lean.get((lean_id(r), "c2r"), ("-",))[0]
                handle.write(f"- {r['g']} {r['id']}: today `{today}` → none `{none}` (tiers `{mode_outcome(r, 'tiers')}`, "
                             f"fresh `{mode_outcome(r, 'fresh')}`, c2+req `{c2r}`)\n")
    c4 = ", ".join(f"{policy} {len(dependent)}" for policy, dependent in order_dependent.items())
    print(f"wrote summary.md and table.tsv: {len(records)} programs; today→none {dict(counts)}; "
          f"C2 counterexamples {len(c2_counter)}; C3 {len(c3)}; C4 {c4}; "
          f"none≠tiers {len(tiers_vs_none)}; tiers≠fresh {len(tiers_vs_fresh)}; route disagreements {len(route_disagreements)}; "
          f"unstable {len(stability)}; C#/Lean mode-dependent disagreements {len(lean_disagreements)}, boundary differences "
          f"{len(boundary_disagreements)}", flush=True)
    print("B1 (ii) conditions: " + ", ".join(f"{n} {'holds' if v else 'FAILS'}" + (f" ({notes[n]})" if n in notes else "")
                                              for n, v in verdicts.items()), flush=True)
    if not all(verdicts.values()):
        print("STOP. Do not start task 2.", flush=True)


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

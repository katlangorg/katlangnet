"""Strict source and host comparison. Preserve the two complete tapes."""
from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
import json
import sys

import Decisions
import Grace
import Identities
import Lookup
import Phases
import Witness
from Corpus import HERE, PINS, PROGRAMS, TOTAL, read, require, sha
from Decisions import same

SHARED = {"id", "syntax", "reports", "requests", "systems", "missing", "deferred",
          "graph", "names", "rows", "admission", "selections"}
REFERENCE = SHARED | {"events", "boundaries", "lexical", "positions"}
NATIVE = SHARED | {"lookup", "detector", "phases", "raw_phases", "origins", "missing_at_load", "held",
                   "provisional", "selected", "rewritten", "settled", "exposed", "published",
                   "stop", "raw", "deep", "families"}


def compact(row, stage, anchors, detail):
    reports = row["reports"]
    stop = ("raw" if row["syntax"]["errors"] else "provisional" if row["provisional"] else
            "resource" if row["stop"] != "none" else "elaboration" if reports["errors"] else
            "eligible")
    return dict(id=row["id"], raw=row["raw"], diagnosticCount=reports["count"],
                errors=reports["errors"], codes=[d[1] for d in reports["list"]], phases=row["phases"],
                anchors=anchors, decision=detail, stage=stage, boundary=stop,
                requests=row["requests"], deferred=row["deferred"], held=row["held"],
                admission=row["admission"], stop=row["stop"])


def validate(source, ref, out, samples, checks, coverage):
    key = source["id"]
    require(key == ref["id"] == out["id"], (key, ref["id"], out["id"]))
    require(set(ref) == REFERENCE and set(out) == NATIVE,
            (REFERENCE ^ set(ref), NATIVE ^ set(out)))
    if Phases.composed(ref):
        require(ref["systems"] == [Phases.EMPTY], (key, "passes after a refused composition"))
        ref = {**ref, "systems": []}
    # Pending units select in traversal order. The first limit stops the
    # traversal, so compare even successful units in their recorded order.
    for i, (left, right) in enumerate(zip(ref["selections"], out["selections"])):
        for field in ("clause", "requests", "reports", "admission", "systems"):
            same(f"selection {i} {field}", left[field], right[field])
    same("selections", len(ref["selections"]), len(out["selections"]))
    # The identity walk pairs individual equations and reads. Establish
    # their order and cardinality first, including on an altered tape.
    same("systems", ref["systems"], out["systems"])
    Identities.check(ref, out, coverage["partition"])
    for i, (left, right) in enumerate(zip(ref["selections"], out["selections"])):
        same(f"selection {i} names", left["names"], right["names"])
    for field in sorted(SHARED - {"systems"}):
        if field == "selections":
            selections = [dict(part) for part in out[field]]
            for part in selections:
                part.pop("lookup")
            same(field, ref[field], selections)
        else:
            same(field, ref[field], out[field])
    nodes = {}
    for part in (out, *out["selections"]):
        Lookup.check(part, coverage["lookup"], nodes)
    raw, phases, anchors = Phases.origins(ref)
    same("syntax phases", raw, out["raw_phases"])
    same("report phases", phases, out["phases"])
    stage = Phases.stages(ref, out)
    detail = None
    if key in samples:
        detail = Decisions.compare(samples.pop(key), out, coverage["decision corpus"])
    Witness.witness(source, out, anchors, checks)
    summary = compact(out, stage, anchors, detail)
    coverage["origins"].update(phases)
    coverage["finishing pass"][stage] += 1
    coverage["boundary"][summary["boundary"]] += 1
    coverage["admission"][out["admission"] or "not entered"] += 1
    coverage["reports"]["reserved positions"] += len(anchors)
    coverage["reports"]["uncapped count"] += out["reports"]["count"]
    coverage["reports"]["uncapped errors"] += out["reports"]["errors"]
    coverage["reports"]["retained with markers"] += len(phases)
    coverage["requests"][len(out["requests"])] += 1
    coverage["systems"][len(out["systems"])] += 1
    coverage["deferred"][str(out["deferred"])] += 1
    for part in out["selections"]:
        codes = [d[1] for d in part["reports"] or [] if d[0] == "Error"]
        coverage["selections"][part["admission"] or codes[0]] += 1
    return summary


CONTROL = "portable/hunt-open-nested-levels-inner-first"


def control(source, ref, out):
    """Two opened declarations are named X. Give the inner reference the
    outer declaration and change nothing else. The comparison has to see it."""
    opened = [row for row in out["names"] if row[0] == "Name" and row[2][0] == "Opened"]
    require(len(opened) == 2 and opened[0][2] != opened[1][2], ("lookup control", opened))
    raw = [e for e in out["lookup"] if e[0] == "Name" and e[4][0] == "Opened"]
    same("recorded selections", [e[2] for e in opened], [e[4] for e in raw])
    for records, column, reason in ((opened, 2, "names mismatch"), (raw, 4, "names selected")):
        original = records[0][column]
        records[0][column] = records[1][column]
        found = None
        try:
            validate(source, deepcopy(ref), deepcopy(out), {}, [], defaultdict(Counter))
        except ValueError as error:
            found = str(error)
        records[0][column] = original
        require(found is not None and reason in found, ("lookup control", reason, found))


READ = "suite/dotnet/tests/KatLang.Tests/BareRootRowPredicateTests.cs/45/bound-1"
ORDER = "fixed/pending/anchor/2-deferred"


def system_control(source, ref, out):
    """Reject the removal of one lifting read and a change of unit order.
    Use separate copies. No other observer field may explain the rejection.
    """
    key = source["id"]
    same("unmodified systems", ref["systems"], out["systems"])
    systems = out["systems"]
    if key == READ:
        unit, = systems
        equation, = [e for e in unit["equations"] if e["name"] == "K"]
        edge, = equation["reads"]
        same("lifted name and role", ["Inc", -1, [["Normal", "x"]]],
             [edge["name"], edge["guard"], edge["external"]])
        equation["reads"].clear()
    else:
        same("unit control", ORDER, key)
        require(len(systems) == 3 and systems[1] != systems[2], key)
        systems[1], systems[2] = systems[2], systems[1]
    try:
        validate(source, ref, out, {}, [], defaultdict(Counter))
    except ValueError as error:
        require(str(error).startswith("systems mismatch"), (key, str(error)))
        return
    raise ValueError(f"{key} accepted a changed signature system")


def compare(folder):
    frozen = json.loads((folder / "frozen.json").read_bytes())
    same("independent reference pins", json.loads((HERE / "Reference.json").read_bytes()), frozen)
    same("frozen", sorted(frozen),
         sorted(["all.jsonl", "reference.jsonl", "decisions.jsonl", "host.jsonl", "programs.tsv",
                 "grace.jsonl", "grace-reference.jsonl"]))
    for key, digest in frozen.items():
        require(sha(folder / key) == digest, f"changed semantic input {key}")
    plain = Grace.controls(folder)
    samples = Decisions.decisions(folder)
    Identities.controls()
    stats = defaultdict(Counter)
    examples = []
    failures = controlled = 0
    systems_checked = Counter()
    inputs = zip(read(folder / "all.jsonl"), read(folder / "reference.jsonl"),
                 read(folder / "source-results.jsonl"), strict=True)
    with ((folder / "stages.jsonl").open("xb") as stages,
          (folder / "differences.jsonl").open("xb") as diff,
          (folder / "grace-differences.jsonl").open("xb") as known):
        for group in PROGRAMS:
            by_status = Counter()
            for _ in range(PINS[group]["count"]):
                source, ref, native = next(inputs)
                if source["id"] == CONTROL:
                    control(source, deepcopy(ref), deepcopy(native))
                    controlled += 1
                if source["id"] in (READ, ORDER):
                    system_control(source, deepcopy(ref), deepcopy(native))
                    systems_checked[source["id"]] += 1
                try:
                    key = source["id"]
                    fields = []
                    if key in Grace.CASES:
                        ref, fields = Grace.prediction(source, ref, plain)
                    record = validate(source, ref, native, samples, examples, stats)
                    if fields:
                        record["referenceDifference"] = "Q-16"
                        issue = dict(id=key, rule="Q-16", fields=fields,
                                     control="grace-reference.jsonl")
                        known.write((json.dumps(issue) + "\n").encode())
                        stats["Q-16"]["with control"] += 1
                    by_status[record["boundary"]] += 1
                    stages.write((json.dumps(record, separators=(",", ":")) + "\n").encode())
                except (ValueError, KeyError, TypeError, IndexError, StopIteration) as error:
                    failures += 1
                    issue = dict(id=source["id"], group=group, reason=str(error))
                    diff.write((json.dumps(issue) + "\n").encode())
                    if failures <= 12:
                        print(issue)
            stats[group] = by_status
            print(group, sum(by_status.values()), "checked", dict(by_status), flush=True)
        require(next(inputs, None) is None, "additional observations")
    require(failures == 0, f"{failures} source differences")
    require(not plain and stats["Q-16"]["with control"] == len(Grace.CASES), "Q-16 coverage")
    print(len(Grace.CASES), "marked C# differences verified against unmarked controls")
    require(controlled == 1, "the lookup control did not run")
    same("signature controls", {READ: 1, ORDER: 1}, dict(systems_checked))
    print("Rejected a missing lifting read and reversed pending units")
    require(not samples and len(examples) == 108, (len(samples), len(examples)))
    require(sum(stats["admission"].values()) == TOTAL, stats["admission"])
    detail = stats["decision corpus"]
    same("role coverage", [4821, 68, 2, 444], [detail[k] for k in (
        "compared", "SyntaxError", "UnresolvedLoad", "matched roles")])
    stats["hosts"] = Decisions.host(folder)
    with (folder / "coverage.json").open("x", encoding="utf8", newline="\n") as out:
        json.dump({"observations": stats, "independent checks": examples}, out, indent=2)
        out.write("\n")
    hosts = stats["hosts"]
    print(TOTAL, "source observations,", sum(hosts["pinned"].values()), "pinned and",
          sum(hosts["additional"].values()), "additional host submissions matched")


if __name__ == "__main__":
    compare(Path(sys.argv[1]))

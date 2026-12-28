"""Check the supplementary review cases without changing the historical pins."""
from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
import hashlib
import json
import sys

from Compare import NATIVE, REFERENCE, SHARED, validate
from Corpus import HERE, TOTAL, encoded, read, require, sha
from Decisions import same
from ReviewInputs import generate


def capped(codes, limit):
    return codes[:limit] + (["DiagnosticCountExceeded"] if len(codes) > limit else [])


def verdict(expected, actual):
    if expected == "DepthExceeded":
        return isinstance(actual, str) and actual.startswith("DepthExceeded[")
    return expected == actual


def expected(case, ref):
    key = case["id"]
    same("source id", key, ref["id"])
    limit = case.get("limit", 1000)
    codes = case["expected"]
    if "rejected" in ref:
        require(case.get("aggregate") == 1 and len(case["source"].encode("utf-16-le")) > 2, key)
        same(key, sorted(ref), sorted(("id", "requests", "events", "systems", "rejected", "deferred", "reports")))
        require(ref["rejected"] and not any(ref[k] for k in ("requests", "events", "systems", "deferred")), key)
        same(key, codes, [d[1] for d in ref["reports"]])
        return
    same(key, capped(codes, limit), [d[1] for d in ref["reports"]["list"]])
    same(key, [len(codes)]*2, [ref["reports"]["count"], ref["reports"]["errors"]])
    require(verdict(case.get("verdict", None if codes else "admitted"), ref["admission"]), key)
    if case.get("selection"):
        same(key, [capped(case["selection"], limit)] * 2,
             [[d[1] for d in trial["reports"]] for trial in ref["selections"]])
    elif "joined" in case:
        target = case["joined"]
        require(len(ref["selections"]) == (1 if target == "admitted" else 2), key)
        require(all(verdict(target, trial["admission"]) for trial in ref["selections"]), key)
    else:
        require(not ref["selections"], key)


def check_pins(inputs, reference):
    pins = json.loads((HERE / "ReviewPins.json").read_bytes())
    same("review inputs", pins["inputs"], sha(inputs))
    same("independent C# observations", pins["reference"], sha(reference))
    for count, history in ((83, pins["previous"]), (146, pins["fixed"]), (163, pins["guards"])):
        same("earlier review membership", count, history["count"])
        for name, tape in (("inputs", inputs), ("reference", reference)):
            with tape.open("rb") as stream:
                prefix = b"".join(next(stream) for _ in range(count))
            same("earlier review " + name, history[name], hashlib.sha256(prefix).hexdigest())
    return pins


def identity(case):
    options = {name: case.get(name) for name in ("aggregate", "moduleDepth", "moduleCount", "bytes", "modules")}
    return (encoded(case), case.get("limit", 1000), "probeHost" in case, json.dumps(options, sort_keys=True))


def separation(inputs, original):
    previous = json.loads((HERE / "Reference.json").read_bytes())
    same("pinned historical observer inputs", previous["all.jsonl"], sha(original))
    keys, ids = set(), set()
    for case in read(inputs):
        context = identity(case)
        require(context not in keys and case["id"] not in ids, case["id"])
        keys.add(context)
        ids.add(case["id"])
    found = 0
    for case in read(original):
        require(case["id"] not in ids and identity(case) not in keys, case["id"])
        found += 1
    same("pinned input count", TOTAL, found)
    print("Separate", len(keys), "review inputs and", found, "original observations", flush=True)


def inventory():
    return {
        "paired": sorted(SHARED),
        "reference_trace": sorted(REFERENCE - SHARED),
        "native_details": sorted(NATIVE - SHARED),
        "selected_body": ["clause", "requests", "reports", "systems", "admission", "graph", "names"],
        "before_parse": ["id", "reports", "requests", "deferred", "systems"],
        "omissions": [
            "The reference emits no syntax, graph or pass positions for pre-parse refusal. Rust emptiness is a separate assertion.",
            "The detector, families, native stop and per-use lookup tags have no byte-for-byte reference fields. The pass trace, names, graph and identities constrain them separately.",
            "A selected body has no separate C# root row, diagnostic-position or exposure tape. Its published graph and visible refusal are compared.",
            "Counts of internal work, allocation, hashing, cancellation timing, network transport and runtime effects are outside these observations.",
            "Selection counts include attempts to read an uncommitted clause again.",
        ]
    }


def freeze(inputs, reference):
    pins = check_pins(inputs, reference)
    seen = set()
    for case, source, ref in zip(generate(), read(inputs), read(reference), strict=True):
        same("handwritten case", case, source)
        require(case["id"] not in seen, case["id"])
        seen.add(case["id"])
        expected(reference_case(case), ref)
    same("review case count", pins["count"], len(seen))
    print("Pinned", len(seen), "additional review cases", flush=True)


def preparse(ref, out):
    key = ref["id"]
    same("native id", key, out["id"])
    same(key, ref["reports"], out["reports"]["list"])
    same(key, [1, 1], [out["reports"]["count"], out["reports"]["errors"]])
    same(key, ["Loading"], out["phases"])
    same(key, {"errors": 0, "count": 0, "list": []}, out["syntax"])
    for name in ("raw", "requests", "deferred", "published", "admission", "graph", "names",
                 "selections", "systems", "rows", "exposed", "selected", "rewritten", "settled",
                 "missing", "missing_at_load", "provisional", "origins", "held", "deep"):
        require(not out[name], (key, name))
    same(key, "none", out["stop"])
    return dict(id=key, stage="before parsing", codes=[x[1] for x in ref["reports"]])


def work_message(limit):
    return ("Static structure analysis exceeded its resource bound. "
            f"The static operation exceeded its work bound ({limit}). "
            "This bound scales with the size of the analyzed program (16,384 + 1,024 per node and edge) "
            "rather than with the host's static-structure envelope, so no envelope setting raises or lowers it.")


def certified_work(key, part, expected, actual, hidden):
    """Check both complete messages against the two graph measures.
    Return the native expectation and both raw charges. The reference
    tape, including the complete C# messages, is pinned independently.
    """
    maximum, reads, spent, stopped = part.pop("workMeter")
    require(all(type(x) is int for x in (maximum, reads, spent, stopped)), key)
    nodes_edges, residue = divmod(reads - 65536, 4096)
    require(residue == 0 and nodes_edges > 0 and 0 < spent <= maximum, (key, part))
    bound = 16384 + 1024 * nodes_edges
    same(key, [bound, bound], [maximum, stopped])
    record = dict(nativeFacts=nodes_edges, nativeWork=bound, nativeReads=reads, spent=spent)
    if hidden:
        same(key, "DiagnosticCountExceeded", expected[-1][1])
        same(key, expected, actual)
        return expected, record
    same(key, ["Error", "StaticStructureLimitExceeded", None, None], expected[-1][:3] + expected[-1][4:])
    text = expected[-1][3]
    number = int(text.split("work bound (", 1)[1].split(")", 1)[0])
    count, residue = divmod(number - 16384, 1024)
    require(count > 0 and residue == 0, (key, number))
    same(key, work_message(number), text)
    native = [*expected[:-1], [*expected[-1][:3], work_message(bound), None]]
    same(key, native, actual)
    record.update(referenceWork=number, referenceFacts=count, exactText=number == bound)
    return native, record


def work_limits(case, ref, out):
    """Only these six extra cases exercise a host-sized work limit.
    No existing comparison accepts a different payload as a result.
    """
    keys = {f"review-limit/again/C1/{site}/{cap}": site
            for site in ("main", "deferred", "selected") for cap in (1, 1000)}
    key = case["id"]
    if key not in keys:
        return ref, out, []
    hidden = case["limit"] == 1
    # Compare immutable copies. Keep both original tapes verbatim.
    native = deepcopy(out)
    expected = deepcopy(ref)
    if keys[key] == "selected":
        charges = []
        same(key, 2, len(ref["selections"]))
        for target, part in zip(expected["selections"], native["selections"], strict=True):
            target["reports"], bill = certified_work(key, part, target["reports"], part["reports"], hidden)
            charges.append(bill)
        same(key, charges[0], charges[1])
    else:
        same(key, "work", native["stop"])
        expected["reports"]["list"], bill = certified_work(
            key, native, expected["reports"]["list"], native["reports"]["list"], hidden)
        charges = [bill]
    return expected, native, charges


PLAIN = "review-limit/again/A3/plain/detect"
POSTFIX = "review-limit/again/A3/inner/postfix/detect"


def fixed_miss(case, ref, out, twin, stats):
    """The owner fixed the missing fallback before selection (MOD-10).
    Compare both original observations. Postfix Grace leaves every
    recovered span intact, including the location of x in A's list.
    """
    marked, other = twin
    plain = dict(marked, id=PLAIN, source=marked["source"].replace("A = x~\n", "A = x\n"),
                 expected=[], selection=["UndeclaredIdentifier"])
    same("MOD-10 source", plain, case)
    expected(case, ref)
    expected(marked, other)
    changed = ("reports", "admission", "boundaries", "positions", "selections")
    same("MOD-10 reference differences", sorted(changed),
         sorted(k for k in REFERENCE - {"id"} if ref[k] != other[k]))
    same("MOD-10 unmarked reference", ["admitted", [], [], True],
         [ref["admission"], ref["reports"]["list"], ref["requests"], ref["deferred"]])
    same("MOD-10 attempts", 2, len(ref["selections"]))
    url, = case["modules"]
    history = []
    for trial, requests in zip(ref["selections"], ([url], []), strict=True):
        same("MOD-10 retry", [0, requests, None, None, None, other["reports"]["list"]],
             [trial[k] for k in ("clause", "requests", "admission", "graph", "names", "reports")])
        history.append(dict(requests=requests, reports=trial["reports"]))
    # Keep the C# difference visible. A return to the historical timing
    # fails both the comparison below and the required difference set.
    same("MOD-10 raw differences", ["admission", "reports", "selections"],
         sorted(k for k in SHARED if ref[k] != out[k]))
    same("MOD-10 timing", [["Detection"], [], None, False, []],
         [out[k] for k in ("phases", "requests", "admission", "published", "selections")])
    report, = out["reports"]["list"]
    same("MOD-10 place", ["Error", "UndeclaredIdentifier", [5, 9, 5, 12], None],
         report[:3] + report[4:])
    # All fields of the typed graph, identities, names and acquisition
    # remain subject to the ordinary full comparison.
    row = validate(case, dict(other, id=PLAIN), out, {}, [], stats)
    row["referenceDifference"] = dict(rule="MOD-10", twin=POSTFIX, admission=ref["admission"],
                                      reports=ref["reports"], selections=history)
    return row


def fixed_controls(case, ref, out, twin):
    """A late verdict, a fetch and the wrong diagnostic must each fail."""
    controls = []
    late = dict(out, **{k: ref[k] for k in ("admission", "reports", "selections")},
                published=True, phases=[])
    bad_site = deepcopy(out)
    bad_site["reports"]["list"][0][2][1] += 1
    bad_text = deepcopy(out)
    bad_text["reports"]["list"][0][3] = "foo"
    for label, changed, reason in (
        ("after selection", late, "MOD-10 raw differences"),
        ("premature request", dict(out, requests=list(case["modules"])), "MOD-10 raw differences"),
        ("site", bad_site, "MOD-10 place"),
        ("message", bad_text, "reports mismatch"),
        ("phase", dict(out, phases=["Rewrite"]), "MOD-10 timing"),
    ):
        try:
            fixed_miss(case, ref, changed, twin, defaultdict(Counter))
        except ValueError as error:
            require(str(error).startswith(reason), (label, str(error)))
            controls.append(label)
        else:
            raise ValueError(f"Undetected MOD-10 change to {label}")
    return controls


def settlement(case, ref, out, stats):
    key = case["id"]
    same("storage limit", 65536, case["bytes"])
    same("storage phase", ["+pass:admit"], ref["events"])
    same("no settlement", [False, False, False, False],
         [out[k] for k in ("settled", "selected", "rewritten", "exposed")])
    same("native limit", "entries", out["stop"])
    same("error origin", ["Analysis"], out["phases"])
    same("no requests", [], out["requests"])
    same("no admission", None, out["admission"])
    native = deepcopy(out)
    descriptions = ["The static operation exceeded its metadata storage bound (1024 slots).",
                    "The static queries exceeded their entry bound (64)."]
    for row, reason in zip((ref, out), descriptions, strict=True):
        message = ("Static structure analysis exceeded its resource bound. " + reason +
                   " The program exceeds the host's static-structure envelope (at most 1 GiB; a host may only lower it).")
        same(key, {"count": 1, "errors": 1, "list": [["Error", "StaticStructureLimitExceeded",
             None, message, None]]}, row["reports"])
    # Both original payloads were checked above. Compare all remaining
    # fields through the ordinary source, phase and identity checks.
    native["reports"]["list"][0][3] = ref["reports"]["list"][0][3]
    checked = validate(case, ref, native, {}, [], stats)
    checked["storage"] = {"bytes": case["bytes"], "reference": ref["reports"], "native": out["reports"]}
    return checked


OWNER = "review-limit/NEXT-C1/"
FIXED = "review-limit/NEXT-C4/"
DIFFERENCES = {
    **{OWNER + f"{marker}/{mode}/{read}": OWNER + f"plain/{mode}/A.foo"
       for mode in ("yes", "no")
       for marker, read in (("plain", "foo"), ("prefix", "A.foo"), ("postfix", "A.foo"))},
    **{FIXED + "plain/" + code: FIXED + "postfix/" + code
       for code in ("AmbiguousOpen", "UnboundLoadReference")},
}


def reference_case(case):
    """Check C# as observed under its current rule. Preserve the owner's
    expectations for Rust in the case itself."""
    key = case["id"]
    if key.startswith(OWNER):
        if key in DIFFERENCES:
            return dict(case, expected=["UndeclaredIdentifier"], selection=[])
        if not case["selection"]:
            return dict(case, joined="admitted")
    if key.startswith(FIXED) and key in DIFFERENCES:
        return dict(case, expected=[], selection=case["expected"])
    return case


def bare_selection(trial):
    """G reads the same inferred foo. Remove the dot and its receiver
    from the independently observed selected body, keeping the binding."""
    graph, names = trial["graph"], trial["names"]
    dot = graph.index(["Dot", 5, [12, 7, 12, 12], "foo", [12, 9, 12, 12], None, True, "Always", None])
    same("owner dot receiver", [["Resolve", 6, [12, 7, 12, 8], "A", False],
                                ["Param", 7, [12, 9, 12, 12], "foo"]], graph[dot+1:dot+3])
    pos = names.index(["Name", 6, ["Property", 6, 0]])
    same("owner fallback", [["Member", 5, None], ["Name", 7, ["Parameter", 10]]], names[pos+1:pos+3])
    trial["graph"] = graph[:dot] + [["Param", 5, [12, 7, 12, 10], "foo"]] + graph[dot+3:]
    trial["names"] = names[:pos] + names[pos+2:]
    for row in trial["graph"][dot+1:] + trial["names"][pos:]:
        require(row[1] >= 7, "unexpected expression numbering")
        row[1] -= 2


def timing(case, ref, out, twins, stats):
    """Change only the independently justified timing fields. Keep the
    original C# graph, names and equations. The selected graph and
    retries come from a C# program in which selection is reachable."""
    key = case["id"]
    counterpart = DIFFERENCES[key]
    other = twins[counterpart]
    same("MOD-10 shared differences", ["admission", "reports", "selections"],
         sorted(k for k in SHARED if ref[k] != out[k]))
    expected(reference_case(case), ref)
    target = deepcopy(ref)
    for k in ("admission", "reports", "positions", "boundaries", "selections"):
        target[k] = deepcopy(other[k])
    url, = case["modules"]
    if key.startswith(OWNER):
        same("changeable owner", ["admitted", [], [], True],
             [out[k] for k in ("admission", "phases", "requests", "published")])
        same("owner timing before", ["UndeclaredIdentifier"], [x[1] for x in ref["reports"]["list"]])
        attempts = target["selections"]
        if case["selection"]:
            same("two attempts", [[url], []], [a["requests"] for a in attempts])
            for trial in attempts:
                same("deferred refusal", [None, None, None], [trial[k] for k in ("names", "graph", "admission")])
                trial["reports"] = deepcopy(ref["reports"]["list"])
        else:
            trial, = attempts
            same("new binding", ["admitted", [url], []],
                 [trial["admission"], trial["requests"], trial["reports"] or []])
            if key.endswith("/foo"):
                bare_selection(trial)
            elif "/prefix/" in key:
                # The leading marker moves the one x by one column.
                xs = [node for node in trial["graph"] if node[0] in ("Bind", "Param")
                      and (node[1] == "x" or node[3] == "x")]
                same("marked input", ["Bind", "Param"], [x[0] for x in xs])
                for node in xs:
                    i = 6 if node[0] == "Bind" else 2
                    same("unmarked span", [7, 5, 7, 6], node[i])
                    node[i] = [7, 6, 7, 7]
    else:
        same("fixed lexical error", [None, ["Detection"], [], False, []],
             [out[k] for k in ("admission", "phases", "requests", "published", "selections")])
        same("later reports", [[url], []], [s["requests"] for s in ref["selections"]])
        for trial in ref["selections"]:
            same("same lexical error", other["reports"]["list"], trial["reports"])
        same("postfix graph", ref["graph"], other["graph"])
    expected(dict(case, joined="admitted") if case.get("selection") == [] else case, target)
    row = validate(case, target, out, {}, [], stats)
    row["ownerTiming"] = dict(rule="MOD-10", twin=counterpart, admission=ref["admission"],
                              reports=ref["reports"], requests=[s["requests"] for s in ref["selections"]])
    return row


def timing_controls(case, ref, out, twins):
    """Keep initial admission, clause requests and binding identities observable."""
    changed = deepcopy(out)
    changed["admission"] = ref["admission"]
    controls = [("timing", changed, "MOD-10 shared differences")]
    changed = deepcopy(out)
    if changed["selections"]:
        first = changed["selections"][0]
        if first["admission"] == "admitted":
            binding = next(r for r in first["names"] if r[0] == "Name" and r[2] == ["Parameter", 10])
            binding[2][1] = 6
            controls.append(("binding", changed, "selection 0 names"))
        else:
            changed["selections"][1]["requests"] = list(case["modules"])
            controls.append(("retry", changed, "selection 1 requests"))
    else:
        changed["reports"]["list"][0][2][1] += 1
        controls.append(("site", changed, "reports mismatch"))
    for label, candidate, reason in controls:
        try:
            timing(case, ref, candidate, twins, defaultdict(Counter))
        except ValueError as error:
            require(str(error).startswith(reason), (label, str(error)))
        else:
            raise ValueError(f"Undetected owner lookup change to {label}")
    return [label for label, _, _ in controls]


def compare(inputs, reference, results, summary):
    check_pins(inputs, reference)
    stats = defaultdict(Counter)
    failures = []
    observed = []
    twin = None
    twins = {row["id"]: row for row in read(reference) if row["id"] in DIFFERENCES.values()}
    same("MOD-10 reference controls", sorted(set(DIFFERENCES.values())), sorted(twins))
    for case, ref, out in zip(read(inputs), read(reference), read(results), strict=True):
        try:
            if case["id"] == POSTFIX:
                twin = case, ref
            if case["id"] == PLAIN:
                require(twin is not None, "missing MOD-10 comparator")
                row = fixed_miss(case, ref, out, twin, stats)
                row["rejectedControls"] = fixed_controls(case, ref, out, twin)
            elif case["id"] in DIFFERENCES:
                row = timing(case, ref, out, twins, stats)
                row["timingControls"] = timing_controls(case, ref, out, twins)
            elif case["id"] == "review-limit/next/C3/64":
                row = settlement(case, ref, out, stats)
            elif "rejected" in ref:
                row = preparse(ref, out)
                stats["boundary"]["before parsing"] += 1
                stats["admission"]["not entered"] += 1
                stats["requests"][0] += 1
            else:
                paired, native, charges = work_limits(case, ref, out)
                row = validate(case, paired, native, {}, [], stats)
                if charges:
                    row["workBounds"] = charges
            row["clauseOutcomes"] = [
                {"admission": trial["admission"], "codes": [d[1] for d in trial["reports"] or []],
                 "requests": trial["requests"]} for trial in out["selections"]]
            observed.append(row)
        except (ValueError, KeyError, TypeError, IndexError, AssertionError) as error:
            failures.append([case["id"], str(error)])
    required = ("selection-limit", "structure", "composition", "rewritten-structure")
    coverage = stats["finishing pass"]
    result = {"total": len(observed) + len(failures), "passed": len(observed),
              "failures": failures, "coverage": stats, "fields": inventory(), "cases": observed}
    with summary.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(result, out, ensure_ascii=False, indent=2)
        out.write("\n")
    for failure in failures:
        print(*failure, flush=True)
    require(not failures, (len(failures), "review differences"))
    same("owner-directed timing difference", [PLAIN],
         [row["id"] for row in observed if "referenceDifference" in row])
    print("C# defers the fixed MOD-10 miss in", PLAIN, flush=True)
    same("owner lookup differences", sorted(DIFFERENCES),
         sorted(row["id"] for row in observed if "ownerTiming" in row))
    print("Verified", len(DIFFERENCES), "further approved owner timing differences", flush=True)
    same("settlement control", ["review-limit/next/C3/64"], [row["id"] for row in observed if "storage" in row])
    metered = [row for row in observed if "workBounds" in row]
    same("separate work profiles", 6, len(metered))
    same("uncapped work profiles", 3, sum("exactText" in row["workBounds"][0] for row in metered))
    require(all(coverage[state] for state in required), coverage)
    require(sum(row["stage"] == "before parsing" for row in observed) == 5, "aggregate refusal coverage")
    require(any(k.startswith("DepthExceeded[") for k in stats["admission"]), "initial admission refusal")
    require(any(k.startswith("DepthExceeded[") for k in stats["selections"]), "selected admission refusal")
    for code in ("DeferredBranchForwardsEnclosingParameter", "LocalOnlyProperty", "admitted"):
        require(stats["selections"][code] > 0, code)
    print("Verified", len(observed), "supplementary observations", dict(coverage))


if __name__ == "__main__":
    if len(sys.argv) == 4:
        freeze(*map(Path, sys.argv[1:3]))
        separation(Path(sys.argv[1]), Path(sys.argv[3]))
    elif len(sys.argv) == 5:
        compare(*map(Path, sys.argv[1:]))
    else:
        raise SystemExit("inputs reference (original-inputs | native-results summary)")

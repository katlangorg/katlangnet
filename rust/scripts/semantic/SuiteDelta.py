"""Added C# test inputs after 3db93d45, independent of the historical measurements.

Use the 288a6dd1 compiler and adapters verified by Mod10.py. This also covers
the tests added in c7bf4f8a. Dynamic inputs below complement Roslyn's constant
strings. They do not execute the C# test bodies or observe evaluation results.
"""
from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
import hashlib
import json
import re
import sys

from Compare import SHARED, validate
from Corpus import ROOT, read, require, sha
from Decisions import same
from DeferredCases import HELD, HELD_TEXT, LITERAL, NEUTRAL, render
from Evidence import (MERGED, PREVIOUS_MERGE, REPAIRED, archived_inputs, git, merged_inputs,
                      repaired_inputs)
from Measure import RUST, build, run
from Mod10 import AMBIGUOUS, REV, TEST, URL, record, verify

GRACE = TEST.replace("FixedVerdict", "GraceEffectiveness")
MODULE = "https://modules.example/m.kat"
# The comparison adapter permits only katlang.org and modules.example.
# Relabel the two table keys and every use, keeping the UTF-16 lengths.
OUTER = "https://katlang.org/out.kat"
INFERENCE = "https://katlang.org/acquire.kat"
UNKNOWN = "UndeclaredIdentifier"
DICTIONARY = re.compile(r'^\s*\["([^"]+)"\] = new\(' + LITERAL +
                        r',\n\s*DiagnosticCode\.(\w+)([^\n]*)', re.M)


def raw(source, historical, folder):
    """Match equal literal occurrences within one suite, without a line-number heuristic."""
    paths = git("diff", "--name-only", "--diff-filter=AM", REPAIRED, REV, "--",
                "dotnet/tests/KatLang.Tests").splitlines()
    same("changed suite inventory", 28, len(paths))
    for file in ("FrontEndInvariantRegressionTests.cs", "RepeatedNameExposureTests.cs"):
        require("dotnet/tests/KatLang.Tests/" + file in paths, file)
    same("suite delta at merge", paths, git("diff", "--name-only", "--diff-filter=AM",
                                          REPAIRED, PREVIOUS_MERGE, "--", "dotnet/tests/KatLang.Tests").splitlines())
    tool = historical / "artifacts/validation/bin/Raw/debug/KatLang.Tests.dll"

    def extract(repo, tag):
        names = folder / (tag + "-suites.txt")
        data = folder / (tag + "-strings.jsonl")
        with names.open("x", encoding="utf8", newline="\n") as out:
            for path in paths:
                if (repo / path).is_file():
                    out.write(path + "\n")
        run("dotnet", tool, "--suites", repo, names, data)
        yield from read(data)

    def occurrence(row):
        return (row["id"].rsplit("/", 2)[0], row.get("source"), tuple(row.get("units", [])))

    previous = Counter(occurrence(row) for row in extract(historical, "historical"))
    for row in extract(source, "updated"):
        key = occurrence(row)
        if previous[key]:
            previous[key] -= 1
        else:
            yield row


def test(key, text, modules=None, expected=None, requests=None):
    row = dict(id=key, source=text)
    if modules:
        row["modules"] = modules
    if expected is not None:
        row["expected"] = expected
        row["requests"] = requests or []
    return row


def fixed(source, historical):
    # The 30 new dictionary entries are unchanged in the follow-up revision.
    # The 288a6dd1-only ambiguity cases have a separate exact check in Mod10.
    def rows(root):
        return DICTIONARY.findall((root / TEST).read_text(encoding="utf-8-sig"))
    old, updated = map(rows, (historical, source))
    merged = DICTIONARY.findall(git("show", PREVIOUS_MERGE + ":" + TEST))
    same("MOD-10 dictionary counts", [52, 82, 97], list(map(len, (old, merged, updated))))
    require(set(old) < set(merged) < set(updated), "fixed verdict entries changed")
    for pos, entry in enumerate(merged):
        if entry in old:
            continue
        _, literal, code, tail = entry
        text = json.loads(literal)
        if "$CALL" not in text:
            for mode in ("pending", "eager"):
                waiting = mode == "pending"
                yield test(f"dictionary/{pos}/{mode}", render(text, waiting),
                           {URL: NEUTRAL, HELD: HELD_TEXT} if waiting else None, [code],
                           [HELD] if waiting and "$HELD" in text else [])
            continue
        # These are controls. Each initial report list must be empty.
        # Compare actual selections in full, including a refusal and a changed binding.
        values = [json.loads(v) for v in re.findall(LITERAL, tail) if v.startswith('"public ')]
        same("one deciding or refusing module", 1, len(values))
        pair = [NEUTRAL, values[0]] if "NeutralModule" in tail else [values[0], NEUTRAL]
        for tag, module in zip(["decides", "refuses"], pair, strict=True):
            for call in (0, 1):
                program = render(text.replace("$CALL", f"H({call})"), True)
                yield test(f"dictionary/{pos}/{tag}/{call}", program, {URL: module, HELD: HELD_TEXT}, [])
    suite = (source / TEST).read_text(encoding="utf-8-sig")
    method = suite.split("Task AnEdgeOnAnAmbiguousReceiver_LeavesTheNameFixed()", 1)[1]
    program = json.JSONDecoder().raw_decode(method.split('Forms(', 1)[1])[0]
    for flag in (True, False):
        yield test(f"receiver/{int(flag)}", render(program, flag), {URL: NEUTRAL} if flag else None,
                   [UNKNOWN, AMBIGUOUS])


def loaded(source):
    suite = (source / TEST).read_text(encoding="utf-8-sig")
    for original, label in [("https://mods.test/outer.kat", OUTER), ("https://mods.test/inference.kat", INFERENCE)]:
        require(original in suite and len(original) == len(label), original)
    body = suite.split("Task ANameOfALoadingClauseInALoadedModule_", 1)[0].rsplit("[Theory]", 1)[1]
    uses = re.findall(r'\[InlineData\(' + LITERAL + r', DiagnosticCode\.(\w+)\)\]', body)
    same("loaded cases", 4, len(uses))
    for i, (row, code) in enumerate(uses):
        for receiver in ("Y.X", "k"):
            inside = ("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\n"
                      "public F(0) = 42\npublic F(n) = {\n    A = x\n    Outer = {\n        Y = {\n"
                      f"            open '{INFERENCE}'\n"
                      "            public X = k\n            0\n        }\n        G() = " + json.loads(row) +
                      "\n        G() + " + receiver + ".foo + Y\n    }\n    n\n}")
            for choice, library in enumerate(("public k = 5", NEUTRAL)):
                for call in (0, 1):
                    yield test(f"imported/{i}/{receiver}/{choice}/{call}", f"open '{OUTER}'\nF({call})",
                               {OUTER: inside, INFERENCE: library}, [] if receiver == "Y.X" else [code], [OUTER])


def shared_paths():
    # The comparisons include the initial reports and their order. The C# unit
    # test's internal StaticQueryReads metric is not a Rust observation.
    for n in (40, 80):
        links = "".join(f"R{i} = R{i + 1}\n" for i in range(1, n))
        edges = "".join(f"R{i}.foo\n" for i in range(1, n+1))
        for count in (1, n):
            for key, body, code in [("missing", "foo", UNKNOWN), ("ambiguous", "{ open U, V\nfoo }", AMBIGUOUS)]:
                bodies = "".join(f"G{i}() = {body}\n" for i in range(1, count+1))
                text = ("P = { public k = { public foo = 1 } }\nU = { public foo = 2 }\nV = { public foo = 3 }\n"
                        "H(0) = 42\nH(n) = {\nOuter = {\nY = { open '" + URL + "'\npublic X = 1\n0 }\n" +
                        links + f"R{n} = P.k\n" + bodies + edges + "Y.X\n}\nn\n}\nH(0)")
                yield test(f"chain/{key}/{n}/{count}", text, {URL: NEUTRAL}, [code]*count)


def grace(source, historical):
    suite = (source / GRACE).read_text(encoding="utf-8-sig")
    previous = (historical / GRACE).read_text(encoding="utf-8-sig")
    rows = {n: [json.loads(v) for v in re.findall(LITERAL, line)] for n, line in enumerate(suite.splitlines(), 1)
            if line.strip().startswith('[InlineData("') and line not in previous}
    same("new Grace strings", [456, 457, 458, 459, 504, 505, 506, 507, 508, 522, 523, 524,
                               552, 553, 554, 555, 556, 557, 559, 584, 585, 586, 587, 588, 589,
                               619, 620], list(rows))
    for n, columns in rows.items():
        key = f"grace/{n}"
        if n < 460:
            for i, row in enumerate(("~P", "P~", "~~P", "~P~", "(~P)", "{~P}", "{P~}", "{~~P}", "{~P~}")):
                yield test(f"{key}/{i}", columns[0] + f"\nA={row}\nB=A\nC=B+A+1\n0")
        elif n <= 508:
            yield test(key, columns[0], expected=[])
        elif n <= 524:
            yield test(key + "/own", columns[0], expected=[])
            # The C# control requires a nonempty list of this code.
            # The differential still checks each report and exact multiplicity.
            yield dict(test(key + "/bare", columns[0].replace("~", " ")), only="SelfDependentInferredParameters")
        else:
            body, module = (columns[0], columns[1]) if n < 580 else (columns[-1], "public Q = 1")
            require(MODULE in body, key)
            yield test(key + "/marked", body, {MODULE: module})
            yield test(key + "/bare", body.replace("~", " "), {MODULE: module.replace("~", " ")})
            if n > 600:
                yield test(key + "/call", body.replace("F.G(0)", "F.G(1)"), {MODULE: module}, [])
    for call in (0, 1):
        clause = ("G(0) = 1\nG(n) = {\n    open '" + MODULE + "'\n    H = {\n        R = C1\n        C1 = {\n"
                  "            b = 1\n            Cb\n        }\n        Cb = ~b\n        R.b\n    }\n    H\n}\nG(")
        yield test(f"grace/clause/{call}", clause + str(call) + ")", {MODULE: "public Q = 1"}, [])


def fixed_paths():
    # Keep X-01's bare body free of both A and any demand for Y.
    # G's own providers decide ambiguity, independently of selection.
    for role, bound, term in [("bare", "", "foo"), ("plain", "A = x\n", "A.foo"),
                              ("prefix", "A = ~x\n", "A.foo"), ("postfix", "A = x~\n", "A.foo")]:
        for label, opened, code in [("ambiguous", "open U, V\n", AMBIGUOUS), ("absent", "", UNKNOWN)]:
            for module, content in [("binds", "public k = 5"), ("neutral", "public Other = 5")]:
                for call in (0, 1):
                    text = ("open P\nP = { public k = { public foo = 1 } }\nH(0) = 42\nH(n) = {\n"
                            "    " + bound + "U = { public foo = 2 }\n    V = { public foo = 3 }\n"
                            "    Outer = {\n        Y = {\n            open '" + URL + "'\n            public X = k\n"
                            "        }\n        G() = { " + opened + term + " }\n        G() + P.k.foo\n"
                            "    }\n    n\n}\n" + f"H({call})")
                    yield test(f"stable/{role}/{label}/{module}/{call}", text, {URL: content}, [code])


def emit(historical, updated, folder):
    folder.mkdir()
    source = updated / "source"
    repaired_inputs(historical)
    same("new compiler", json.loads((updated / "compiler.json").read_bytes()), verify(source))
    same("current template", git("show", MERGED + ":" + TEST), (ROOT / TEST).read_text(encoding="utf-8"))
    groups = Counter()
    seen = set()
    with (folder / "inputs.jsonl").open("xb") as stream:
        for inputs in [fixed(source, historical), grace(source, historical), loaded(source), shared_paths(),
                       fixed_paths(),
                       raw(source, historical, folder)]:
            for row in inputs:
                key = row["id"]
                require(key not in seen, key)
                seen.add(key)
                groups[key.split("/")[0]] += 1
                stream.write((json.dumps(row, separators=(",", ":"))+"\n").encode())
    same("expanded suite inventory", dict(dictionary=86, receiver=2, grace=81, imported=32, chain=8, stable=32, suite=1726),
         dict(groups))
    record(folder / "plan.json", dict(updated=REV, historical=REPAIRED, merged=PREVIOUS_MERGE, groups=groups,
                                      files={p.name: sha(p) for p in folder.iterdir() if p.is_file()}))
    print("New suite inputs", dict(groups), flush=True)


def reference(updated, folder):
    pinned = verify(updated / "source")
    same("archive", json.loads((updated / "compiler.json").read_bytes()), pinned)
    run("dotnet", updated / "build/bin/Passes/debug/KatLang.Tests.dll",
        folder / "inputs.jsonl", folder / "reference.jsonl")
    same("archive after", pinned, verify(updated / "source"))


# The two new GraceEffectivenessTests use a surviving opened Z,
# once behind a pending module and once beside it. Both calls have
# the same report. Pin the complete C# observation, including the
# histories no longer reachable on Rust's early refusal.
OPENED = {
    "grace/619/marked": "7c64049d1b6bc21a644c229febc19fcd25a5a1c75e7a598b420a51481e6a9e73",
    "grace/619/call": "b3029bd1ea0a4e6b2401fe699404185e234515c4a927b67526d39e71e88b67fc",
    "grace/620/marked": "b877fe5c79c972768f18ca911d59952a7273c3e694581000493fc86e3102a5ea",
    "grace/620/call": "1b6f452e3083c98286eb1ca595918ceb420d5492a2fd855fac8e584c3ca40324",
}
RECHECK = {"C3/marked/619": "grace/619/marked", "C3/marked/620": "grace/620/marked"}


def opened_reason(case, ref, out, coverage):
    """The owner decision of 2026-12-29 moves just this verdict to detection."""
    key = case["id"]
    same(key, key, ref["id"])
    payload = {name: v for name, v in ref.items() if name != "id"}
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    same(key, OPENED[RECHECK.get(key, key)], digest)
    same(key, {MODULE: "public Q = 1"}, case["modules"])
    same(key, [[], [], "admitted", True], [ref["reports"]["list"], ref["requests"],
                                            ref["admission"], ref["deferred"]])
    line, = [i for i, row in enumerate(case["source"].splitlines()) if "~Z" in row]
    column = case["source"].splitlines()[line].index("~Z") + 1
    site = [line + 1, column, line + 1, column + 2]
    first, retry = ref["selections"]
    marker, = first["reports"]
    same(key, ["Error", "InvalidGraceMarker", site, None], marker[:3] + marker[4:])
    require("already resolves to an opened property" in marker[3], key)
    same(key, [[MODULE], [], None], [first["requests"], retry["requests"], first["admission"]])
    same(key, dict(first, requests=[]), retry)
    same(key, ["admission", "reports", "selections"], sorted(k for k in SHARED if ref[k] != out[k]))
    same(key, [[], None, False, [], ["Detection"], "none"],
         [out[k] for k in ("requests", "admission", "published", "selections", "phases", "stop")])
    early_report(case, ref, out, marker, coverage)
    return dict(reference=digest, site=site, csharp="selection", rust="detection",
                code=marker[1], reason=marker[3], requests=[first["requests"], retry["requests"]])


def early_report(case, ref, out, marker, coverage):
    # Predict a single detection report at the written span from the
    # actual selected C# report. Keep every graph and lookup check.
    stages = ["syntax", *ref["events"], "end"]
    clock = [int(i >= stages.index("-pass:detect")) for i in range(len(stages))]
    predicted = dict(ref, admission=None, selections=[], reports=dict(count=1, errors=1, list=[marker]),
                     boundaries=[[s, v, v] for s, v in zip(stages, clock, strict=True)],
                     positions=dict(reservations=[[v, 0] for v in clock], kept=[[1, 0, 0]], provisional=False))
    validate(case, predicted, out, {}, [], coverage)


def opened_controls(case, ref, out):
    """Neither engine may lose its pinned reason, site, or decision point."""
    changes = {}
    for key in ("late", "fetch", "phase", "site", "reason", "graph"):
        row = deepcopy(out)
        if key == "late":
            row.update(reports=ref["reports"], selections=ref["selections"], admission="admitted",
                       published=True, phases=[])
        elif key == "fetch":
            row["requests"] = [MODULE]
        elif key == "phase":
            row["phases"] = ["Exposure"]
        elif key == "site":
            row["reports"]["list"][0][2][1] += 1
        elif key == "reason":
            row["reports"]["list"][0][3] = "Invalid marker"
        else:
            row["graph"] = None
        try:
            opened_reason(case, ref, row, defaultdict(Counter))
        except ValueError as fault:
            changes[key] = str(fault).split(" mismatch,")[0]
        else:
            raise ValueError(f"{case['id']} accepted altered {key}")
    return changes


def compare(folder, target):
    plan = json.loads((folder / "plan.json").read_bytes())
    for name, digest in plan["files"].items():
        same(name, digest, sha(folder / name))
    coverage = defaultdict(Counter)
    issues = []
    shifted = {}
    sizes = Counter()
    inputs, oracle, native = folder / "inputs.jsonl", folder / "reference.jsonl", target / "native.jsonl"
    for case, ref, out in zip(read(inputs), read(oracle), read(native), strict=True):
        key = case["id"]
        sizes[key.split("/")[0]] += 1
        if "only" in case:
            same(key + " syntax", 0, ref["syntax"]["errors"])
            same(key + " requests", [], ref["requests"])
            require({d[1] for d in ref["reports"]["list"]} == {case["only"]}, key)
        if "expected" in case:
            same(key + " syntax", 0, ref["syntax"]["errors"])
            same(key + " requests", case["requests"], ref["requests"])
            same(key + " diagnostics", case["expected"], [d[1] for d in ref["reports"]["list"]])
        try:
            if key in OPENED or key in RECHECK:
                shifted[key] = opened_reason(case, ref, out, coverage)
                shifted[key]["rejected"] = opened_controls(case, ref, out)
            else:
                validate(case, ref, out, {}, [], coverage)
        except (ValueError, KeyError, TypeError, IndexError, AssertionError) as error:
            issues.append([key, str(error)[:250]])
    same("expanded source counts", plan["groups"], dict(sizes))
    expected = OPENED if "grace" in sizes else RECHECK
    record(target / "summary.json", dict(reference=REV, groups=sizes, failures=issues, coverage=coverage,
                                        openedGrace=shifted,
                                        files={p.name: sha(p) for p in (inputs, oracle, native)}))
    print("Additional test inputs", dict(sizes), "differences", len(issues), flush=True)
    for problem in issues:
        print(problem[0], problem[1][:120], flush=True)
    require(not issues, "additional C# test input comparison failed")
    same("Grace timing differences", sorted(expected), sorted(shifted))
    print("Fixed opened Grace reasons verified", sorted(shifted), flush=True)


def history(old, updated, folder):
    """Keep the original tapes intact. Observe the same 32 owner questions at every revision."""
    from Mod10 import cases, check
    repaired_inputs(old / "source")
    merged = merged_inputs()
    same("merge inputs", json.loads((old / "merged/compiler.json").read_bytes()), merged)
    same("merge revision", MERGED, json.loads((old / "merged/summary.json").read_bytes())["reference"])
    previous = folder / "previous"
    earlier = archived_inputs(previous, PREVIOUS_MERGE, create=True)
    record(folder / "previous-compiler.json", dict(reference=PREVIOUS_MERGE, files=earlier))
    build(previous / "rust/scripts/semantic/Reference/Passes.csproj", folder / "previous-build")
    same("current inputs", json.loads((updated / "compiler.json").read_bytes()), verify(updated / "source"))
    rows = list(cases(updated / "source"))
    same("authority inputs", rows, list(read(updated / "inputs.jsonl")))
    probes = [q for q in rows if q["id"].startswith("mod10/owner/")]
    same("owner probes", 32, len(probes))
    tape = folder / "owners.jsonl"
    with tape.open("xb") as out:
        for q in probes:
            out.write((json.dumps(q, separators=(",", ":"))+"\n").encode())
    answers = {}
    files = [tape, updated / "inputs.jsonl", updated / "reference.jsonl"]
    for rev, output in [(REPAIRED, old / "source/artifacts/validation"),
                        (PREVIOUS_MERGE, folder / "previous-build"), (MERGED, old / "merged/build")]:
        result = folder / (rev[:8] + "-owners.jsonl")
        files.append(result)
        run("dotnet", output / "bin/Passes/debug/KatLang.Tests.dll", tape, result)
        answers[rev] = list(read(result))
    repaired_inputs(old / "source")
    same("previous after", earlier, archived_inputs(previous, PREVIOUS_MERGE))
    same("merged after", merged, merged_inputs())
    answers[REV] = []
    for case, ref in zip(rows, read(updated / "reference.jsonl"), strict=True):
        check(case, ref)
        if case["id"].startswith("mod10/owner/"):
            answers[REV].append(ref)
    counts = defaultdict(Counter)
    changes = []
    for case, *results in zip(probes, *answers.values(), strict=True):
        key = case["id"]
        _, _, form, path, _, _ = key.split("/")
        for rev, item in zip(answers, results, strict=True):
            same(key, key, item["id"])
            if rev == MERGED:
                check(case, item)
            same(key, 0, item["syntax"]["errors"])
            same(key, [], item["requests"])
            reports = [r[1] for r in item["reports"]["list"]]
            require(reports in ([], [AMBIGUOUS]), key)
            same(key, None if reports else "admitted", item["admission"])
            same(key, not reports, bool(item["selections"]))
            timing = "early" if reports else "wait"
            counts[rev][f"{form}/{path}/{timing}"] += 1
            if reports != case["expected"]:
                changes.append([rev, key, timing])
    record(folder / "timing.json", dict(counts=counts, changed=changes, files={f.name: sha(f) for f in files}))
    print("Owner histories", {rev[:8]: dict(values) for rev, values in counts.items()}, flush=True)


def native(folder, target):
    run("cargo", "+stable", "test", "--locked", "-p", "katlang", "--lib", "--", "--ignored", "--exact",
        "semantic::semantic_tests::observe_front_end", at=RUST,
        settings={"KATLANG_SEMANTIC_INPUT": str(folder / "inputs.jsonl"),
                  "KATLANG_SEMANTIC_OUTPUT": str(target / "native.jsonl")})
    compare(folder, target)


if __name__ == "__main__":
    old, new = (Path(arg).resolve() for arg in sys.argv[1:])
    location = new / "expanded"
    require(not location.is_relative_to(ROOT), "use a fresh directory outside the checkout")
    emit(old / "source", new, location)
    reference(new, location)
    history(old, new, location)
    native(location, location)

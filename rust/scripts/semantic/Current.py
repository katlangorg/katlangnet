"""Focused MOD-10 observations on the live mainline, separate from historical tapes.

Each input tape records the expected timing before its observers run.
Only the archived 4438a02e compiler may delay a provider-only refusal.
Both revisions retain the separate controls for two marked receivers.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import hashlib
import json
import re

from Corpus import HERE, ROOT, read, require, sha
from Compare import SHARED, validate
from Decisions import same
from Evidence import (BEFORE_SUPPLY, FIRST_CERTAIN, MERGED, PREVIOUS_MERGE, archived_inputs,
                      git, merged_inputs)
from Measure import RUST, build, run
from Mod10 import NEUTRAL, REV, TEST, URL, check, owners, record, sample
from SuiteDelta import (DICTIONARY, GRACE, LITERAL, MODULE, OPENED as MARKER_CONTROLS,
                        early_report, opened_reason, test)

INVALID = "InvalidGraceMarker"
MISSING = "UndeclaredIdentifier"
OPENED = "already resolves to an opened property"
ENCLOSING = "already resolves to a parameter of an enclosing algorithm"


# At 4438a02e, pin the complete C# observations, including the selected
# systems, reports and retry which are unreachable after early refusal.
PROVIDERS = {
    "nearer/prefix/0": "7638768ef8ac6badb52fefa2bb27a1f08da3dd6cb736d272934dcbc3b2969491",
    "nearer/prefix/1": "4e7d30750d39ebb41980d574d29cf8372cc641f97e5b246c7c106e8e7c731fd7",
    "nearer/postfix/0": "f946aa9804da0282fd1076d595cc65c441f8843efa4715ba25b0f9528900c4de",
    "nearer/postfix/1": "2ae4f846ffdde2ee80fd4eb5f4d8cbc1359fd74fc1e4595a7db348d4aa26ae47",
    "same/prefix/0": "86e9117921dadfc6dd963e786b22530672b904b0f5a732722cc341891b67ed0e",
    "same/prefix/1": "402b7f5b0772a9c9f965cda1d7ab3414a175b5bb60d9bbe28f091b73ddc1a175",
    "same/postfix/0": "f9c499586b00bf36a7ada759d34c53508efb9d43cea0ddac018dc9121af6ff87",
    "same/postfix/1": "4f3c1bc581b7a569b0fc58d8a6a76ec0f928eaf5ff5a0077a2689d090bde10d5",
}


def revision(archive=None):
    versions = [PREVIOUS_MERGE, REV, FIRST_CERTAIN, BEFORE_SUPPLY]
    paths = [TEST.replace("FixedVerdict", name)
             for name in ("FixedVerdict", "GraceEffectiveness", "LoadingClauseSharedBody")]
    same("previous compiler", "ff907233ac28efe774fc96f5e2f8219d2635e33a",
         git("rev-parse", BEFORE_SUPPLY + ":dotnet").strip())
    if archive is None:
        versions.append(MERGED)
        same("mainline compiler", "9cc4b9e3d1e7ea9fdf31cb6057977fd0c7353601",
             git("rev-parse", MERGED + ":dotnet").strip())
        paths.insert(2, TEST.replace("FixedVerdict", "LanguageSpec/MaintainedDocumentationConsistency"))
    for parent, commit in zip(versions, versions[1:]):
        same("MOD-10 revision", [commit, parent], git("rev-list", "--parents", "-n", "1", commit).split())
    same("changed suites", paths, git("diff", "--name-only", PREVIOUS_MERGE, versions[-1],
                                    "--", "dotnet/tests/KatLang.Tests").splitlines())
    files = merged_inputs() if archive is None else archived_inputs(archive, BEFORE_SUPPLY)
    return dict(reference=versions[-1], history=versions, files=files)


def adjacent():
    # The additional read of A.x keeps x present even if T can change
    # another input. Moving the declaration into Far or marking the row
    # cannot on its own change a certain miss.
    for role, row in [("plain", "z"), ("prefix", "~z"), ("postfix", "z~")]:
        for member in ("other", "x"):
            for where in ("far", "inside"):
                definition = "A = " + row + "\n"
                earlier, inner = (definition, "") if where == "far" else ("", definition)
                program = ("H(0) = 42\nH(n) = {\n" + earlier + "Far = {\nT = $LOAD\n" + inner +
                           "Near = {\nG() = foo\nx.foo\n}\nNear + T." + member + " + A.x\n}\nn\n}\nH(0)")
                waiting = member == "x" and where == "inside"
                yield sample(f"adjacent/{role}/{member}/{where}", program, "public Other = 1",
                             [] if waiting else [MISSING], [MISSING] if waiting else None)


def old_markers(archive=None):
    # The InlineData literals at 288a6dd1 became named constants at b9e8299c.
    before = git("show", REV + ":" + GRACE).splitlines()
    current = ((archive or ROOT) / GRACE).read_text(encoding="utf-8-sig").splitlines()
    for line, name in [(619, "ModuleNearerThanTheProvider"), (620, "ModuleBesideTheProvider")]:
        entry = before[line - 1]
        literal = re.findall(LITERAL, entry)[-1]
        expected = entry if archive else f"    private const string {name} = {literal};"
        same("Grace control source", 1, current.count(expected))
        program = json.loads(literal)
        for form, call in [("marked", "0"), ("call", "1")]:
            yield test(f"grace/{line}/{form}", program.replace("F.G(0)", f"F.G({call})"),
                       {MODULE: "public Q = 1"})


def certain():
    # The same route may be a provisional structural hit or a provisional
    # miss. The last receiver is itself a module. Only the certain reads
    # determine the source order, diagnostic spelling and position.
    for i, (member, body, hit, miss) in enumerate([
        ("foo", "$OPEN\n        public X = k", NEUTRAL, "public k = 5"),
        ("bar", "$OPEN\n        public X = k", "public k = { public foo = 7 }", NEUTRAL),
        ("bar", "public Z = 1\n        public X = $LOAD", "public foo = 7", NEUTRAL),
    ]):
        for j, (row, column, other) in enumerate([
            ("Y.X.foo + foo", 15, None),
            ("foo + Y.X.foo", 5, None),
            ("Y.X.foo + foo + foo", 15, None),
            ("Y.X.foo + Y.X.foo + foo", 25, None),
            ("Y.X.foo + 5.foo", 17, None),
            ("Y.X.foo + 5.foo + foo", 17, None),
            ("Y.X.foo(foo)", 13, None),
            ("Y.X.foo + missing + foo", 25, 15),
            ("missing + Y.X.foo + foo", 25, 5),
        ]):
            sites = ([[8, other, 8, other + 7]] if other else []) + [[8, column, 8, column + 3]]
            for result, source in [("hit", hit), ("miss", miss)]:
                for call in (0, 1):
                    program = ("open { public k = { public " + member + " = 1 } }\n"
                               "H(0) = 42\nH(n) = {\n    Y = {\n        " + body +
                               "\n    }\n    " + row + "\n}\nH(" + str(call) + ")")
                    yield dict(sample(f"certain/{i}/{j}/{result}/{call}", program, source,
                                      [MISSING] * len(sites)), sites=sites)
    for i, (row, sites) in enumerate([
        ("Box.R", [(5, 8)]),
        ("Box.R + R", [(5, 8), (13, 14)]),
        ("T.foo + foo", [(13, 16)]),
        ("T.string.foo + foo", [(20, 23)]),
        ("T.foo(1).foo + foo", [(14, 17)]),
        ("n.foo + foo", [(13, 16)]),
        ("(T + 1).foo + foo", [(13, 16)]),
        ("[T, 2][0].foo + foo", [(15, 18)]),
    ]):
        program = "H(0) = 42\nH(n) = {\n    T = $LOAD\n    " + row + "\n}\nH(0)"
        yield dict(sample(f"edge/{i}", program, NEUTRAL, [MISSING] * len(sites)),
                   sites=[[4, a, 4, b] for a, b in sites])


def markers():
    y = "Y = { $OPEN\npublic X = k\n0 }\n"
    for role, outer, inner, row in [
        ("owner", y, "open U", "G() + Y.X.foo"),
        ("stable", y, "open U", "G() + P.k.foo"),
        ("farther", "$OPEN\n", "open U", "G()"),
        ("nearer", "open U\n", "$OPEN", "G()"),
        ("same", "", "open U, $MODULE", "G()"),
    ]:
        for form, marker in [("prefix", "~foo"), ("postfix", "foo~")]:
            for hit in (False, True):
                content = ("public k = 5" if outer == y else "public foo = 5") if hit else NEUTRAL
                text = ("open P\nP = { public k = { public foo = 1\n0 }\n0 }\nH(0) = 42\n"
                        "H(n) = {\nU = { public foo = 2 }\nOuter = {\n" + outer + "G() = { " +
                        inner + "\n" + marker + "\n}\n" + row + "\n}\nn\n}\nH(0)")
                line = text.splitlines().index(marker) + 1
                pending = role == "owner"
                case = sample(f"marker/{role}/{form}/{int(hit)}", text, content,
                              [] if pending else [INVALID], [INVALID] if pending else None)
                yield dict(case, providerOnly=role in ("nearer", "same"),
                           reason=ENCLOSING if pending and hit else OPENED, site=[line, 1, line, 5])


def supplies():
    """Keep the original C# program text, including the two paths to one provider."""
    suite = (ROOT / TEST).read_text(encoding="utf-8-sig")
    prefix, = re.findall(r'private const string UndoableReference = ' + LITERAL + ';', suite)
    table = suite.split(" LastingSupplies = new()", 1)[1].split("    };", 1)[0]
    forms = re.findall(r'\] = \((UndoableReference \+ )?' + LITERAL + r', (\d+), (\d+)\),', table)
    same("lasting supply programs", 19, len(forms))
    for i, (undoable, literal, line, col) in enumerate(forms):
        body = (json.loads(prefix) if undoable else "") + json.loads(literal)
        site = [int(line), int(col), int(line), int(col) + 4]
        for role, mark in [("prefix", "~foo"), ("postfix", "foo~")]:
            content = "public X = 1" if undoable else "public foo = 5"
            program = body.replace("$MARK", mark) + "H(0)"
            yield dict(sample(f"lasting/{i}/{role}", program, content, [INVALID]), site=site, reason=OPENED)

    # Under X, OD-D undoes the only path through Ref. A module which
    # does not undo it leaves the marker invalid, but only on selection.
    lost = [json.loads(literal) for label, literal, code, _ in DICTIONARY.findall(suite)
            if code == INVALID and "marker" in label and "~Q" in literal and "open Ref" in literal]
    same("last supply programs", 3, len(lost))
    for i, body in enumerate(lost):
        for role, mark in [("prefix", "~Q"), ("postfix", "Q~")]:
            for result, content, selected in [("gone", "public X = 1", []), ("kept", NEUTRAL, [INVALID])]:
                yield sample(f"last/{i}/{role}/{result}", body.replace("~Q", mark), content, [], selected)

    # A name may have a fixed marker reason while its ambiguity waits.
    # Two spellings of U never create a second provider.
    for i, targets in enumerate(["U, V", "U, V, $MODULE", "U, R", "R, $MODULE, U"]):
        for role, mark, col in [("prefix", "~foo", 2), ("postfix", "foo~", 1)]:
            program = ("H(0) = 42\nH(n) = {\nU = { public foo = 2 }\nV = { public foo = 3 }\n"
                       "R = U\nY = { $OPEN\npublic X = 1\n0 }\nG() = { open " + targets +
                       "\n" + mark + "\n}\nG() + Y.X\n}\nH(0)")
            codes = [INVALID, "AmbiguousOpen"] if i == 0 else [INVALID]
            sites = [[10, 1, 10, 5]] + ([[10, col, 10, col + 3]] if i == 0 else [])
            yield dict(sample(f"ambiguity/{i}/{role}", program, "public foo = 5", codes), sites=sites)


def marker(case, reply):
    key = case["id"]
    reports = reply["reports"]["list"]
    if not reports:
        first, retry = reply["selections"]
        same(key, dict(first, requests=[]), retry)
        reports = first["reports"]
    notice, *more = reports
    if reply["selections"] and key.startswith("mod10/marker/same/") and key.endswith("/1"):
        # This second error belongs only to the selection. It names
        # the identifier, while the first one covers the entire marker.
        ambiguity, = more
        line = case["site"][0]
        col = 2 if "/prefix/" in key else 1
        same(key, ["Error", "AmbiguousOpen", [line, col, line, col + 3], None],
             ambiguity[:3] + ambiguity[4:])
    else:
        same(key, [], more)
    same(key, ["Error", INVALID, case["site"], None], notice[:3] + notice[4:])
    require(case["reason"] in notice[3], (key, notice))
    return notice


# These full C# observations are unchanged from 4438a02e to b9e8299c.
# A provisional use of x itself is a separate control.
MARKED_ROWS = {
    "prefix": "5db10da24c87f29d989e12ee7d789a92e261182f9cc6e2e35e5e3193c2f319b2",
    "postfix": "3a2c4153292aebd15e351e76267480edd4303d5a534c1d1eb1c7f794820a8988",
}


def receiver(case, ref, out, coverage):
    key = case["id"]
    _, _, role, member, where = key.split("/")
    check(case, out)
    if not (where == "inside" and member == "other" and role in MARKED_ROWS):
        check(case, ref)
        validate(case, ref, out, {}, [], coverage)
        return None
    raw = json.dumps(ref, sort_keys=True, separators=(",", ":")).encode()
    same(key, MARKED_ROWS[role], hashlib.sha256(raw).hexdigest())
    check(dict(case, expected=[], selected=[MISSING]), ref)
    first, retry = ref["selections"]
    same(key, dict(first, requests=[]), retry)
    notice, = first["reports"]
    same(key, ["Error", MISSING, [7, 7, 7, 10], None], notice[:3] + notice[4:])
    same(key, [notice], out["reports"]["list"])
    same(key, ["admission", "reports", "selections"], sorted(f for f in SHARED if ref[f] != out[f]))
    same(key, [False, ["Detection"], "none"], [out[k] for k in ("published", "phases", "stop")])
    early_report(case, ref, out, notice, coverage)
    return dict(site=notice[2], code=MISSING, mainline="selection", rust="detection")


def controls(folder, target=None, *, archive=None):
    if target is None:
        target = folder
    compiler = revision(archive)
    same("control observations", compiler, json.loads((folder / "compiler.json").read_bytes()))
    files = [folder / name for name in ("inputs.jsonl", "reference.jsonl", "native.jsonl")]
    cases = [*adjacent(), *old_markers(archive)]
    same("control program count", 16, len(cases))
    same("control sources", cases, list(read(files[0])))
    coverage = defaultdict(Counter)
    changes = {}
    for case, ref, out in zip(cases, read(files[1]), read(files[2]), strict=True):
        key = case["id"]
        if key in MARKER_CONTROLS:
            if archive is not None:
                changes[key] = opened_reason(case, ref, out, coverage)
                continue
            line, = [i for i, row in enumerate(case["source"].splitlines(), 1) if "~Z" in row]
            col = case["source"].splitlines()[line - 1].index("~Z") + 1
            expected = dict(case, expected=[INVALID], selected=None, reason=OPENED,
                            site=[line, col, line, col + 2])
            for answer in (ref, out):
                check(expected, answer)
                marker(expected, answer)
            validate(case, ref, out, {}, [], coverage)
        else:
            change = receiver(case, ref, out, coverage)
            if change:
                changes[key] = change
    expected = [f"mod10/adjacent/{role}/other/inside" for role in MARKED_ROWS]
    if archive is not None:
        expected.extend(MARKER_CONTROLS)
    same("receiver and marker differences", sorted(expected), sorted(changes))
    record(target / "summary.json", dict(reference=compiler["reference"], checked=len(cases), differences=changes,
                                         coverage=coverage, files={f.name: sha(f) for f in files}))
    print("MOD-10 receiver and Grace controls", len(cases), "timing differences", len(changes))


def programs(archive):
    yield from owners()
    yield from certain()
    yield from markers()
    if archive is None:
        yield from supplies()


def compare(folder, target=None, *, archive=None):
    if target is None:
        target = folder
    compiler = revision(archive)
    same("pinned observations", compiler, json.loads((folder / "compiler.json").read_bytes()))
    same("MOD-10 sources", list(programs(archive)), list(read(folder / "inputs.jsonl")))
    files = [folder / name for name in ("inputs.jsonl", "reference.jsonl", "native.jsonl")]
    failures = []
    differences = {}
    counts = Counter()
    coverage = defaultdict(Counter)
    seen = set()
    for case, ref, out in zip(*(read(file) for file in files), strict=True):
        key = case["id"]
        require(key not in seen, key)
        seen.add(key)
        counts[key.split("/")[1]] += 1
        try:
            check(case, out)
            if "sites" in case:
                same(key, case["sites"], [d[2] for d in out["reports"]["list"]])
            if "reason" in case:
                same(key, marker(case, ref), marker(case, out))
            if archive is not None and case.get("providerOnly"):
                name = key.removeprefix("mod10/marker/")
                raw = json.dumps(ref, sort_keys=True, separators=(",", ":")).encode()
                same(key, PROVIDERS[name], hashlib.sha256(raw).hexdigest())
                ambiguous = name.startswith("same/") and name.endswith("/1")
                selected = [INVALID, "AmbiguousOpen"] if ambiguous else [INVALID]
                check(dict(case, expected=[], selected=selected), ref)
                same(key, ["admission", "reports", "selections"], sorted(f for f in SHARED if ref[f] != out[f]))
                same(key, [False, ["Detection"], "none"], [out[k] for k in ("published", "phases", "stop")])
                early_report(case, ref, out, marker(case, ref), coverage)
                differences[key] = dict(site=case["site"], reason=case["reason"],
                                        mainline="selection", selected=selected, rust="detection")
            else:
                check(case, ref)
                validate(case, ref, out, {}, [], coverage)
        except (ValueError, KeyError, TypeError, IndexError, AssertionError) as error:
            failures.append([key, str(error)[:250]])
    groups = dict(owner=32, certain=108, edge=8, marker=20)
    if archive is None:
        groups.update(lasting=38, last=12, ambiguity=8)
    same("MOD-10 groups", groups, dict(counts))
    record(target / "summary.json", dict(reference=compiler["reference"], groups=counts, failures=failures, coverage=coverage,
                                         providerOnly=differences, files={f.name: sha(f) for f in files}))
    print("MOD-10", compiler["reference"], dict(counts), "provider only", len(differences), "other differences", len(failures))
    for key, error in failures[:10]:
        print(key, error)
    require(not failures, "unexpected mainline differences")
    expected = sorted("mod10/marker/" + name for name in PROVIDERS) if archive is not None else []
    same("provider-only cases", expected, sorted(differences))


def measure(folder, *, historical=False):
    require(not folder.is_relative_to(ROOT), "use a fresh directory outside the checkout")
    folder.mkdir()
    archive = folder / "source" if historical else None
    if archive is not None:
        archived_inputs(archive, BEFORE_SUPPLY, create=True)
    baseline = revision(archive)
    record(folder / "compiler.json", baseline)
    observer = folder / "build"
    project = (archive or ROOT) / HERE.relative_to(ROOT) / "Reference/Passes.csproj"
    build(project, observer)
    for path, cases, observe in [(folder, list(programs(archive)), compare),
                                 (folder / "controls", [*adjacent(), *old_markers(archive)], controls)]:
        if path != folder:
            path.mkdir()
            record(path / "compiler.json", baseline)
        inputs = path / "inputs.jsonl"
        with inputs.open("xb") as tape:
            for case in cases:
                tape.write((json.dumps(case, separators=(",", ":")) + "\n").encode())
        run("dotnet", observer / "bin/Passes/debug/KatLang.Tests.dll", inputs, path / "reference.jsonl")
        same("MOD-10 reference after observation", baseline, revision(archive))
        run("cargo", "+stable", "test", "--locked", "-p", "katlang", "--lib", "--", "--ignored", "--exact",
            "semantic::semantic_tests::observe_front_end", at=RUST,
            settings={"KATLANG_SEMANTIC_INPUT": str(inputs), "KATLANG_SEMANTIC_OUTPUT": str(path / "native.jsonl")})
        observe(path, archive=archive)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path)
    cli.add_argument("--historical", action="store_true", help="use a separate archive of 4438a02e")
    args = cli.parse_args()
    measure(args.folder.resolve(), historical=args.historical)

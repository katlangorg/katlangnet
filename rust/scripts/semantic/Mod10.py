"""Compare owner-sensitive MOD-10 timing with the independent 288a6dd1 C# revision.

Keep inputs, observer tapes and results separate from Measure.py and Merged.py.
Only the written test and the accepted rule set expectations. No evaluator is
needed to compare the admission and requested materialization of a clause.
"""
from collections import Counter, defaultdict
from pathlib import Path
import io
import json
import re
import subprocess
import sys
import zipfile

from Corpus import HERE, ROOT, require, read, sha
from Compare import validate
from Decisions import same
from Evidence import SOURCES, blob_id, git, objects
from Measure import RUST, build, run

REV = "288a6dd1ee8d147fc8dfc33257e1440a02011380"
TEST = "dotnet/tests/KatLang.Tests/FixedVerdictTests.cs"
LAW = "docs/constitution/constitution.md"
URL = "https://katlang.org/fixed-verdicts/a.kat"
AMBIGUOUS = "AmbiguousOpen"
NEUTRAL = "public unrelated = 1"


def record(path, value):
    with path.open("x", encoding="utf8", newline="\n") as out:
        json.dump(value, out, sort_keys=True, indent=2)
        out.write("\n")


def verify(source, create=False):
    same("MOD-10 compiler", "55a1f19b5490b77930f3b8942f8481eb7199c660", git("rev-parse", REV + ":dotnet").strip())
    inputs = objects(REV)
    same("MOD-10 source count", 1877, len(inputs))
    inputs[LAW] = "f6764cc529dfeaa82e0af0a3eb476f23faa4c8c0"
    same("MOD-10 tests", "4d658ac9ef5b6cbf21af688259933720dcefddcb", inputs[TEST])
    if create:
        source.mkdir()
        data = subprocess.check_output(["git", "archive", "--format=zip", REV, "--", *SOURCES, LAW], cwd=ROOT)
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            for entry in archive.infolist():
                if entry.is_dir():
                    continue
                path = source / entry.filename
                require(path.resolve().is_relative_to(source.resolve()) and entry.filename in inputs, entry.filename)
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as out:
                    out.write(archive.read(entry))
    for file in (HERE / "Reference").iterdir():
        if file.suffix not in (".cs", ".csproj"):
            continue
        key = file.relative_to(ROOT).as_posix()
        path = source / key
        inputs[key] = blob_id(file.read_bytes())
        if create:
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as out:
                out.write(file.read_bytes())
    actual = {f.relative_to(source).as_posix() for f in source.rglob("*") if f.is_file()}
    require(actual == inputs.keys(), "unexpected MOD-10 reference files")
    for key, blob in inputs.items():
        same(key, blob, blob_id((source / key).read_bytes()))
    return dict(revision=REV, files=inputs)


def sample(key, text, body, fixed, selected=None):
    text = text.replace("$CALL", "H(0)").replace("$OPEN", "open $MODULE")
    text = text.replace("$MODULE", f"'{URL}'").replace("$LOAD", f"load('{URL}')")
    require("$" not in text, key)
    return dict(id="mod10/" + key, source=text, modules={URL: body}, expected=fixed, selected=selected)


def changeable(script, args):
    # The pinned raw C# string has four substitutions and no escapes.
    parts = json.loads("[" + args.replace("targets: ", "") + "]")
    use, call = parts[:2]
    targets = parts[-1] if "targets: " in args else "Ref"
    extra = parts[2] if len(parts) == 3 and "targets: " not in args else ""
    return (script.replace("{{use}}", use).replace("{{call}}", call)
            .replace("{{targets}}", targets).replace("{{extraOpen}}", extra))


def cases(source):
    lines = (source / TEST).read_text(encoding="utf-8-sig").splitlines()
    start = next(i for i, line in enumerate(lines) if "static string ChangeableOpen(" in line) + 1
    end = lines.index('        """;', start)
    script = "\n".join(line[8:] for line in lines[start:end])
    for number in [218, 220, 222, 224, 226, 228, 231, 234, 236, 238, 241, 243, 245, 247, 250, 252, 255,
                   346, 348, 350, 352, 355, 357, 360, 362]:
        entry = lines[number - 1].split('] = new(', 1)[1]
        require("DiagnosticCode.AmbiguousOpen" in lines[number], f"case at {number}")
        if entry.startswith("ChangeableOpen("):
            text = changeable(script, entry.removeprefix("ChangeableOpen(").removesuffix("),"))
        else:
            text = json.JSONDecoder().raw_decode(entry)[0]
        if "$CALL" not in text:
            yield sample(f"fixed/{number}", text, "public A = 1", [AMBIGUOUS])
        else:
            answer, = re.findall(r'"(public [^"]+)"', lines[number])
            yield sample(f"changes/{number}/binds", text, answer, [], [])
            yield sample(f"changes/{number}/neutral", text, NEUTRAL, [], [AMBIGUOUS])
    yield from owners()


def owners():
    # Same row with the route settled by P or dependent on the pending module.
    for role, receiver in [("bare", "x"), ("plain", "x"), ("prefix", "~x"), ("postfix", "x~")]:
        use = "foo" if role == "bare" else "A.foo"
        for edge in ("Y.X.foo", "P.k.foo"):
            for label, body in [("binds", "public k = 5"), ("neutral", NEUTRAL)]:
                for call in (0, 1):
                    text = ("open P\nP = {\n    public k = {\n        public foo = 1\n        0\n    }\n    0\n}\n"
                            "H(0) = 42\nH(n) = {\n    A = " + receiver +
                            "\n    U = { public foo = 2 }\n    V = { public foo = 3 }\n"
                            "    Outer = {\n        Y = {\n            $OPEN\n            public X = k\n"
                            "            0\n        }\n        G() = {\n            open U, V\n            " +
                            use + "\n        }\n        G() + " + edge + "\n    }\n    n\n}\n" + f"H({call})")
                    pending = edge.startswith("Y.")
                    selected = ([] if label == "binds" else [AMBIGUOUS]) if pending else None
                    yield sample(f"owner/{role}/{edge}/{label}/{call}", text, body,
                                 [] if pending else [AMBIGUOUS], selected)


def check(row, actual):
    key = row["id"]
    same(key, key, actual["id"])
    same(key, 0, actual["syntax"]["errors"])
    same(key, [], actual["requests"])
    same(key, row["expected"], [d[1] for d in actual["reports"]["list"]])
    selected = row["selected"]
    same(key, None if selected is None else "admitted", actual["admission"])
    attempts = actual["selections"]
    same(key, selected is not None, bool(attempts))
    for attempt in attempts:
        same(key, selected, [d[1] for d in attempt["reports"] or []])
        same(key, None if selected else "admitted", attempt["admission"])
    if attempts:
        same(key, [URL], attempts[0]["requests"])


def compare(inputs, reference, native, output):
    sizes = Counter()
    coverage = defaultdict(Counter)
    issues = []
    observed = set()
    for case, ref, out in zip(read(inputs), read(reference), read(native), strict=True):
        key = case["id"]
        require(key not in observed, key)
        observed.add(key)
        sizes[key.split("/")[1]] += 1
        check(case, ref)
        try:
            check(case, out)
            validate(case, ref, out, {}, [], coverage)
        except (ValueError, KeyError, TypeError, IndexError, AssertionError) as error:
            issues.append([key, str(error)[:250]])
    same("MOD-10 counts", dict(fixed=17, changes=16, owner=32), dict(sizes))
    record(output, dict(reference=REV, groups=sizes, checked=len(observed), failures=issues, coverage=coverage,
                        files={p.name: sha(p) for p in (inputs, reference, native)}))
    print("MOD-10", REV, dict(sizes), "differences", len(issues), flush=True)
    for problem in issues:
        print(problem[0], problem[1][:120], flush=True)
    require(not issues, "MOD-10 comparison failed")


def reference(folder):
    source = folder / "source"
    pinned = verify(source, create=True)
    record(folder / "compiler.json", pinned)
    inputs = folder / "inputs.jsonl"
    with inputs.open("xb") as stream:
        for case in cases(source):
            stream.write((json.dumps(case, separators=(",", ":")) + "\n").encode())
    build(source / HERE.relative_to(ROOT) / "Reference/Passes.csproj", folder / "build")
    observer = folder / "build/bin/Passes/debug/KatLang.Tests.dll"
    run("dotnet", observer, inputs, folder / "reference.jsonl")
    same("MOD-10 compiler after", pinned, verify(source))


def native(folder, target):
    inputs = folder / "inputs.jsonl"
    out = target / "native.jsonl"
    run("cargo", "+stable", "test", "--locked", "-p", "katlang", "--lib", "--", "--ignored", "--exact",
        "semantic::semantic_tests::observe_front_end", at=RUST,
        settings={"KATLANG_SEMANTIC_INPUT": str(inputs), "KATLANG_SEMANTIC_OUTPUT": str(out)})
    compare(inputs, folder / "reference.jsonl", out, target / "summary.json")


if __name__ == "__main__":
    location = Path(sys.argv[1]).resolve()
    require(not location.is_relative_to(ROOT), "use a fresh directory outside the checkout")
    location.mkdir()
    reference(location)
    native(location, location)

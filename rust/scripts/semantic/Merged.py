"""Observe the merged main independently of the two historical references.

Use the same native tapes for historical cases and a fresh tape for additions.
Never substitute an old Grace control or a MOD-10 timing exception here.
"""
from collections import Counter, defaultdict
from pathlib import Path
import json
import sys

from Compare import validate
from Corpus import HERE, ROOT, TOTAL, read, require, sha
from Decisions import same
from Evidence import MERGED, merged_inputs, repaired_inputs
from Measure import RUST, build, run
import ReviewCompare as review

sys.path.insert(1, str(HERE.parent))
from syntax import Compare as raw

RAW_FAILURE = "portable/output-spread-marked-reader-of-a-repeated-name"


def save(path, data):
    with path.open("x", encoding="utf8", newline="\n") as out:
        json.dump(data, out, sort_keys=True, indent=2)
        out.write("\n")


def portable(folder):
    base = folder / "source"
    repaired_inputs(base)

    def corpus(root):
        spec = root / "conformance"
        for name in json.loads((spec / "cases.json").read_bytes())["files"]:
            for case in json.loads((spec / name).read_bytes()):
                yield name, case["id"], case

    historical = {(name, key): case for name, key, case in corpus(base)}
    same("pinned cases", 1088, len(historical))
    seen = set()
    for name, key, case in corpus(ROOT):
        require(key not in seen, key)
        seen.add(key)
        if (name, key) in historical:
            same(key, historical.pop((name, key)), case)
            continue
        yield dict(id="portable/" + key, source=case["source"], case=case, feature=name)
        for i, probe in enumerate(case.get("probes", [])):
            yield dict(id=f"portable/{key}/probe-{i}", source=probe["source"], probe=probe, feature=name)
    require(not historical and len(seen) == 1102, "unexpected merged corpus change")


def raw_additions(rows, target):
    """Use the same strict token, span, AST and diagnostic check on the new inputs."""
    target.mkdir()
    before, reference, native = (target / name for name in ("input.jsonl", "reference.jsonl", "rust.jsonl"))
    raw.inputs(before, (dict(id=row["id"], source=row["source"], feature=row["feature"],
                             syntax="malformed" if row["id"] == RAW_FAILURE else "clean",
                             expected_code=row.get("case", {}).get("expectedDiagnosticCode"),
                             fragment=row.get("case", {}).get("expectedParseDiagnosticFragment"))
                        for row in rows))
    env = raw.environment()
    reader, _ = raw.build_reader(ROOT, target, env)
    run("dotnet", reader, before, reference)
    env.update(KATLANG_RAW_INPUT=str(before), KATLANG_RAW_OUTPUT=str(native))
    raw.checked_test(["cargo", "+stable", "test", "--locked", "-p", "katlang", "--lib", "--",
                      "--ignored", "--nocapture", "--exact", "frontend::raw_tests::export"], env)
    raw.compare(before, reference, native, target)
    totals = raw.read(target / "summary.json")["totals"]
    same("merged raw additions", [23, 22, 1, 0],
         [totals[k] for k in ("attempted", "clean", "correct_rejections", "unexecuted")])


def check(case, ref, out, stats):
    key = case["id"]
    if key.startswith("review-limit/"):
        if key == review.PLAIN:
            case = dict(case, expected=["UndeclaredIdentifier"], selection=[])
        if key.startswith(review.OWNER) and not case["selection"]:
            case = dict(case, joined="admitted")
        review.expected(case, ref)
        if key == "review-limit/next/C3/64":
            return review.settlement(case, ref, out, stats)
        if "rejected" in ref:
            return review.preparse(ref, out)
        ref, out, charges = review.work_limits(case, ref, out)
    else:
        charges = []
    row = validate(case, ref, out, {}, [], stats)
    if charges:
        row["workBounds"] = charges
    if "case" in case or "probe" in case:
        malformed = key == RAW_FAILURE
        same(key, malformed, bool(out["syntax"]["errors"]))
        item = case.get("case", {})
        if item.get("outcome") == "ParseError":
            same(key, "raw" if malformed else "elaboration", row["boundary"])
            require(item["expectedDiagnosticCode"] in row["codes"] and row["admission"] is None, key)
        else:
            require(row["admission"] == "admitted" and not row["errors"], key)
    return row


def compare(target, groups):
    stats = defaultdict(Counter)
    issues = []
    totals = Counter()
    seen = set()
    with (target / "observations.jsonl").open("xb") as tape:
        for inputs, outputs, count in groups:
            samples = read(inputs)
            reference = read(target / (inputs.stem + "-current.jsonl"))
            for case, ref, out in zip(samples, reference, read(outputs), strict=True):
                key = case["id"]
                require(key not in seen, key)
                seen.add(key)
                totals[inputs.stem] += 1
                try:
                    record = check(case, ref, out, stats)
                    tape.write((json.dumps(record, separators=(",", ":")) + "\n").encode())
                except (ValueError, KeyError, TypeError, IndexError, AssertionError) as error:
                    issues.append([key, str(error)])
            same(inputs.stem, count, totals[inputs.stem])
    hashes = {p.name: sha(p) for paths in groups for p in paths[:2]}
    hashes.update({p.name: sha(p) for p in target.glob("*.jsonl")})
    save(target / "summary.json", dict(reference=MERGED, groups=totals, files=hashes,
                                       checked=len(seen), failures=issues, coverage=stats))
    print("Merged main", MERGED, dict(totals), "differences", len(issues), flush=True)
    for error in issues[:8]:
        print(error[0], error[1][:260], flush=True)
    require(not issues, "merged comparison failed")


def measure(folder, target):
    target.mkdir()
    baseline = merged_inputs()
    save(target / "compiler.json", baseline)
    extras = list(portable(folder))
    same("additional cases and probes", [14, 9],
         [sum(k in row for row in extras) for k in ("case", "probe")])
    raw_additions(extras, target / "raw")
    before = target / "additions.jsonl"
    after = target / "additions-native.jsonl"
    with before.open("xb") as stream:
        for row in extras:
            stream.write((json.dumps(row, separators=(",", ":")) + "\n").encode())
    groups = [(before, after, 23), (folder / "review-inputs.jsonl", folder / "review-results.jsonl", 177),
              (folder / "all.jsonl", folder / "source-results.jsonl", TOTAL)]
    output = target / "build"
    build(HERE / "Reference/Passes.csproj", output)
    observer = output / "bin/Passes/debug/KatLang.Tests.dll"
    for inputs, _, _ in groups:
        run("dotnet", observer, inputs, target / (inputs.stem + "-current.jsonl"))
    same("merged reference after observation", baseline, merged_inputs())
    run("cargo", "+stable", "test", "--locked", "-p", "katlang", "--lib", "--", "--ignored", "--exact",
        "semantic::semantic_tests::observe_front_end", at=RUST,
        settings={"KATLANG_SEMANTIC_INPUT": str(before), "KATLANG_SEMANTIC_OUTPUT": str(after)})
    compare(target, groups)


if __name__ == "__main__":
    location = Path(sys.argv[1]).resolve(strict=True)
    measure(location, location / "merged")

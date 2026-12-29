"""Independent disposition of the two Q-56 differences in the strict raw run.

Owner decision for M3 on 2026-12-22. Never rewrite, filter or re-grade the raw
files. Re-read all observations, verify counts, and accept only the two exact
records whose *first* diagnostic is misclassified by the pinned .NET runtime.
Check the fixed reference separately and require exact agreement throughout.
"""
import argparse
import decimal
import hashlib
import itertools
import json
from pathlib import Path

import Compare
import Historical
from Evidence import candidate as verify_candidate

FIRST = "[]a*, >= .f2*[x]meta meta x-02*metaload# comment\npublic\tx*1.01e-999999991__2.0e-1"
MINIMUM = "1.0e-1000000000"
PAIRS = {
    "noise/4101": (FIRST, "1.01e-999999991__2", 58, 2, 10),
    "exponent/" + MINIMUM: (MINIMUM, MINIMUM, 0, 1, 1),
}
COUNTS = {"portable": 3091, "generated": 13117, "suites": 18300}
REPAIRED_ADDITIONS = 41
BOUND_CONSTANTS = 643
SUPPORT = {"1e-1000000000", "1.0e-999999999", "0e-1000000000"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_number(literal):
    # For a coefficient C with n digits and quantum q, C < 10^n.
    # If n + q <= -6177 then the exact value is below half of 10^-6176.
    written, power = literal.replace("_", "").split("e")
    digits = written.replace(".", "")
    quantum = int(power) - len(written.partition(".")[2])
    bound = len(digits) + quantum
    require(int(digits) > 0 and bound <= -6177, "not a strict underflow")
    context = decimal.Context(prec=34, rounding=decimal.ROUND_HALF_EVEN, Emin=-6143, Emax=6144,
                              clamp=1, traps=[])
    rounded = context.create_decimal(literal.replace("_", ""))
    require(context.Etiny() == -6176 and rounded.is_zero() and context.flags[decimal.Underflow]
            and context.flags[decimal.Inexact] and not context.flags[decimal.Overflow],
            "independent Decimal128 context did not underflow")
    return dict(literal=literal, digits=digits, quantum=quantum, strictUpperPowerOfTen=bound,
                rounded=str(rounded), flags=sorted(k.__name__ for k, v in context.flags.items() if v))


def audit_record(case, ref, live):
    key = case["id"]
    source, literal, start, line, column = PAIRS[key]
    require(case == {"id": key, "source": source} and source[start:start+len(literal)] == literal,
            f"witness changed {key}")
    faulty = [t for t in ref["tokens"] if t[6]]
    token = ["Number", start, start + len(literal), line, column, [False, "0", 0], True]
    require(Compare.emit(faulty) == Compare.emit([token]), f"token changed {key}")
    span = [line, column, line, column + len(literal)]
    first_ref = ["Lexer", "NumberLiteralTooLarge", 3, "Error", span, "Number literal is too large."]
    first_live = ["Lexer", "InvalidNumberLiteral", 43, "Error", span,
                  "Number literal is too small to represent as a nonzero value."]
    require(Compare.emit(ref["diagnostics"][0]) == Compare.emit(first_ref) and ref["blocked"] is True,
            f"reference changed {key}")
    expected = dict(ref, diagnostics=[first_live, *ref["diagnostics"][1:]])
    require(all(Compare.emit(expected[k]) == Compare.emit(live[k]) for k in expected),
            f"non-Q-56 difference {key}")
    return dict(id=key, source=source, oracle=verify_number(literal), reference=first_ref, rust=first_live)


def check_stream(folder, identity, gen, historical, sources, repaired):
    require(gen["seed"] == Compare.SEED and gen["script"] == Compare.digest(Path(Compare.__file__))
            and gen["candidate"] == identity and gen["units"] == Compare.digest(folder / "units.bin")
            == "3260c2f4ac609f13cd341f6fe102e93d302fe16d03fee4d54e7f4f45fee3d0af",
            "different candidate, generator or reference unit data")
    tests = (Compare.HERE / "Suites.txt").read_text(encoding="utf-8").splitlines()
    tally = Compare.read(folder / "suite-counts.json")
    require(len(tests) == 67 and sorted(tally) == tests and min(tally.values()) > 0
            and Compare.read(folder / "suite-sources.json") == {p: sources[p] for p in tests},
            "empty, missing or altered test sources")
    counts = dict(COUNTS, suites=sum(tally.values()))
    target = COUNTS["suites"] + (0 if historical else REPAIRED_ADDITIONS)
    require(counts["suites"] == target, "unexpected suite discovery")
    composite = sum(row["id"].rsplit("/", 1)[1].startswith("bound-")
                    for row in Compare.records(folder / "suite-literals.jsonl"))
    require(composite == BOUND_CONSTANTS, "constant concatenation or interpolation discovery changed")
    results = zip(*(Compare.records(folder / (name + ".jsonl"))
                    for name in ("input", "reference", "rust")), strict=True)
    observed = Compare.collections.Counter(row["id"].removeprefix("suite/").rsplit("/", 2)[0]
                                          for row in Compare.records(folder / "suite-literals.jsonl"))
    require(observed == tally, "suite discovery count drift")
    audited = {}
    support = set()
    seen = set()
    verified = {}
    raw = hashlib.sha256()
    observed_tags = {stem: Compare.observed(folder / (stem + ".jsonl")) for stem in ("reference", "rust")}
    require(observed_tags == Compare.read(folder / "observations.json"), "tag coverage drift")
    planned = {"portable": Compare.portable(repaired), "generated": Compare.generated(),
               "suites": Compare.records(folder / "suite-literals.jsonl")}
    for group, count in counts.items():
        here = folder / group
        report = Compare.read(here / "summary.json")
        paths = [here / p for p in ("input.jsonl", "reference.jsonl", "rust.jsonl")]
        require(report["files"] == {p.name: Compare.digest(p) for p in paths}, f"hash drift {group}")
        coverage = Compare.read(here / "coverage.json")
        require(coverage["discovered"] == coverage["paired"] == count and not coverage["unexecuted_ids"]
                and not coverage["unexecuted"], "coverage drift " + group)
        red = 0
        actual = 0
        errors = Compare.records(here / "differences.jsonl")
        for row in itertools.zip_longest(*(Compare.records(p) for p in paths),
                                         Compare.records(here / "results.jsonl"), planned[group]):
            require(None not in row, f"incomplete group {group}")
            case, ref, live, result, intended = row
            require(Compare.emit(case) == Compare.emit(intended), f"input drift {group}: {actual}")
            require(Compare.emit(next(results)) == Compare.emit((case, ref, live)), "group stream drift")
            key = case["id"]
            require(key == ref["id"] == live["id"] == result["id"] and key not in seen, key)
            seen.add(key)
            actual += 1
            raw.update((Compare.emit(row) + "\n").encode())
            require(set(ref) == set(live) == set("id tokens diagnostics limits blocked errors reserved height tree".split()), key)
            different = sorted(k for k in ref if Compare.emit(ref[k]) != Compare.emit(live[k]))
            require(different == result["differences"], f"classification mismatch {key}")
            expected = Compare.judge(case, ref)
            require(all(result[k] == value for k, value in expected.items()), f"wrong outcome {key}")
            if group == "portable":
                require(case["syntax"] == expected["raw"], "portable syntax drift " + key)
            if group == "portable" and ref["blocked"]:
                require(key.startswith("case/") and case["outcome"] == "ParseError"
                        and expected["raw"] == "malformed", f"unexpected portable rejection {key}")
            if different:
                require(Compare.emit(next(errors)) == Compare.emit(
                    dict(case=case, fields=different, reference=ref, rust=live)), "wrong record " + key)
                require(historical and group == "generated" and key in PAIRS and different == ["diagnostics"],
                        f"unapproved difference {key}")
                audited[key] = audit_record(case, ref, live)
                red += 1
            if key.startswith("exponent/") and case["source"] in SUPPORT:
                s = case["source"]
                if s.startswith("0"):
                    require(not ref["blocked"] and ref["tokens"][0][5] == [False, "0", -6176], s)
                else:
                    require(ref["blocked"] and ref["diagnostics"][0][1] == "InvalidNumberLiteral", s)
                support.add(s)
        totals = report["totals"]
        require(count == actual == totals["attempted"] and totals["unexecuted"] == 0
                and red == totals["disagreements"], f"inventory {group}")
        require(next(errors, None) is None, f"unrecorded difference {group}")
        verified[group] = totals
    require(next(results, None) is None, "more raw observations than reported")
    require(set(audited) == (set(PAIRS) if historical else set()) and support == SUPPORT,
            "missing defect, changed verdict or missing adjacent control")
    require(verified["portable"]["correct_rejections"] == 53, "raw reference verdicts changed")
    return dict(candidate=identity, generator=gen, comparisons=verified,
                pairStreamSha256=raw.hexdigest(), exceptions=audited, controls=sorted(support),
                strict="FAIL" if historical else "PASS", undisposed=0)


def audit(folder, current):
    identity = verify_candidate(folder / "manifest.tsv")
    require(verify_candidate(current / "manifest.tsv") == identity, "inconsistent candidate")
    gen = Compare.read(folder / "generator.json")
    new = Compare.read(current / "generator.json")
    inputs = Compare.read(current / "reference-inputs.json")
    require(inputs == Compare.repaired_inputs(current / "source"), "changed repaired reference")
    # Independently pin the solution after the four observer registrations.
    require(inputs["dotnet/KatLang.slnx"] == "1fd724e8c3a60734a1d1dc3c8ad1534dffef83fcd36408418328cb593183bba7",
            "unexpected observer projects or solution edits")
    require(new["checkout"] == Compare.git("rev-parse", "HEAD").strip() and
            new["reference"] == Historical.REPAIRED and
            gen == dict(new, reference=Historical.ORIGINAL, replay=Compare.digest(Path(Historical.__file__))),
            "wrong reference revision or script")
    sources = Historical.archive()
    require(sources == Compare.read(folder / "original.json"), "pinned source hash drift")
    tests = (Compare.HERE / "Suites.txt").read_text(encoding="utf-8").splitlines()
    live_sources = {p: Compare.digest(current / "source" / p) for p in tests}
    old = check_stream(folder, identity, gen, True, sources, current / "source")
    live = check_stream(current, identity, new, False, live_sources, current / "source")
    for path, expected in sources.items():
        require(Compare.digest(folder / "source" / path) == expected, "changed archived source " + path)
    for name in Historical.ADAPTER:
        path = Compare.HERE / "Reference" / name
        require(Compare.digest(folder / "source" / path.relative_to(Compare.ROOT)) == Compare.digest(path),
                "different observer " + name)
    links = Historical.evidence(folder, current, verify=True)
    require(links == Compare.read(folder / "mapping.json") and links["paired"] == sum(COUNTS.values()),
            "incomplete mapping")
    return dict(candidate=identity, original=old, repaired=live,
                paired=links["paired"], additional=len(links["repairedOnly"]))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original", type=Path)
    cli.add_argument("current", type=Path)
    opts = cli.parse_args()
    print(json.dumps(audit(opts.original.resolve(), opts.current.resolve()), indent=2))

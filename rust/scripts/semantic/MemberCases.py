"""Pin side-by-side member suggestions, separate from the historical variants."""
from collections import Counter, defaultdict
from pathlib import Path
import json
import sys

from Compare import validate
from Corpus import HERE, read, require, sha
from Decisions import same
from Variants import member_case_inputs


def check(inputs, reference):
    pins = json.loads((HERE / "MemberPins.json").read_bytes())
    same("case inputs", pins["inputs"], sha(inputs))
    same("C# suggestions", pins["reference"], sha(reference))
    count = 0
    for case, source, answer in zip(member_case_inputs(), read(inputs), read(reference), strict=True):
        key = case["id"]
        same(key, case, source)
        same(key, key, answer["id"])
        issue, = answer["reports"]["list"]
        same(key, "UndeclaredIdentifier", issue[1])
        suggestion = case["suggestion"]
        if suggestion is None:
            require("Did you mean" not in issue[3], key)
        else:
            require(issue[3].endswith(f"Did you mean 'M.{suggestion}'?"), key)
        count += 1
    same("member case coverage", pins["count"], count)


def compare(inputs, reference, results, summary):
    check(inputs, reference)
    stats = defaultdict(Counter)
    cases = []
    for case, ref, out in zip(read(inputs), read(reference), read(results), strict=True):
        row = validate(case, ref, out, {}, [], stats)
        cases.append({"id": row["id"], "suggestion": case["suggestion"], "codes": row["codes"]})
    with summary.open("x", encoding="utf-8", newline="\n") as log:
        json.dump({"total": len(cases), "coverage": stats, "cases": cases}, log, indent=2)
        log.write("\n")
    print("Verified", len(cases), "case and distance observations")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        check(*map(Path, sys.argv[1:]))
    elif len(sys.argv) == 5:
        compare(*map(Path, sys.argv[1:]))
    else:
        raise SystemExit("inputs reference [results summary]")

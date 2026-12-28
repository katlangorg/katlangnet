"""Submit the body of an expression wrapper directly to the host algorithm entry.

C# checks expressions. An admitted wrapper or one refused for a semantic
reason already passed structural preflight including the wrapper. Cases
where the wrapper itself fails preflight have no such reference result.
"""
from collections import Counter
import json
from pathlib import Path
import sys

from Corpus import HERE, read, require, sha
from Decisions import host_answer, same

BLOCKS = 23729
CONTROLS = ["algorithm-limit/true", *[f"algorithm-limit/levels/{n}" for n in (1, 8, 16)]]


def witnesses(original, controls, excluded):
    pins = json.loads((HERE / "Reference.json").read_bytes())
    same("pinned host observations", pins["host.jsonl"], sha(original))
    count = 0
    for case in read(original):
        node = case["nodes"][case["root"]]["parts"]
        if node[0] != "Block":
            excluded["no outer block"] += 1
        elif case["violation"] == "structure":
            excluded["wrapper failed preflight"] += 1
        else:
            count += 1
            yield case, node[1], host_answer(case)
    same("eligible blocks", BLOCKS, count)
    same("excluded", {"no outer block": 1084, "wrapper failed preflight": 42}, excluded)
    for key, case in zip(CONTROLS, read(controls), strict=True):
        same("independent host control", key, case["id"])
        same(key, "admitted", case["violation"])
        root = case["nodes"][case["root"]]["parts"]
        same(key, "Block", root[0])
        n = 1 if key == CONTROLS[0] else 3 * int(key.rsplit("/", 1)[1]) + 3
        same(key, n, len(case["bodies"]))
        yield case, root[1], host_answer(case)


def submission(case, root):
    require(type(root) is int and 0 <= root < len(case["bodies"]), case["id"])
    return {**{k: case[k] for k in ("id", "levels", "bodies", "nodes")}, "root": root}


def prepare(original, controls, target):
    with target.open("x", encoding="utf-8", newline="\n") as out:
        ids = set()
        for case, root, _ in witnesses(original, controls, Counter()):
            require(case["id"] not in ids, case["id"])
            ids.add(case["id"])
            out.write(json.dumps(submission(case, root), separators=(",", ":")) + "\n")
    same("direct algorithm count", BLOCKS + len(CONTROLS), len(ids))
    print("Prepared", len(ids), "direct algorithms", sha(target), "C# controls", sha(controls))


def check(controls, target):
    pins = json.loads((HERE / "AlgorithmPins.json").read_bytes())
    same("C# control observations", pins["controls"], sha(controls))
    same("direct algorithms", pins["inputs"], sha(target))


def compare(original, controls, target, results, summary):
    check(controls, target)
    counts, excluded, differences, stops = Counter(), Counter(), [], []
    paired = zip(witnesses(original, controls, excluded), read(target), read(results), strict=True)
    for (case, root, expected), given, actual in paired:
        key = case["id"]
        same(key, submission(case, root), given)
        same(key, key, actual["id"])
        if actual.get("code") == "ResourceLimitExceeded":
            stops.append({"reference": expected, "native": actual})
        elif actual != expected:
            differences.append({"id": key, "expected": expected, "actual": actual})
        else:
            same(key, expected, actual)
            counts[case["violation"]] += 1
    total = sum(counts.values()) + len(stops) + len(differences)
    with summary.open("x", encoding="utf-8", newline="\n") as out:
        json.dump({"submissions": total, "agreements": counts, "excluded": excluded,
                   "stops": stops, "unexpected": differences,
                   "reference": "C# checks the enclosing expression. Rust checks the body directly.",
                   "overlap": BLOCKS, "independentControls": CONTROLS}, out, indent=2)
        out.write("\n")
    require(not differences, (len(differences), differences[:3]))
    same("unexpected resource stops", [], stops)
    same("attempts", BLOCKS + len(CONTROLS), total)
    print("Direct algorithms", total, "agreements", sum(counts.values()), "resource stops", len(stops))


if __name__ == "__main__":
    if len(sys.argv) == 4:
        prepare(*map(Path, sys.argv[1:]))
    elif len(sys.argv) == 6:
        compare(*map(Path, sys.argv[1:]))
    else:
        raise SystemExit("original controls inputs [results summary]")

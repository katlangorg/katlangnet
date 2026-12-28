"""Compare the elaborated M3 statements and the definitions in their types.

Run from rust/proofs. A fresh replay may provide an explicit library root.
The export mode is for the inspected M3 build only, outside the working tree.
"""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


NAMES = "6497554983994da90a4d76a69736e73b3aaf7aef80ce1d157348ed5c112ce026"
BASELINE = "2b76ca4c714795b8893f58695e22d5f841d8b07961faa78b0a897fbc2795f33c"
SCRIPT = Path(__file__).resolve().with_suffix(".lean")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_map(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        entries = list(csv.DictReader(stream, delimiter="\t"))
    names = sorted(row["previous"] for row in entries)
    check(len(set(names)) == len(names) == 2731, "Incomplete M3 theorem list")
    check(digest("".join(n + "\n" for n in names).encode()) == NAMES, "Changed M3 theorem list")
    return {entry["previous"]: entry for entry in entries}


def inspect(stream):
    graph = {}
    for line in stream:
        entry = json.loads(line)
        name = entry["name"]
        check(name not in graph, f"Duplicate declaration {name}")
        refs = set(entry.pop("refs"))
        # Preserve the order of the constructor list and term graph. Only
        # outgoing reference order is incidental to the traversal.
        entry["refs"] = sorted(refs)
        exact = json.dumps(entry, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        graph[name] = (entry["kind"], digest(exact.encode()), refs)
    for name, (_, _, refs) in graph.items():
        check(refs <= graph.keys(), f"Missing dependencies of {name}")
    return graph


def closure(graph, root):
    seen = set()
    pending = [root]
    while pending:
        n = pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(graph[n][2] - seen)
    return seen


def surfaces(graph, names):
    # The sorted full set handles recursion, mutual inductives and shared
    # subgraphs without a dependency-order or iteration assumption.
    encoded = {n: bytes.fromhex(record[1]) for n, record in graph.items()}
    for n in sorted(names):
        check(graph[n][0] == "theorem", f"No theorem {n}")
        body = b"".join(encoded[k] for k in sorted(closure(graph, n)))
        yield n, graph[n][1], digest(body)


def table(records):
    return "".join("\t".join(row) + "\n" for row in records).encode()


def compare(before, current, claims):
    check(before.keys() == current.keys() == claims.keys(), "Incomplete comparison")
    direct, indirect, errors = [], [], []
    for name, (statement, surface) in current.items():
        prior, old_surface = before[name]
        same = surface == old_surface
        if prior != statement:
            direct.append(name)
        elif not same:
            indirect.append(name)
        if claims[name]["status"] == "replayed" and (prior != statement or not same):
            errors.append(name)
    print(f"M3 statements {len(current)}, directly changed {len(direct)}, "
          f"changed through definitions {len(indirect)}, unchanged {len(current)-len(direct)-len(indirect)}")
    if errors:
        raise ValueError(f"{len(errors)} changed guarantees marked replayed: " + ", ".join(errors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path)
    parser.add_argument("--claims", type=Path, default=Path("M3-claims.tsv"))
    parser.add_argument("--baseline", type=Path, default=Path("M3-surfaces.tsv"))
    parser.add_argument("--write-baseline", type=Path)
    parser.add_argument("--details", type=Path)
    args = parser.parse_args()
    claims = read_map(args.claims)
    env = os.environ.copy()
    if args.library:
        root = args.library.resolve(strict=True)
        check((root / "KatLangRust.olean").is_file(), "Missing compiled root")
        env["LEAN_PATH"] = str(root) + os.pathsep + env["LEAN_PATH"]
    with tempfile.TemporaryDirectory(prefix="katlang-claims-") as directory:
        output = Path(directory) / "claims.jsonl"
        env["KATLANG_CLAIM_SURFACE"] = str(output)
        env["KATLANG_CLAIM_MAP"] = str(args.claims.resolve(strict=True))
        subprocess.run(["lean", "-DwarningAsError=true", str(SCRIPT)], env=env, check=True)
        with output.open(encoding="utf8") as stream:
            graph = inspect(stream)
    records = list(surfaces(graph, claims))
    print("M3 statement closure", len(graph), "local declarations")
    if args.details:
        with args.details.open("x", encoding="utf8") as stream:
            json.dump(dict(declarations={k: (t, h, sorted(r)) for k, (t, h, r) in graph.items()},
                           surfaces=records), stream, sort_keys=True)
    if args.write_baseline:
        check(args.library is not None, "Select the reviewed M3 library explicitly")
        data = table(records)
        check(digest(data) == BASELINE, "The selected library does not match the M3 baseline")
        with args.write_baseline.open("xb") as stream:
            stream.write(data)
        return
    data = args.baseline.read_bytes()
    check(digest(data) == BASELINE, "M3 statement baseline changed")
    old = {n: (s, h) for n, s, h in (row.split("\t") for row in data.decode().splitlines())}
    compare(old, {n: (s, h) for n, s, h in records}, claims)


if __name__ == "__main__":
    main()

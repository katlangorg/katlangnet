"""Pin every M4 proposition, required theorem and reachable local definition.

Run from rust/proofs. A proposal is a separate, exclusive write outside
the checkout. Verification never refreshes its own expected results.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from ClaimSurface import SCRIPT, check, closure, digest, inspect, surfaces, table


NAMES = "2306a4bc76b28c5cffffae164264a1c803cbbd468081f5ae853f4e0b27443e91"
BASELINE = "042b8a8a70683eefbaff6a4bf363932a651d33cfe9ba8e76543c9440fcdb62c3"
REQUIRED = "07c4898e3fc89ce3ccc36f133a5a1f8e2805e99424ce8aa5b99267c4cd838210"
STATEMENTS = "af1ba1c31c47a92fc5c9dd9671c62af656ef947878af1ce10fe561204aeef274"
LEAN = ["lean", "-DwarningAsError=true"]
PROOFS = Path(__file__).resolve().parents[1] / "proofs"


def measure(env):
    with tempfile.TemporaryDirectory(prefix="katlang-goals-") as directory:
        request = Path(directory) / "roots.txt"
        output = Path(directory) / "goals.jsonl"
        request.write_bytes(b"RustM4\n")
        process = {**env, "KATLANG_CLAIM_MAP": str(request), "KATLANG_CLAIM_SURFACE": str(output)}
        subprocess.run([*LEAN, str(SCRIPT)], env=process, check=True)
        with output.open(encoding="utf8") as stream:
            names = sorted(json.loads(next(stream)))
            check(len(set(names)) == len(names) == 45, "Incomplete M4 proposition list")
            check(digest("".join(n + "\n" for n in names).encode()) == NAMES, "Changed M4 propositions")
            graph = inspect(stream)
    records = {}
    visited = set()
    for name in names:
        kind, statement, _ = graph[name]
        check(kind == "def" or kind.startswith("inductive "), f"Expected a definition or structure for {name}")
        # A structure's fields occur in the types of its constructors.
        terms = closure(graph, name)
        visited.update(terms)
        body = b"".join(bytes.fromhex(graph[n][1]) for n in sorted(terms))
        records[name] = (statement, digest(body))
    check(visited == graph.keys(), "Unreachable entries in the M4 export")
    print(f"M4 statement closure {len(visited)} local declarations")
    return records


def required_claims(env):
    # The required list and the compiled declaration must both be present.
    # Trusted names alone would permit adding a False premise to a theorem.
    root = (PROOFS / "KatLangRust.lean").read_text(encoding="utf8")
    names = sorted(re.findall(r"^#print axioms (RustM4\.\S+)$", root, re.M))
    data = "".join(n + "\n" for n in names).encode()
    check(len(set(names)) == len(names) == 6198, "Incomplete M4 theorem list")
    check(digest(data) == REQUIRED, "Changed M4 theorem list")
    with tempfile.TemporaryDirectory(prefix="katlang-statements-") as directory:
        request = Path(directory) / "roots.txt"
        output = Path(directory) / "statements.jsonl"
        request.write_bytes(b"theorems\n" + data)
        process = {**env, "KATLANG_CLAIM_MAP": str(request), "KATLANG_CLAIM_SURFACE": str(output)}
        subprocess.run([*LEAN, str(SCRIPT)], env=process, check=True)
        with output.open(encoding="utf8") as stream:
            graph = inspect(stream)
    print(f"M4 required statement closure {len(graph)} local declarations")
    return {name: (claim, deps) for name, claim, deps in surfaces(graph, names)}


def false_premise(lib, env, expected):
    goal = "RustM4.FixedMiss.Receiver.miss"
    with tempfile.TemporaryDirectory(prefix="katlang-premise-") as directory:
        root = Path(directory)
        shutil.copyfile(Path("lean-toolchain"), root / "lean-toolchain")
        shutil.copytree(lib / "Proofs", root / "Proofs")
        env = {**env, "LEAN_PATH": str(root) + os.pathsep + env["LEAN_PATH"]}
        compile_changed("Proofs/M4/FixedMiss", lambda s: s.replace(
            "theorem Receiver.miss (u :", "theorem Receiver.miss (_impossible : False) (u :", 1), root, env)
        diff = changes(expected, required_claims(env))
        check(diff == {goal: "direct"}, f"Inconclusive M4 false-premise control: {diff}")
        print(f"Rejected extra False premise in {goal}")


def changes(expected, measured):
    check(expected.keys() == measured.keys(), "Different M4 propositions")
    return {n: ("direct" if expected[n][0] != measured[n][0] else "dependency")
            for n in measured if expected[n] != measured[n]}


def compile_changed(module, change, root, env):
    path = Path(module + ".lean")
    before = (PROOFS / path).read_text(encoding="utf8")
    after = change(before)
    check(after != before, f"Control did not change {module}")
    (root / path).write_text(after, encoding="utf8", newline="\n")
    compiled = root / path.with_suffix(".olean")
    compiled.unlink()
    subprocess.run([*LEAN, "-o", str(compiled), str(path)], cwd=root, env=env, check=True)
    check(compiled.is_file(), f"Missing control output for {module}")


def control(lib, env, expected, case):
    # Use separate libraries. The caller's verified files are never opened
    # for writing. The compiled root imports ActualRows through its original
    # name, so it sees the altered obligation and the fresh trivial witness.
    with tempfile.TemporaryDirectory(prefix="katlang-weakened-") as directory:
        root = Path(directory)
        shutil.copyfile(Path("lean-toolchain"), root / "lean-toolchain")
        shutil.copytree(lib / "Relations", root / "Relations")
        env = {**env, "LEAN_PATH": str(root) + os.pathsep + env["LEAN_PATH"]}
        if case == "direct":
            shutil.copytree(lib / "Proofs", root / "Proofs")
            goal = "RustM4.Completion.SourceVerdict"
            reason = "direct"
            compile_changed("Relations/M4/Completion", lambda s: re.sub(
                r"(?ms)^def SourceVerdict : Prop :=.*?(?=^/-- A saved first-requiring row)",
                "def SourceVerdict : Prop := True\n\n", s, count=1), root, env)
            compile_changed("Proofs/M4/ActualRows", lambda s:
                            s + f"\ntheorem RustM4.Fixture.weakened : {goal} := trivial\n", root, env)
        elif case == "structural":
            goal = "RustM4.HostTree.StructuralAgreement"
            reason = "dependency"
            compile_changed("Relations/M4/HostImage", lambda s:
                            s.replace("clausePatternsAgree p q = true ↔ p = q",
                                      "clausePatternsAgree p q = true → p = q", 1), root, env)
        elif case == "numeric":
            # Make the numeric precondition impossible for a shared identity.
            # Both public verdict statements must detect the change.
            compile_changed("Relations/M4/Obligations", lambda s:
                            s.replace("HostTree.Distinct g e ∨ HostTree.Plain g",
                                      "HostTree.Distinct g e ∨ (HostTree.Plain g ∧ False)", 1), root, env)
            diff = changes(expected, measure(env))
            check(diff == {"RustM4.HostVerdict": "dependency", "RustM4.SubmissionVerdict": "dependency"},
                  f"Inconclusive M4 numeric control: {diff}")
            print("Rejected impossible numeric condition in both M4 host verdicts")
            return
        elif case == "modules":
            goal = "RustM4.Completion.SourceLookup"
            reason = "dependency"
            before = ('x root i first.unit u "A" "a" "X"', 'y root j second.unit v "B" "b" "Y"')
            after = ('x root i second.unit v "A" "b" "Y"', 'y root j first.unit u "B" "a" "X"')

            def swap(text):
                for actual, altered in zip(before, after, strict=True):
                    check(text.count(actual) == 1, f"Missing module holder: {actual}")
                    text = text.replace(actual, altered)
                return text

            compile_changed("Relations/M4/RequiredViews", swap, root, env)
        else:
            check(case == "site", f"Unknown control: {case}")
            goal = "RustM4.Completion.ReportHistory"
            reason = "dependency"
            compile_changed("Relations/M4/RequiredViews", lambda s:
                            s.replace(" ∧ e.site = some site ∧", " ∧", 1), root, env)
        diff = changes(expected, measure(env))
        check(diff == {goal: reason}, f"Inconclusive M4 weakening control for {goal}: {diff}")
        if case == "modules":
            print(f"Rejected swapped M4 modules in {goal}")
        else:
            print(f"Rejected weakened M4 {reason} {goal}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--controls", action="store_true")
    modes.add_argument("--write-proposal", type=Path)
    args = parser.parse_args()
    env = os.environ.copy()
    if args.library:
        lib = args.library.resolve(strict=True)
        check((lib / "KatLangRust.olean").is_file(), "Missing compiled root")
        env["LEAN_PATH"] = str(lib) + os.pathsep + env["LEAN_PATH"]
    measured = measure(env)
    theorems = required_claims(env)
    if args.write_proposal:
        path = args.write_proposal.resolve()
        check(args.library is not None, "Select a compiled library for the proposal")
        check(not path.is_relative_to(Path.cwd().resolve().parents[1]) and
              not path.is_relative_to(PROOFS.parents[1]), "Write the proposal outside the checkout")
        data = table((n, *v) for n, v in measured.items())
        second = path.with_suffix(".theorems.tsv")
        check(second != path and not second.exists(), "Use a fresh name for both proposals")
        claims = table((n, *v) for n, v in theorems.items())
        with path.open("xb") as stream:
            stream.write(data)
        with second.open("xb") as stream:
            stream.write(claims)
        print("Proposed M4 surface SHA-256", digest(data))
        print("Proposed M4 theorem SHA-256", digest(claims))
        return
    data = (PROOFS / "M4-surfaces.tsv").read_bytes()
    check(digest(data) == BASELINE, "M4 proposition baseline changed")
    old = {n: (s, h) for n, s, h in (row.split("\t") for row in data.decode().splitlines())}
    diff = changes(old, measured)
    check(not diff, f"Changed M4 statements or dependencies: {diff}")
    print(f"Verified {len(measured)} M4 proposition digests {BASELINE}")
    claims = (PROOFS / "M4-theorems.tsv").read_bytes()
    check(digest(claims) == STATEMENTS, "M4 theorem baseline changed")
    old_claims = {n: (s, h) for n, s, h in (row.split("\t") for row in claims.decode().splitlines())}
    diff = changes(old_claims, theorems)
    check(not diff, f"Changed M4 theorems or dependencies: {diff}")
    print(f"Verified {len(theorems)} M4 required theorem digests {STATEMENTS}")
    if args.controls:
        check(args.library is not None, "Use a fresh library for controls")
        for case in ("direct", "site", "modules", "structural", "numeric"):
            control(lib, env, old, case)
        false_premise(lib, env, old_claims)


if __name__ == "__main__":
    main()

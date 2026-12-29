"""Replay M2 on both public APIs and both real CLI processes. Run the new M3 witnesses separately."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys

from Compare import HERE, ROOT, RUST, checked_test, records, write_json
from Evidence import candidate, digest, repaired_inputs
from M2Inputs import extended, fingerprint, historical


def groups():
    yield from historical()
    sources = extended()
    yield "extended", sources, list(range(len(sources)))


def normalized(observation):
    """The Rust public record exposes name and raw value of a publication."""
    pubs = observation["pubs"] or []
    if len(pubs) > 1 or any(p["raw"] is None or p["EmittedCount"] != 1 for p in pubs):
        raise ValueError(f"unrepresentable publication {pubs}")
    return dict(observation, pubs=[{key: p[key] for key in ["Name", "raw"]} for p in pubs])


def process(binary, source, env):
    result = subprocess.run([binary, "eval", source], cwd=ROOT, env=env, capture_output=True)
    return [result.returncode, result.stdout.decode("utf-8"), result.stderr.decode("utf-8")]


def same(a, b):
    # Compare JSON scalars strictly (e.g. true and 1 differ).
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def check_stage_boundary(differences, expected, actual, pairs):
    """Keep the M3 disagreement in its historical packet. Both live
    consumers must also run LoadElaborationGuard after ParseSyntax."""
    index = extended().index('open "here"\n2')
    blame = {"Start": {"Line": 1, "Column": 6}, "End": {"Line": 1, "Column": 12}, "IsEmpty": False}
    lexical = "Double-quoted strings are not supported. Write text in single quotes: 'text'."
    unavailable = ("This program uses load, but module elaboration is unavailable in the current parser/run "
                   "configuration. Provide a downloader/module loader, or remove load usage.")

    issues = [("UnsupportedDoubleQuotedString", lexical), ("LoadElaborationUnavailable", unavailable)]
    messages = [dict(code=code, Message=msg, Span=blame, inner=None, innerSpan=None,
                     counts=None, callee=None, contexts=[]) for code, msg in issues]
    reference = dict(source=extended()[index], kind="ParseFailure", observation=messages, pubs=None)
    triple = [1, "", "".join("[1:6] " + msg + "\r\n" for _, msg in issues)]
    if differences:
        raise RuntimeError(f"unexpected public results, strict disagreements {len(differences)}")
    if (len(pairs) != 19 or not same(expected[index], reference)
            or not same(actual[index], normalized(reference))
            or not same(pairs[index], [extended()[index], triple, triple])):
        raise RuntimeError("expected both ordered diagnostics at the recovered open site")
    print("Zero public disagreements. Both load-site diagnostics verified through library and CLI.")


def run(out, manifest):
    if out.resolve().is_relative_to(ROOT):
        raise ValueError("use a new directory outside the checkout")
    out.mkdir(parents=True)
    identity = candidate(manifest)
    root = out / "source"
    write_json(out / "reference-inputs.json", repaired_inputs(root, create=True))
    print("Working-tree manifest", identity, flush=True)
    (out / "manifest.tsv").write_bytes(manifest.read_bytes())
    env = {k: v for k, v in os.environ.items()
           if not k.upper().startswith(("KATLANG_REGENERATE_", "KATLANG_FORCE_INVOCATION_PLANS"))}
    build = out / "artifacts"
    for project in [root / HERE.relative_to(ROOT) / "Public/Public.csproj",
                    root / "dotnet/src/KatLang.CLI/KatLang.CLI.csproj"]:
        subprocess.run(["dotnet", "build", project, "--artifacts-path", build, "-c", "Debug", "--nologo"],
                       cwd=root, env=env, check=True)
    reader = build / "bin/Public/debug/Public.dll"
    reference = build / "bin/KatLang.CLI/debug/KatLang.CLI.exe"
    library = reader.with_name("KatLang.dll")
    if digest(library) != digest(reference.with_name("KatLang.dll")):
        raise RuntimeError("C# CLI and public observer use different libraries")
    # Ask Cargo for the exact workspace executable, including any target-dir override.
    result = subprocess.run(["cargo", "build", "--locked", "-p", "katlang-cli", "--message-format=json"],
                            cwd=RUST, env=env, check=True, stdout=subprocess.PIPE)
    (out / "cargo-build.jsonl").write_bytes(result.stdout)
    artifacts = [json.loads(row) for row in result.stdout.splitlines()]
    binary, = [Path(row["executable"]) for row in artifacts
               if row["reason"] == "compiler-artifact" and row.get("executable")
               and row["target"]["name"] == "katlang"
               and Path(row["target"]["src_path"]).resolve() == RUST / "katlang-cli/src/main.rs"]
    binaries = {str(f): digest(f) for f in [reader, library, reference, reference.with_suffix(".dll"), binary]}
    print(binaries, flush=True)
    selections = list(groups())
    sources = [s for _, items, _ in selections for s in items]
    if sum(len(items) for _, items, _ in selections[:-1]) != 4348 or sum(
            len(ii) for _, _, ii in selections[:-1]) != 97:
        raise RuntimeError("incomplete historical comparison")
    file = out / "input.json"
    write_json(file, sources)
    net = out / "reference.jsonl"
    live = out / "rust.jsonl"
    subprocess.run(["dotnet", reader, file, net], cwd=ROOT, env=env, check=True)
    env.update(KATLANG_EXECUTION_INPUT=str(file), KATLANG_EXECUTION_OUTPUT=str(live))
    checked_test(["cargo", "test", "--locked", "-p", "katlang", "--test", "public_observer", "--",
                  "--ignored", "--nocapture", "--exact", "public_execution"], env)
    expected, actual = list(records(net)), list(records(live))
    if len(sources) != len(expected) or len(sources) != len(actual):
        raise RuntimeError("unexpected observation count")
    summary = {}
    differences = []
    at = 0
    for name, items, indexes in selections:
        verdicts = Counter()
        publications = 0
        for i, source in enumerate(items):
            left, right = expected[at + i], actual[at + i]
            if left["source"] != source or right["source"] != source:
                raise RuntimeError("source mismatch or reordering")
            verdicts[left["kind"]] += 1
            publications += int(bool(left["pubs"]))
            if not same(normalized(left), right) or right["kind"] not in ("Success", "ParseFailure", "EvalFailure"):
                differences.append([name, "library", i, left, right])
        pairs = []
        for i in indexes:
            left = process(reference, items[i], env)
            right = process(binary, items[i], env)
            pairs.append([items[i], left, right])
            if left != right or left[0] != int(expected[at + i]["kind"] != "Success"):
                differences.append([name, "cli", i, left, right])
        write_json(out / (name + "-process.json"), pairs)
        summary[name] = dict(library=len(items), cli=len(indexes), outcomes=verdicts, publications=publications,
                             library_inputs=fingerprint(items), cli_inputs=fingerprint([items[i] for i in indexes]),
                             differences=sum(1 for row in differences if row[0] == name))
        print(name, summary[name], flush=True)
        at += len(items)
    write_json(out / "disagreements.json", differences)
    write_json(out / "summary.json", dict(candidate=identity, python=sys.version, groups=summary, binaries=binaries,
                                          evidence={p.name: digest(p) for p in out.iterdir() if p.is_file()}))
    if candidate(manifest) != identity:
        raise RuntimeError("working tree changed")
    if repaired_inputs(root) != json.loads((out / "reference-inputs.json").read_bytes()):
        raise ValueError("repaired public observer inputs changed")
    check_stage_boundary(differences, expected[-19:], actual[-19:], pairs)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path)
    cli.add_argument("manifest", type=Path)
    opts = cli.parse_args()
    run(opts.out.resolve(), opts.manifest.resolve())

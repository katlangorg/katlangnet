"""Run one serial semantic comparison, keeping the complete ordered answers.

Use an absent output directory. A stage can be invoked separately after a
repair. Each writer refuses to replace existing observations.
"""
from pathlib import Path
import os
import subprocess
import sys

import Grace
from Corpus import ROOT, HERE, require

RUST = ROOT / "rust"
PY = [sys.executable, "-X", "utf8", "-B"]


def run(*args, at=ROOT, settings=None):
    cmd = list(map(str, args))
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("KATLANG_REGENERATE_", "KATLANG_HOST_", "KATLANG_SEMANTIC_"))}
    env.update(settings or {})
    print("+", subprocess.list2cmdline(cmd), flush=True)
    child = subprocess.run(cmd, cwd=at, env=env)
    print("exit", child.returncode, flush=True)
    if child.returncode:
        raise SystemExit(child.returncode)


def build(project, output):
    run("dotnet", "build", project, "--artifacts-path", output, "--nologo")


def inputs(folder, output):
    root = folder / "source"
    here = root / HERE.relative_to(ROOT)
    run(*PY, HERE / "Corpus.py", "inventory", folder)
    build(here / "Inputs/Inputs.csproj", output)
    build(here.parent / "syntax/Reference/Raw.csproj", output)
    generator = output / "bin/Inputs/debug/Inputs.dll"
    raw = output / "bin/Raw/debug/KatLang.Tests.dll"
    run("dotnet", generator, folder / "decisions.jsonl")
    run("dotnet", generator, "--host", folder / "host.jsonl")
    run("dotnet", generator, "--host-sharing", folder / "sharing.jsonl")
    from Decisions import sharing
    sharing(folder)
    run("dotnet", generator, "--host-limits", folder / "algorithm-controls.jsonl")
    run(*PY, HERE / "AlgorithmEntries.py", folder / "host.jsonl", folder / "algorithm-controls.jsonl",
        folder / "algorithm-inputs.jsonl")
    run("dotnet", generator, "--structure", folder / "structure.jsonl")
    run("dotnet", raw, "--suites", root, HERE / "Suites.txt", folder / "suites.jsonl")
    run(*PY, here / "Programs.py", folder / "decisions.jsonl", folder / "semantic.jsonl")
    run(*PY, here / "ReviewCases.py", folder / "integration.jsonl")
    run(*PY, here / "DeferredCases.py", folder / "fixed.jsonl")
    run(*PY, HERE / "Variants.py", folder)
    run(*PY, HERE / "Corpus.py", "join", folder)
    run(*PY, HERE / "ReviewInputs.py", folder / "review-inputs.jsonl")
    run(*PY, HERE / "Variants.py", "--member-cases", folder / "member-inputs.jsonl")


def reference(folder, output):
    from Corpus import inventory
    inventory(folder / "source")
    build(folder / "source" / HERE.relative_to(ROOT) / "Reference/Passes.csproj", output)
    observer = output / "bin/Passes/debug/KatLang.Tests.dll"
    run("dotnet", observer, folder / "all.jsonl", folder / "reference.jsonl")
    Grace.write(folder)
    run("dotnet", observer, folder / "grace.jsonl", folder / "grace-reference.jsonl")
    run(*PY, HERE / "Corpus.py", "freeze", folder)
    run("dotnet", observer, folder / "member-inputs.jsonl", folder / "member-reference.jsonl")
    run(*PY, HERE / "MemberCases.py", folder / "member-inputs.jsonl", folder / "member-reference.jsonl")
    run("dotnet", observer, folder / "review-inputs.jsonl", folder / "review-reference.jsonl")
    run(*PY, HERE / "ReviewCompare.py", folder / "review-inputs.jsonl", folder / "review-reference.jsonl",
        folder / "all.jsonl")


def native(folder, host):
    require((folder / "frozen.json").is_file(), "missing C# freeze")
    selector = ["--test", "host_observer"] if host else ["--lib"]
    key = "KATLANG_HOST" if host else "KATLANG_SEMANTIC"
    source, target, test = (("host", "host-results", "observe_host_graphs")
                            if host else ("all", "source-results", "semantic::semantic_tests::observe_front_end"))
    tapes = [(source, target)]
    if host:
        import AlgorithmEntries
        AlgorithmEntries.check(folder / "algorithm-controls.jsonl", folder / "algorithm-inputs.jsonl")
        tapes.append(("algorithm-inputs", "algorithm-results"))
        from Decisions import sharing
        sharing(folder)
        tapes.append(("sharing", "sharing-results"))
    else:
        import MemberCases
        import ReviewCompare
        MemberCases.check(folder / "member-inputs.jsonl", folder / "member-reference.jsonl")
        tapes.append(("member-inputs", "member-results"))
        ReviewCompare.check_pins(folder / "review-inputs.jsonl", folder / "review-reference.jsonl")
        tapes.append(("review-inputs", "review-results"))
    for before, after in tapes:
        settings = {key + "_INPUT": str(folder / f"{before}.jsonl"),
                    key + "_OUTPUT": str(folder / f"{after}.jsonl")}
        if before == "algorithm-inputs":
            settings["KATLANG_HOST_ALGORITHM"] = "1"
        elif before == "sharing":
            settings["KATLANG_HOST_SHARING"] = "1"
        run("cargo", "+stable", "test", "--locked", "-p", "katlang", *selector,
            "--", "--ignored", "--exact", test, at=RUST, settings=settings)


def measure(folder, mode):
    stages = ("inputs", "reference", "source", "host", "compare")
    require(mode in (*stages, "all"), mode)
    if mode in ("inputs", "all"):
        folder.mkdir(parents=True, exist_ok=False)
    require(folder.is_dir(), folder)
    # The reference assembly locates the pinned tree from its output path.
    if mode in ("inputs", "all", "reference"):
        if folder.is_relative_to(ROOT):
            raise ValueError("use a new external evidence directory")
        # Inputs.dll walks up to the pinned KatLang.ebnf.
        output = folder / "source" / "artifacts" / "validation"
        print("Observer binaries", output, flush=True)
    for stage in stages if mode == "all" else (mode,):
        if stage == "inputs":
            inputs(folder, output)
        elif stage == "reference":
            reference(folder, output)
        elif stage == "compare":
            run(*PY, HERE / "Compare.py", folder)
            from Decisions import sharing
            sharing(folder, verify=True)
            run(*PY, HERE / "MemberCases.py", folder / "member-inputs.jsonl",
                folder / "member-reference.jsonl", folder / "member-results.jsonl", folder / "member-coverage.json")
            run(*PY, HERE / "AlgorithmEntries.py", folder / "host.jsonl", folder / "algorithm-controls.jsonl",
                folder / "algorithm-inputs.jsonl", folder / "algorithm-results.jsonl", folder / "algorithm-coverage.json")
            run(*PY, HERE / "ReviewCompare.py", folder / "review-inputs.jsonl",
                folder / "review-reference.jsonl", folder / "review-results.jsonl", folder / "review-coverage.json")
        else:
            native(folder, stage == "host")


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve(), sys.argv[2] if len(sys.argv) > 2 else "all")

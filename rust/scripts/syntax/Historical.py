"""Replay the original M3 reference against the exact same measured Rust parses.

The upstream Q-56 repair added literals to one C# suite. Preserve both original
and updated IDs. Reuse an observation only for identical input and budget, in
order, and never modify the observers' original outputs.
"""
import argparse
import hashlib
import io
import itertools
from pathlib import Path
import shutil
import subprocess
import zipfile

import Compare
from Evidence import ROOT, candidate, digest, git

ORIGINAL = "572356ded0acf1957603f9c0c3dfc720b422ef79"
REPAIRED = "3db93d45781636cf946cc66d0ab10f64eb14dc04"
CHANGED = "dotnet/tests/KatLang.Tests/LexerNumericLiteralConversionTests.cs"
LEXER = "dotnet/src/KatLang/Lexer.cs"
SOURCES = ("global.json", "KatLangVersion.props", "README.md", "LICENSE",
           "NOTICE", "PATENTS", "dotnet/src/KatLang")
ADAPTER = ("Raw.csproj", "Program.cs", "Suites.cs")


def archive(destination=None):
    names = (Compare.HERE / "Suites.txt").read_text(encoding="utf-8").splitlines()
    if (git("rev-parse", "HEAD").strip() != REPAIRED or
            git("diff", "--name-only", ORIGINAL, REPAIRED).splitlines() != [LEXER, CHANGED] or
            git("diff", "--name-only", REPAIRED, "--", *SOURCES, *names, "conformance")):
        raise ValueError("the two references or their test inputs changed")
    files = subprocess.check_output(["git", "archive", "--format=zip", ORIGINAL,
                                     "--", *SOURCES, *names], cwd=ROOT)
    hashes = {}
    with zipfile.ZipFile(io.BytesIO(files)) as source:
        for entry in source.infolist():
            if entry.is_dir():
                continue
            name = entry.filename
            if (name in hashes or not (name in SOURCES or name in names or
                                       name.startswith("dotnet/src/KatLang/"))
                    or Path(name).is_absolute() or ".." in Path(name).parts):
                raise ValueError("invalid pinned path " + name)
            data = source.read(entry)
            hashes[name] = hashlib.sha256(data).hexdigest()
            if destination:
                path = destination / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
    if not all(p in hashes for p in (LEXER, *names)):
        raise ValueError("missing pinned file")
    return hashes


def remap(out, fresh, links, additional):
    current = zip(Compare.records(fresh / "input.jsonl"),
                  Compare.records(fresh / "rust.jsonl"), strict=True)
    prefix = "suite/" + CHANGED + "/"
    for old in Compare.records(out / "input.jsonl"):
        key = old["id"]
        for new, actual in current:
            if new["id"] != actual["id"]:
                raise ValueError("unpaired native observation " + new["id"])
            if old != new:
                if not new["id"].startswith(prefix):
                    raise ValueError("unexpected reference change " + key)
                if not key.startswith(prefix) or dict(new, id=key) != old:
                    additional.append(new["id"])
                    continue
                links[key] = new["id"]
            yield dict(actual, id=key)
            break
        else:
            raise ValueError("no native observation for " + key)
    if next(current, None) is not None or not links or not additional:
        raise ValueError("unexpected suite reconciliation")


def evidence(out, fresh, verify=False):
    links, additional = {}, []
    mapped = remap(out, fresh, links, additional)
    file = out / "rust.jsonl"
    count = 0
    if verify:
        for expected, row in zip(mapped, Compare.records(file), strict=True):
            if Compare.emit(expected) != Compare.emit(row):
                raise ValueError("changed native observation " + row["id"])
            count += 1
    else:
        with file.open("x", encoding="utf-8", newline="\n") as stream:
            for row in mapped:
                stream.write(Compare.emit(row) + "\n")
                count += 1
    return dict(paired=count, relabelled=links, repairedOnly=additional)


def replay(out, fresh):
    if out.is_relative_to(ROOT):
        raise ValueError("use a new external evidence directory")
    out.mkdir(parents=True)
    identity = candidate(fresh / "manifest.tsv")
    gen = Compare.read(fresh / "generator.json")
    if (gen["candidate"] != identity or gen["reference"] != REPAIRED or
            gen["script"] != digest(Path(Compare.__file__)) or gen["seed"] != Compare.SEED):
        raise ValueError("expected updated comparison for the same candidate")
    print("Working-tree manifest", identity, "reference", ORIGINAL, flush=True)
    shutil.copyfile(fresh / "manifest.tsv", out / "manifest.tsv")
    root = out / "source"
    Compare.write_json(out / "original.json", archive(root))
    adapter = Compare.HERE / "Reference"
    target = root / adapter.relative_to(ROOT)
    target.mkdir(parents=True)
    for name in ADAPTER:
        shutil.copyfile(adapter / name, target / name)
    env = Compare.environment()
    reader, table = Compare.build_reader(root, out, env)
    if gen["units"] != digest(table) or table.read_bytes() != (fresh / "units.bin").read_bytes():
        raise ValueError("the UTF-16 classification changed")
    Compare.write_json(out / "generator.json",
                       dict(gen, reference=ORIGINAL, replay=digest(Path(__file__))))
    inputs = out / "input.jsonl"
    reference = out / "reference.jsonl"
    rust = out / "rust.jsonl"
    Compare.inputs(inputs, itertools.chain(Compare.portable(), Compare.generated(),
                                           Compare.suites(reader, out, env, root)))
    try:
        relation = evidence(out, fresh)
        Compare.write_json(out / "mapping.json", relation)
        subprocess.run(["dotnet", reader, inputs, reference], cwd=root, env=env, check=True)
    finally:
        if candidate(out / "manifest.tsv") != identity:
            raise ValueError("candidate changed during historical comparison")
        Compare.coverage(inputs, reference, rust, out)
    Compare.summaries(out)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path, help="New external evidence directory")
    cli.add_argument("current", type=Path, help="Completed current Compare.py directory")
    opts = cli.parse_args()
    replay(opts.out.resolve(), opts.current.resolve())

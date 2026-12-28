"""Bind replay evidence to the sorted, full working-tree manifest and its live inputs."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
M2 = "f9c3810114715d51a97127c310ca56ad17b9427af5f6b0b8864f5b49b1b8fa08"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT).decode("utf-8")


REPAIRED = "3db93d45781636cf946cc66d0ab10f64eb14dc04"
SOLUTION = "dotnet/KatLang.slnx"
OBSERVERS = b"""  <Folder Name="/tools/Rust observers/">
    <Project Path="../rust/scripts/semantic/Inputs/Inputs.csproj" />
    <Project Path="../rust/scripts/semantic/Reference/Passes.csproj" />
    <Project Path="../rust/scripts/syntax/Public/Public.csproj" />
    <Project Path="../rust/scripts/syntax/Reference/Raw.csproj" />
  </Folder>
"""


def blob_id(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def observer_inputs(baseline):
    # The solution registers the four observers for the repository build.
    # Derive its exact expected bytes from the reference object. The
    # observers build individual projects from the candidate manifest.
    original = subprocess.check_output(["git", "cat-file", "blob", baseline[SOLUTION]], cwd=ROOT)
    end = b"</Solution>\n"
    if not original.endswith(end) or blob_id(original) != baseline[SOLUTION]:
        raise ValueError("unexpected reference solution")
    linked = original.removesuffix(end) + OBSERVERS + end
    return baseline | {SOLUTION: blob_id(linked)}


def repaired_inputs():
    """Bind the repaired compiler and its tests by bytes on later Rust branches."""
    def require(test, detail):
        if not test:
            raise ValueError(detail)

    paths = ["README.md", "LICENSE", "NOTICE", "PATENTS", "dotnet/", "conformance/", "global.json", "KatLangVersion.props",
             "lean/KatLangArityLaws/SignatureCompletion.lean"]

    def objects(revision):
        raw = subprocess.check_output(["git", "ls-tree", "-r", "-z", revision, "--", *paths], cwd=ROOT)
        return {s.split("\t", 1)[1]: s.split(" ", 2)[2].split("\t", 1)[0]
                for s in raw.decode().split("\0") if s}

    baseline = objects(REPAIRED)
    expected = observer_inputs(baseline)
    require(len(baseline) == 1873 and objects("HEAD") in (baseline, expected), "reference revision changed")
    pending = subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard", "-z", "--", *paths], cwd=ROOT)
    require(not pending, "untracked reference inputs")
    results = {}
    for key, blob in sorted(expected.items()):
        data = (ROOT / key).read_bytes()
        require(blob_id(data) == blob, key)
        results[key] = hashlib.sha256(data).hexdigest()
    return results


def header():
    return ["branch " + git("branch", "--show-current").strip(), "commit " + git("rev-parse", "HEAD").strip()]


def inputs():
    listed = set(git("ls-files", "--cached", "--others", "--exclude-standard", "-z").split("\0")) - {""}
    return {p for p in listed if (ROOT / p).is_file()}


def change(old, new):
    return "=" if old == new else "A" if old == "-" else "D" if new == "-" else "M"


def rows(data, live):
    lines = data.decode("utf-8").splitlines()
    if data != ("\n".join(sorted(lines)) + "\n").encode() or len(lines) != len(set(lines)):
        raise ValueError("unsorted or duplicate manifest lines")
    stamps = [row for row in lines if "\t" not in row]
    if live and stamps != header():
        raise ValueError("manifest commit or branch changed")
    seen = set()
    for row in lines:
        if row in stamps:
            continue
        name, status, old, new = row.split("\t")
        path = Path(name)
        if (not name or path.anchor or ".." in path.parts or path.as_posix() != name
                or name in seen or not (ROOT / path).resolve().is_relative_to(ROOT)):
            raise ValueError("invalid or duplicate manifest path: " + name)
        if (old == new == "-" or status != change(old, new)
                or not all(re.fullmatch(r"[a-f0-9]{64}|-", value) for value in (old, new))):
            raise ValueError("invalid manifest change: " + name)
        seen.add(name)
        yield name, new
    if not seen:
        raise ValueError("empty manifest")


def candidate(path):
    data = path.read_bytes()
    pending = inputs()
    for name, new in rows(data, True):
        local = ROOT / name
        if new == "-":
            if local.exists():
                raise ValueError("unexpected path: " + name)
        else:
            if name not in pending or digest(local) != new:
                raise ValueError("candidate drift: " + name)
            pending.remove(name)
    if pending:
        raise ValueError(f"unlisted inputs {sorted(pending)[:10]}")
    return hashlib.sha256(data).hexdigest()


def write_manifest(path, m2=None):
    """Include every tracked and non-ignored untracked input, using the M2 base when supplied."""
    if path.resolve().is_relative_to(ROOT):
        raise ValueError("write the manifest outside the checkout")
    now = {p: digest(ROOT / p) for p in inputs()}
    prior = now
    if m2 is not None:
        data = m2.read_bytes()
        if hashlib.sha256(data).hexdigest() != M2:
            raise ValueError("expected the reviewed M2 manifest")
        prior = {p: value for p, value in rows(data, False) if value != "-"}
    lines = header()
    for name in now.keys() | prior.keys():
        old, new = prior.get(name, "-"), now.get(name, "-")
        lines.append("\t".join((name, change(old, new), old, new)))
    with path.open("xb") as stream:
        stream.write(("\n".join(sorted(lines)) + "\n").encode())
    return candidate(path)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("manifest", type=Path)
    options = cli.add_mutually_exclusive_group()
    options.add_argument("--m2", type=Path, help="write relative to the reviewed M2 input manifest")
    options.add_argument("--check", action="store_true", help="verify an existing manifest")
    args = cli.parse_args()
    print(candidate(args.manifest) if args.check else write_manifest(args.manifest, args.m2))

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

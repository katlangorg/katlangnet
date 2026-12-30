"""Bind replay evidence to the sorted, full working-tree manifest and its live inputs."""
import argparse
import hashlib
import io
from pathlib import Path
import re
import subprocess
import zipfile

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


M4_START = "3f9fd170f36e4817e6321ce6b5bb58374e7bd2a40b6d1a7608c977ac97d77818"
M4_MERGE = "90b7a0c9938c45c8f52eb633f2060b0963b41516"
M4_FIRST = "cf5b4de8b0419210354d3d8f4a7b3aee7e76c824"
M4_SECOND = "6bca5dfed893d33eafdf59a7cdbdaa0a879eefee"
M4_THIRD = "20731c391ffbcf6cee432e57842765cf8c940021"
M4_FOURTH = "20e239807bc48c9ae5b765f054a68d57c25689f7"
M4_FIFTH = "dea160a7e1b63c369b6fd4220e1e50ac70ffee90"
M4_SIXTH = "e99ed896eb0ac29b2c5bb7bbe7da430cfffaecd8"
M4_SEVENTH = "33bfe1eced5f37d6d57981e56106f4fbe12e8dd6"
M4_SUPPLY_MERGE = "1ff70e4b7f44f1a137316bf3becd19531a2d0580"
MERGED = "b9e8299ce8cbf03cd42fd5675aa52f54a3f169ae"
BEFORE_SUPPLY = "4438a02e87dc08854a60e46625575358340fd5aa"
FIRST_CERTAIN = "41ea6d2f4022e444dde98ad2098ddf1c9a00f345"
PREVIOUS_MERGE = "c7bf4f8a3ac3b38305fde200cc176287e0d3d4b5"
SOURCES = ["README.md", "LICENSE", "NOTICE", "PATENTS", "dotnet/", "conformance/", "global.json",
           "KatLangVersion.props", "lean/KatLangArityLaws/SignatureCompletion.lean"]
# The reference test assembly locates the corpus using the grammar file.
# These auxiliary files are verified separately from the original 1,873.
AUXILIARY = ["KatLang.ebnf", "tutorial.md"]


def objects(revision):
    raw = subprocess.check_output(["git", "ls-tree", "-r", "-z", revision, "--", *SOURCES], cwd=ROOT)
    return {s.split("\t", 1)[1]: s.split(" ", 2)[2].split("\t", 1)[0]
            for s in raw.decode().split("\0") if s}


def reference_inputs(root, revision):
    """Verify compiler and corpus bytes independently for each comparison."""
    def require(test, detail):
        if not test:
            raise ValueError(detail)

    baseline = objects(revision)
    expected = observer_inputs(baseline)
    counts = {REPAIRED: 1873, PREVIOUS_MERGE: 1877, FIRST_CERTAIN: 1877, BEFORE_SUPPLY: 1877, MERGED: 1877}
    require(len(baseline) == counts[revision], "reference inventory changed")
    if root == ROOT:
        require(objects("HEAD") in (baseline, expected), "reference revision changed")
        pending = subprocess.check_output(
            ["git", "ls-files", "--others", "--exclude-standard", "-z", "--", *SOURCES], cwd=ROOT)
        require(not pending, "untracked reference inputs")
    results = {}
    for key, blob in sorted(expected.items()):
        data = (root / key).read_bytes()
        require(blob_id(data) == blob, key)
        results[key] = hashlib.sha256(data).hexdigest()
    return results


def merged_inputs():
    return reference_inputs(ROOT, MERGED)


def archived_inputs(root, revision, *, create=False):
    """Materialize the historical C# baseline without moving the checkout.

    Verify the original blob before adding only the four observer registrations.
    Only the semantic generator needs build products under artifacts/validation.
    """
    if revision not in (REPAIRED, PREVIOUS_MERGE, FIRST_CERTAIN, BEFORE_SUPPLY):
        raise ValueError("unexpected historical revision")
    if root.resolve().is_relative_to(ROOT):
        raise ValueError("use an isolated reference outside the checkout")
    if create:
        root.mkdir()
    baseline = objects(revision)
    auxiliary = {p: git("rev-parse", revision + ":" + p).strip() for p in AUXILIARY}
    if create:
        files = subprocess.check_output(["git", "archive", "--format=zip", revision,
                                         "--", *SOURCES, *AUXILIARY], cwd=ROOT)
        with zipfile.ZipFile(io.BytesIO(files)) as source:
            for entry in source.infolist():
                if entry.is_dir():
                    continue
                key = entry.filename
                data = source.read(entry)
                if (not (root / key).resolve().is_relative_to(root.resolve()) or
                        blob_id(data) != baseline.get(key, auxiliary.get(key))):
                    raise ValueError("unexpected historical input: " + key)
                if key == SOLUTION:
                    data = data.removesuffix(b"</Solution>\n") + OBSERVERS + b"</Solution>\n"
                target = root / key
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("xb") as out:
                    out.write(data)
    for key, blob in auxiliary.items():
        if blob_id((root / key).read_bytes()) != blob:
            raise ValueError(key)
    scripts = ROOT / "rust/scripts"
    adapters = [p for folder in ("syntax/Public", "syntax/Reference", "semantic/Inputs", "semantic/Reference")
                for p in (scripts / folder).iterdir() if p.suffix in (".cs", ".csproj")]
    # These generators read files relative to their location.
    adapters += [scripts / "semantic" / name for name in ("Programs.py", "ReviewCases.py", "DeferredCases.py")]
    for path in adapters:
        target = root / path.relative_to(ROOT)
        if create:
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as out:
                out.write(path.read_bytes())
        if digest(path) != digest(target):
            raise ValueError("observer drift: " + str(path))
    expected = baseline.keys() | auxiliary.keys() | {p.relative_to(ROOT).as_posix() for p in adapters}
    actual = {p.relative_to(root).as_posix() for p in root.rglob("*")
              if p.is_file() and not p.is_relative_to(root / "artifacts/validation")}
    if actual != expected:
        raise ValueError("unexpected file in historical observer tree")
    return reference_inputs(root, revision)


def repaired_inputs(root, *, create=False):
    return archived_inputs(root, REPAIRED, create=create)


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


def supply_merge():
    """Only the pinned mainline change may cross the M4 path boundary."""
    if git("rev-list", "--parents", "-n", "1", MERGED).split() != [MERGED, BEFORE_SUPPLY]:
        raise ValueError("unexpected Grace revision parent")
    parents = git("rev-list", "--parents", "-n", "1", M4_SUPPLY_MERGE).split()
    if parents != [M4_SUPPLY_MERGE, M4_SEVENTH, MERGED]:
        raise ValueError("unexpected M4 merge parents")
    # Compare both modes and blob IDs for every change, including deletions.
    diff = ("diff", "--raw", "--no-abbrev", "--no-renames", "-z")
    if git(*diff, M4_SEVENTH, M4_SUPPLY_MERGE) != git(*diff, BEFORE_SUPPLY, MERGED):
        raise ValueError("unexpected M4 merge content")


def m4_inputs(start, *, checkpoint=None):
    """Use the precise original M4 bytes, including pending work at task start.

    The merged index is a separate integrity check in the snapshot tool.
    Neither parent of the merge is the baseline for the M4 file delta.
    """
    data = start.read_bytes()
    if hashlib.sha256(data).hexdigest() != M4_START:
        raise ValueError("expected the original M4 starting manifest")
    expected = M4_MERGE if checkpoint is None else checkpoint
    if header() != ["branch aeneas_rust", "commit " + expected]:
        raise ValueError("unexpected M4 revision or branch")
    if checkpoint is not None:
        if not re.fullmatch(r"[a-f0-9]{40}", checkpoint):
            raise ValueError("expected a full M4 checkpoint ID")
        # Check each edge separately so a later revert cannot mask an out-of-scope edit.
        parent = M4_MERGE
        for child in (M4_FIRST, M4_SECOND, M4_THIRD, M4_FOURTH, M4_FIFTH, M4_SIXTH, M4_SEVENTH):
            if git("rev-list", "--parents", "-n", "1", child).split() != [child, parent]:
                raise ValueError("unexpected M4 checkpoint parent")
            paths = git("diff", "--no-renames", "--name-only", "-z", parent, child).split("\0")
            if any(p and not p.startswith("rust/") and p != "docs/design/formal-correspondence-ledger.md"
                   for p in paths):
                raise ValueError("unexpected path in M4 checkpoint")
            if child == checkpoint:
                break
            parent = child
        else:
            if checkpoint != M4_SUPPLY_MERGE:
                raise ValueError("unexpected M4 checkpoint")
            supply_merge()
    if git("rev-parse", M4_MERGE + "^2").strip() != BEFORE_SUPPLY:
        raise ValueError("unexpected mainline parent")
    return {p: h for p, h in rows(data, False) if h != "-"}


def manifest_lines(now, prior):
    lines = header()
    for name in now.keys() | prior.keys():
        old, new = prior.get(name, "-"), now.get(name, "-")
        lines.append("\t".join((name, change(old, new), old, new)))
    return ("\n".join(sorted(lines)) + "\n").encode()


def candidate(path, *, m4_start=None, m4_checkpoint=None):
    if m4_checkpoint is not None and m4_start is None:
        raise ValueError("a checkpoint requires the original M4 manifest")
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
    if m4_start is not None:
        final = {p: h for p, h in rows(data, True) if h != "-"}
        if data != manifest_lines(final, m4_inputs(m4_start, checkpoint=m4_checkpoint)):
            raise ValueError("unexpected M4 delta")
    return hashlib.sha256(data).hexdigest()


def write_manifest(path, m2=None, *, m4_start=None, m4_checkpoint=None):
    """Include every tracked and non-ignored untracked input, using the M2 base when supplied."""
    if path.resolve().is_relative_to(ROOT):
        raise ValueError("write the manifest outside the checkout")
    now = {p: digest(ROOT / p) for p in inputs()}
    if m2 is not None and m4_start is not None:
        raise ValueError("choose a single historical baseline")
    if m4_checkpoint is not None and m4_start is None:
        raise ValueError("a checkpoint requires the original M4 manifest")
    prior = now if m4_start is None else m4_inputs(m4_start, checkpoint=m4_checkpoint)
    if m2 is not None:
        data = m2.read_bytes()
        if hashlib.sha256(data).hexdigest() != M2:
            raise ValueError("expected the reviewed M2 manifest")
        prior = {p: value for p, value in rows(data, False) if value != "-"}
    with path.open("xb") as stream:
        stream.write(manifest_lines(now, prior))
    return candidate(path, m4_start=m4_start, m4_checkpoint=m4_checkpoint)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("manifest", type=Path)
    options = cli.add_mutually_exclusive_group()
    options.add_argument("--m2", type=Path, help="write relative to the reviewed M2 input manifest")
    options.add_argument("--check", action="store_true", help="verify an existing manifest")
    cli.add_argument("--m4-start", type=Path, help="write or verify the full delta from the original M4 input set")
    cli.add_argument("--m4-checkpoint", help="pin the full commit ID of the current M4 checkpoint")
    args = cli.parse_args()
    if args.m4_checkpoint is not None and not args.m4_start:
        cli.error("--m4-checkpoint requires --m4-start")
    if args.m4_start and args.m2:
        cli.error("--m4-start and --m2 use different baselines")
    pins = dict(m4_start=args.m4_start, m4_checkpoint=args.m4_checkpoint)
    print(candidate(args.manifest, **pins) if args.check else write_manifest(args.manifest, args.m2, **pins))

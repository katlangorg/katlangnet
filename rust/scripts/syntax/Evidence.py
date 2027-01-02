"""Bind replay evidence to the sorted, full working-tree manifest and its live inputs."""
import argparse
import hashlib
import io
import json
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
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT).decode("utf-8")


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
M4_SUPPLY_TREE = "55914059de2e458c97ad181f1c79383ee943bf6e"
M4_SUPPLY_CHECK = "fe76da4f6afc6eb87c31f7f7934636c3e50a2fdf"
M4_COMMANDS = "2270c6584786d2f20a88a16abe4afbe7fd3ab1a2"
MERGED = "b9e8299ce8cbf03cd42fd5675aa52f54a3f169ae"
M4_LIMIT_MERGE = "1b5c8b416dd19dbfdb286abddafc979234271eb9"
M4_LIMIT_TREE = "c28a8741fdaf83544ea5b9405294c2ced1028265"
M4_BEFORE_LIMITS = "e420f8a5f5ed5945e3ab580a9c9d349fba3e82f0"
LIMITS = "8cc686ac3f5df13e412f1367c74a243666a3cdbe"
# Both sides changed the instructions, so the merge has a version of its own.
INSTRUCTIONS = (":100644 100644 eb704d68166545f59840229a285a0d8f1bce49d6 "
                "07bedd4e5946b7406ff5c2138d78eaf53192660b M")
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
    if git("rev-parse", M4_SUPPLY_MERGE + "^{tree}").strip() != M4_SUPPLY_TREE:
        raise ValueError("unexpected M4 merge tree")
    # Compare both modes and blob IDs for every change, including deletions.
    diff = ("diff", "--raw", "--no-abbrev", "--no-renames", "-z")
    if git(*diff, M4_SEVENTH, M4_SUPPLY_MERGE) != git(*diff, BEFORE_SUPPLY, MERGED):
        raise ValueError("unexpected M4 merge content")


def limit_merge():
    """Accept the second mainline merge among the recorded checkpoints, and nothing else with it.

    Main ignores rust/, which this branch tracks, so that rule stays out.
    The instructions combine both sides. Every other path changes as on main.
    """
    parents = git("rev-list", "--parents", "-n", "1", M4_LIMIT_MERGE).split()
    if parents != [M4_LIMIT_MERGE, M4_BEFORE_LIMITS, LIMITS]:
        raise ValueError("unexpected parents of the second M4 merge")
    if git("merge-base", M4_BEFORE_LIMITS, LIMITS).strip() != MERGED:
        raise ValueError("unexpected base of the second M4 merge")
    if git("rev-parse", M4_LIMIT_MERGE + "^{tree}").strip() != M4_LIMIT_TREE:
        raise ValueError("unexpected tree of the second M4 merge")

    def delta(old, new):
        fields = git("diff", "--raw", "--no-abbrev", "--no-renames", "-z", old, new).split("\0")[:-1]
        return dict(zip(fields[1::2], fields[::2], strict=True))

    expected = delta(MERGED, LIMITS) | {"AGENTS.md": INSTRUCTIONS}
    if expected.pop(".gitignore", None) is None or delta(M4_BEFORE_LIMITS, M4_LIMIT_MERGE) != expected:
        raise ValueError("unexpected content of the second M4 merge")
    return sorted(expected)


def checkpoint_paths(parent, child):
    if (parent, child) == (M4_BEFORE_LIMITS, M4_LIMIT_MERGE):
        return limit_merge()
    if git("rev-list", "--parents", "-n", "1", child).split() != [child, parent]:
        raise ValueError("unexpected M4 checkpoint parent")
    paths = git("diff", "--no-renames", "--name-only", "-z", parent, child).split("\0")
    # The owner's command instructions landed between two proof checkpoints.
    # Recognize just this edge. The manifest still covers the entire tree.
    if child == M4_COMMANDS:
        if (parent != "cc5f8bc9ec133b94c3f3ac92109bf8350b1dd495"
                or paths != ["AGENTS.md", ""]
                or git("rev-parse", child + "^{tree}").strip() != "634ad4d56e1f6c423248d3af06ca885179cdb5aa"):
            raise ValueError("unexpected M4 command instructions")
        return ["AGENTS.md"]
    if any(p and not p.startswith("rust/") and p != "docs/design/formal-correspondence-ledger.md"
           for p in paths):
        raise ValueError("unexpected path in M4 checkpoint")
    return sorted(p for p in paths if p)


def committed_inputs(commit, hashes):
    """Reconstruct checkpoint bytes from Git even when the candidate has local edits."""
    files = {}
    for row in git("ls-tree", "-r", "-z", commit).split("\0"):
        if not row:
            continue
        meta, name = row.split("\t", 1)
        mode, kind, oid = meta.split()
        if kind != "blob" or mode not in ("100644", "100755"):
            raise ValueError("unexpected checkpoint entry: " + name)
        files[name] = oid
    missing = sorted(set(files.values()) - hashes.keys())
    for offset in range(0, len(missing), 256):
        batch = missing[offset:offset + 256]
        data = io.BytesIO(subprocess.check_output(
            ["git", "--no-replace-objects", "cat-file", "--batch"], cwd=ROOT,
            input=("\n".join(batch) + "\n").encode()))
        for oid in batch:
            actual, kind, size = data.readline().decode().split()
            blob = data.read(int(size))
            if actual != oid or kind != "blob" or blob_id(blob) != oid or data.read(1) != b"\n":
                raise ValueError("unexpected checkpoint blob: " + oid)
            hashes[oid] = hashlib.sha256(blob).hexdigest()
    return {name: hashes[oid] for name, oid in files.items()}


def recorded_checkpoint(directory, checkpoint, prior):
    """Replay the approved prefix from the external, append-only list of record digests."""
    tips = directory / "tips.tsv"
    if directory.resolve().is_relative_to(ROOT) or not tips.is_file():
        raise ValueError("unexpected M4 checkpoint without external approvals")
    parent, previous, hashes = M4_SUPPLY_MERGE, M4_START, {}
    for index, line in enumerate(tips.read_bytes().splitlines(keepends=True)):
        if not re.fullmatch(rb"[0-9a-f]{40}\t[0-9a-f]{64}\n", line):
            raise ValueError("invalid M4 approval")
        child, approved = line.decode().split()
        if index == 0 and child != M4_SUPPLY_CHECK:
            raise ValueError("unexpected first checkpoint after the supply merge")
        paths = checkpoint_paths(parent, child)
        tree = git("rev-parse", child + "^{tree}").strip()
        manifest = directory / (child + ".tsv")
        record = {"commit": child, "parent": parent, "tree": tree, "paths": paths,
                  "previous": previous, "manifest": digest(manifest)}
        if child == M4_LIMIT_MERGE:
            record["merged"] = LIMITS
        data = (json.dumps(record, sort_keys=True, indent=2) + "\n").encode()
        if (not paths or (directory / (child + ".json")).read_bytes() != data
                or hashlib.sha256(data).hexdigest() != approved):
            raise ValueError("M4 checkpoint differs from its approval")
        expected = manifest_lines(committed_inputs(child, hashes), prior, commit=child)
        if manifest.read_bytes() != expected:
            raise ValueError("M4 checkpoint manifest differs from Git")
        if child == checkpoint:
            return
        parent, previous = child, approved
    raise ValueError("unexpected M4 checkpoint")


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
    prior = {p: h for p, h in rows(data, False) if h != "-"}
    if checkpoint is not None:
        if not re.fullmatch(r"[a-f0-9]{40}", checkpoint):
            raise ValueError("expected a full M4 checkpoint ID")
        # Check each edge separately so a later revert cannot mask an out-of-scope edit.
        parent = M4_MERGE
        for child in (M4_FIRST, M4_SECOND, M4_THIRD, M4_FOURTH, M4_FIFTH, M4_SIXTH, M4_SEVENTH):
            checkpoint_paths(parent, child)
            if child == checkpoint:
                break
            parent = child
        else:
            supply_merge()
            if checkpoint != M4_SUPPLY_MERGE:
                directory = start.resolve().parents[1] / "merged" / "coordination" / "chain"
                recorded_checkpoint(directory, checkpoint, prior)
    if git("rev-parse", M4_MERGE + "^2").strip() != BEFORE_SUPPLY:
        raise ValueError("unexpected mainline parent")
    return prior


def manifest_lines(now, prior, *, commit=None):
    lines = header() if commit is None else ["branch aeneas_rust", "commit " + commit]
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

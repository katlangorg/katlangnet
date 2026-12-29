"""Pin every C# and corpus input before either native observer can start.

The initial observations predate the reserved-position observer. Its added
fields are last so the older exact bytes remain independently checkable.
No result from the Rust implementation is an input to this module.
"""
from itertools import islice
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(1, str(HERE.parent / "syntax"))
from Evidence import repaired_inputs as inventory, REPAIRED as REVISION

PINS = json.loads((HERE / "Corpus.json").read_bytes())
PROGRAMS = [k for k in PINS if k not in ("decisions", "host")]
TOTAL = 80272


def require(test, detail):
    if not test:
        raise ValueError(detail)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    with path.open(encoding="utf-8-sig") as file:
        for line in file:
            yield json.loads(line)


def encoded(item):
    if "units" in item:
        require("source" not in item and all(type(x) is int and 0 <= x < 65536 for x in item["units"]),
                item["id"])
        return b"".join(x.to_bytes(2, "little") for x in item["units"])
    if "sha256" in item:
        require(hashlib.sha256(item["source"].encode()).hexdigest() == item["sha256"], item["id"])
    return item["source"].encode("utf-16-le")


def canonical_hosts(path):
    """The first host graphs come from the canonical corpora. Without the two
    fields that the recorder gained later, they must keep their first pin."""
    pin = PINS["host"]
    digest = hashlib.sha256()
    with path.open("rb") as lines:
        for line in islice(lines, pin["canonical"]):
            before, found, _ = line.rpartition(b',"error":')
            require(found, "a host graph without its reported error")
            for flag in (b"true", b"false"):
                before = before.replace(b'"kind":"User","explicit":' + flag + b",", b'"kind":"User",')
            digest.update(before + b"}\n")
    require(digest.hexdigest() == pin["expected"], ("canonical host graphs changed", digest.hexdigest()))


def join(folder):
    for group, pin in PINS.items():
        path = folder / f"{group}.jsonl"
        require(sha(path) == pin["sources"], f"{group} source bytes changed")
        require(sum(1 for _ in read(path)) == pin["count"], group)
    canonical_hosts(folder / "host.jsonl")
    seen = set()
    with (folder / "all.jsonl").open("xb") as target, (folder / "programs.tsv").open("xb") as index:
        index.write(b"group\tid\tUTF16_units\tSHA256_UTF16LE\n")
        for group in PROGRAMS:
            path = folder / f"{group}.jsonl"
            for item in read(path):
                key = item["id"]
                require(key not in seen and not any(c in key for c in "\t\r\n"), f"bad id {key!r}")
                seen.add(key)
                units = encoded(item)
                index.write(f"{group}\t{key}\t{len(units)//2}\t{hashlib.sha256(units).hexdigest()}\n".encode())
                target.write((json.dumps(item, separators=(",", ":")) + "\n").encode())
    require(len(seen) == TOTAL, len(seen))
    print("Pinned", len(seen), "source observations and", PINS["host"]["count"], "host submissions")


def original(line, row):
    """Retain the C# writer's escaping, property order and UTF-8 bytes.
    Verify the field projection independently after splicing the two new
    arrays out of each record. Nested properties cannot mask a change."""
    head, end, _ = line.rpartition(b',"selections":')
    fields, middle, suffix = head.rpartition(b',"rows":')
    before, start, _ = fields.rpartition(b',"names":')
    require(end and middle and start and line.endswith(b"}\n"), row["id"])
    prior = before + middle + suffix + b"}\n"
    require(json.loads(prior) == {k: v for k, v in row.items() if k not in ("names", "selections")},
            (row["id"], "earlier fields changed during projection"))
    return prior


def reference(folder):
    previous = hashlib.sha256()
    with (folder / "reference.jsonl").open("rb") as lines:
        for group in PROGRAMS:
            pin = PINS[group]
            marker = {"admission": b',"lexical":', "boundaries": b',"positions":'}[pin["last"]]
            digest = hashlib.sha256()
            for item in read(folder / f"{group}.jsonl"):
                line = next(lines)
                row = json.loads(line)
                require(row["id"] == item["id"] and "positions" in row, (group, item["id"]))
                line = original(line, row)
                previous.update(line)
                before, found, _ = line.rpartition(marker)
                require(found and line.endswith(b"}\n"), row["id"])
                digest.update(before + b"}\n")
            require(digest.hexdigest() == pin["expected"],
                    (group, "earlier C# observations changed", digest.hexdigest(), pin["expected"]))
            print(group, pin["count"], "unchanged", pin["expected"])
        require(not lines.read(1), "excess reference rows")
    require(previous.hexdigest() == "ba358e02c1a17d3a07dc0ecd83a732b834224820a7873ff977db35222a4ae971",
            ("changed C# observations before lookup and selection", previous.hexdigest()))
    canonical_hosts(folder / "host.jsonl")
    files = ("all.jsonl", "reference.jsonl", "decisions.jsonl", "host.jsonl", "programs.tsv",
             "grace.jsonl", "grace-reference.jsonl")
    observed = {name: sha(folder / name) for name in files}
    require(observed == json.loads((HERE / "Reference.json").read_bytes()),
            ("changed independent reference or pass positions", observed))
    return observed


if __name__ == "__main__":
    command, target = sys.argv[1:]
    location = Path(target)
    if command == "inventory":
        with (location / "repaired.json").open("x", encoding="utf8", newline="\n") as out:
            json.dump(inventory(location / "source", create=True), out, indent=2)
            out.write("\n")
        print("Verified 1872 unchanged inputs and the solution with four observer projects against", REVISION)
    elif command == "join":
        join(location)
    elif command == "freeze":
        require(json.loads((location / "repaired.json").read_bytes()) == inventory(location / "source"),
                "changed reference files during observation")
        with (location / "frozen.json").open("x", encoding="utf8", newline="\n") as out:
            json.dump(reference(location), out, indent=2)
            out.write("\n")
    else:
        raise ValueError(command)

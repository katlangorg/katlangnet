"""Separate predictions for the Q-16 ineffective-marker controls."""
import json
from Corpus import read, require

# These cases each have a single marked reference to a fixed property.
# Keeping the same number of UTF-16 units preserves every identifier span.
CASES = ({f"grace-ref/{i}" for i in range(16)}
         | {f"identities/{i}" for i in (101, 103, 104, 106)}
         | {f"suite/dotnet/tests/KatLang.Tests/GraceEffectivenessTests.cs/{i}"
            for i in ("204/87", "245/104", "256/107")})


def write(folder):
    found = set()
    with (folder / "grace.jsonl").open("x", encoding="utf-8", newline="\n") as out:
        for item in read(folder / "all.jsonl"):
            key = item["id"]
            if key not in CASES:
                continue
            require(key not in found and item["source"].count("~") == 1, key)
            found.add(key)
            require(set(item) == {"id", "source"}, key)
            plain = dict(id=key, source=item["source"].replace("~", " "))
            print(json.dumps(plain, separators=(",", ":")), file=out)
    require(CASES == found, CASES - found)


def controls(folder):
    plain = {}
    for item, answer in zip(read(folder / "grace.jsonl"), read(folder / "grace-reference.jsonl"), strict=True):
        key = item["id"]
        require(key == answer["id"] and key not in plain, key)
        plain[key] = (item, answer)
    require(set(plain) == CASES, "missing or extra Q-16 controls")
    return plain


def prediction(source, marked, controls_left):
    """The marker must be reported and block admission. Q-16 strips
    the marker, so the equations and rewrites must be those of the same
    binding without the marker. Derive these from C# alone. In particular
    keep the original diagnostics, pass positions and admission evidence.
    """
    key = source["id"]
    item, plain = controls_left.pop(key)
    require(item["source"] == source["source"].replace("~", " ") and
            source["source"].count("~") == 1, (key, "not a single ineffective marker"))
    require(marked["id"] == key and marked["admission"] is None and
            marked["reports"]["count"] == marked["reports"]["errors"] == 1 and
            marked["reports"]["list"][0][:2] == ["Error", "InvalidGraceMarker"],
            (key, "wrong marker verdict"))
    require(plain["reports"] == dict(list=[], count=0, errors=0)
            and plain["admission"] == "admitted", (key, "plain control failed"))
    # Here C reads both A and B in a formula. Lifting a unary P inserts
    # arguments there. A nullary P leaves the expression graph alone.
    fields = {"systems"}
    if key.startswith("grace-ref/") and "(x)=" in item["source"]:
        fields.update(("graph", "names"))
    different = {k for k in marked if marked[k] != plain[k]}
    require(different == fields | {"admission", "boundaries", "positions", "reports"},
            (key, "reassess the C# discrepancy", different))
    expected = {**marked, **{k: plain[k] for k in fields}}
    return expected, sorted(fields)

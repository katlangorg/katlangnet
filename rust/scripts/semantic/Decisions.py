"""Independent front-end decision samples and whole host submissions."""
from collections import Counter
import json

from Corpus import require, read


def token(value):
    # JSON serialization retains null, boolean and numeric distinctions.
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def same(label, a, b):
    if token(a) != token(b):
        raise ValueError(f"{label} mismatch, reference {token(a)[:320]}, actual {token(b)[:320]}")


def decisions(folder):
    result = {}
    for program in read(folder / "decisions.jsonl"):
        if program["decisions"] is not None:
            result[program["group"] + "/" + program["id"]] = program["decisions"]
    require(len(result) == 4891, len(result))
    return result


def compare(d, row, counts):
    facts = d["facts"]
    if facts["Skip"]:
        reason = facts["Skip"]
        require(reason in ("SyntaxError", "UnresolvedLoad"), reason)
        require(row["syntax"]["errors"] if reason == "SyntaxError" else row["missing"], row["id"])
        counts[reason] += 1
        return reason
    actual = row["detector"]
    require(actual is not None, "missing detector result")
    counts["compared"] += 1
    for field in ("levels", "occurrences"):
        same(field, d[field], actual[field])
        counts[field] += len(d[field])
    # The front-end decision reference is a partial observation. It
    # publishes samples of role-sensitive sites, omitting unobserved ones.
    # Preserve multiplicity and consume one concrete site per sample.
    available = Counter(map(token, actual.get("slots", [])))
    for sample in d["slots"]:
        tag = sample["Kind"]
        if tag["Kind"] != "Builtin":
            # The reference's enum field defaults to the zero discriminant.
            # Check this independently before removing the inapplicable field.
            require(tag["Builtin"] == "if", tag)
            sample = dict(sample, Kind={"Kind": tag["Kind"]})
        key = token(sample)
        require(available[key] > 0, ("role", key))
        available[key] -= 1
        counts["matched roles"] += 1
    counts["additional native roles"] += sum(available.values())
    same("refusals", sorted(map(token, d["refusals"])), sorted(map(token, actual.get("refusals", []))))
    counts["refusals"] += len(d["refusals"])
    same("attributed applications", facts["Lifts"]["Attributed"], actual.get("applications"))
    counts["applications"] += facts["Lifts"]["Attributed"]
    return "compared"


PINNED = {"admitted": 416, "DeclarationConflict": 106, "DuplicateProperty": 59,
          "AliasTargetNotStaticPath": 3, "ExplicitParametersWithoutOutput": 2}


def host_answer(expected):
    key, kind = expected["id"], expected["violation"]
    wanted = {"id": key, "code": "admitted"}
    if kind != "admitted":
        details = {k: v for k, v in (expected["details"] or {}).items() if v is not None and k != "span"}
        wanted = {"id": key, **expected["error"], **details}
        if expected["part"] is not None:
            wanted["part"] = expected["part"]
    return wanted


def sharing(folder, verify=False):
    """Keep these five public expression submissions separate from the M3 inventory."""
    from Corpus import sha

    path = folder / "sharing.jsonl"
    same("host sharing inputs and C# outcomes", "ee038c8187e031d9f7af7deebffd3c0126c9c9e6deb1914325fa09ceb0f02789", sha(path))
    expected = {f"{n}/{named}": "admitted" if n == 298 else "AstDepthLimitExceeded"
                for n in (298, 299) for named in (False, True)}
    expected["sibling"] = "admitted"
    cases = list(read(path))
    for (key, code), case in zip(expected.items(), cases, strict=True):
        same(key, "host-sharing/" + key, case["id"])
        same(key, code, host_answer(case)["code"])
    if verify:
        results = folder / "sharing-results.jsonl"
        verdicts = {}
        for case, actual in zip(cases, read(results), strict=True):
            same(case["id"], host_answer(case), actual)
            verdicts[case["id"]] = actual
        record = {"inputs": sha(path), "results": sha(results), "verdicts": verdicts}
        with (folder / "sharing-coverage.json").open("x", encoding="utf-8", newline="\n") as out:
            json.dump(record, out, sort_keys=True, indent=2)
            out.write("\n")
        print("Five host scope and sharing observations matched", flush=True)


def host(folder):
    """Compare the code, payload, message and exact location of every refusal."""
    seen = set()
    outcomes = Counter()
    added = Counter()
    placed = Counter()
    failures = []
    both = zip(read(folder / "host.jsonl"), read(folder / "host-results.jsonl"), strict=True)
    for expected, actual in both:
        key = expected["id"]
        require(key not in seen, key)
        seen.add(key)
        kind = expected["violation"]
        wanted = host_answer(expected)
        if kind != "admitted":
            placed[kind] += expected["error"]["at"] is not None
        if token(wanted) != token(actual):
            failures.append((len(expected["nodes"]) + len(expected["bodies"]), key, kind, wanted, actual))
        (added if key.startswith("host/") else outcomes)[kind] += 1
    for size, key, kind, wanted, actual in sorted(failures, key=lambda f: f[:2])[:12]:
        print("host mismatch", key, kind, size, "\n  reference", token(wanted)[:420], "\n  native   ", token(actual)[:420])
    require(not failures, f"{len(failures)} host differences")
    same("host coverage", PINNED, outcomes)
    require(added["admitted"] and added["AliasCycle"] and added["structure"], added)
    return {"pinned": outcomes, "additional": added, "with a location": placed}

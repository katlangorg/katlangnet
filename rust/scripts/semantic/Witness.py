"""Independent expectations in addition to the complete pairwise comparisons."""
import re
from Corpus import require
from Decisions import same


def witness(source, row, anchors, checks):
    key = row["id"]
    graph = row["graph"]
    reports = row["reports"]["list"]
    codes = [d[1] for d in reports]
    admitted = row["admission"] == "admitted"
    deferred = row["deferred"]
    requested = len(row["requests"])
    bindings = [x[1] for x in graph if x[0] == "Bind"]
    if key.startswith("minimal/"):
        name, test = divmod(int(key.split("/")[-1]), 5)
        symbol = ["string", "Algorithm", "Arguments", "Invoke", "ext"][name]
        member, = [x for x in graph if x[0] == "Property" and x[1] == "V"]
        captured = name == 4 or test == 4
        require(any(x[0] == "Param" and x[3] == symbol for x in graph), (key, "lost binding"))
        if test != 4:
            require(any(x[0] == "Dot" and x[3] == symbol and x[6] and x[7] == "Always"
                        for x in graph), (key, "wrong miss"))
        if captured:
            same(key, ["LocalOnlyCapturedAncestorParameters", [symbol], [[symbol, 0]]], member[4:])
        else:
            same(key, ["Exported", [], []], member[4:])
        require(admitted == (not captured or test == 3), key)
    elif key == "portable/hunt-lifting-dot-call-order-receiver-member-arguments":
        same(key, ["a", "t", "b"], bindings[:3])
    elif key == "portable/root-input-earlier-failing-row-wins":
        same(key, [[], ["x"]], row["rows"])
    elif key == "portable/root-input-stops-at-the-requiring-row":
        same(key, [["x"], []], row["rows"])
    elif key.startswith("additional/"):
        label = key[len("additional/"):]
        if label.startswith("scope/"):
            # The fixed seed chooses four distinct names. Test the order
            # after renaming by the actual written binder, never by sorting.
            direct = label.endswith("/direct")
            shadow = label.endswith("/shadow")
            first, second = source["source"].splitlines()[:2]
            left, right = (first, second) if direct or shadow else (second, first)
            a, x = re.findall(r"Name\d+", left)[:2]
            b, _, y = re.findall(r"Name\d+", right)[:3]
            same(key, [x, a] if shadow else [y, x, x], bindings)
            require(admitted and len({a, b, x}) == 3, key)
            if shadow:
                require(y == a and not any(x[0] == "Call" for x in graph), key)
            else:
                require(len({a, b, x, y}) == 4 and any(x[0] == "Call" for x in graph), key)
        elif label in ("recovered", "recovered-async"):
            expected = ["UnsupportedDoubleQuotedString"]
            if label == "recovered":
                expected.append("LoadElaborationUnavailable")
            same(key, expected, codes)
            require(all(d[2] == [1, 6, 1, 12] for d in reports) and not admitted and not requested, key)
        elif label.startswith("cutoff/"):
            _, size, outcome = label.split("/")
            require(len(source["source"].encode("utf-16-le")) == 2 * int(size), key)
            require(admitted == (outcome == "pass") and not row["syntax"]["errors"], key)
            same(key, [] if admitted else ["UndeclaredIdentifier"], codes)
        elif label in ("oscillation", "self-supported", "undetermined"):
            reason = {"oscillation": "NonSettling", "self-supported": "UngroundedOnly",
                      "undetermined": "Undetermined"}[label]
            same(key, [reason], [r["outcome"] for s in row["systems"] for r in s["refusals"]])
            require(set(codes) == {"SelfDependentInferredParameters"} and not admitted, key)
        elif label in ("transparent", "carrier"):
            alias, = [g for g in graph if g[0] == "Alias"]
            same(key, [label == "transparent", False], alias[1:3])
            require(admitted, key)
        elif label == "exhaustion":
            require(codes == ["StaticStructureLimitExceeded"] and not row["systems"], key)
        elif label == "number-duplicate":
            require(codes == ["DuplicateBranchPattern"] and row["syntax"]["errors"] == 1, key)
        elif label in ("late-one", "late-full"):
            require(anchors and anchors[0][:2] == [0, "-pass:detect"], key)
            require(codes[0] == "UnboundLoadReference" and row["reports"]["errors"] == 2, key)
            require(codes[1] == ("DiagnosticCountExceeded" if label == "late-one"
                                 else "UnboundLoadReference"), key)
        elif label in ("module-skipped", "module-truncated"):
            require(requested == int(label == "module-truncated") and admitted == bool(requested), key)
            require(codes[-1] == "DiagnosticCountExceeded", key)
            require(reports[-1][0] == ("Warning" if admitted else "Error"), key)
        elif label.startswith("module-sibling-"):
            require(requested == 2 and not admitted and row["provisional"], key)
        elif label.startswith("defer/") or label in ("fixed", "wait"):
            require(not requested and deferred and admitted == (label != "fixed"), key)
        elif label in ("module-repeat", "module-chain"):
            require(admitted and requested == len(row["origins"]) == (2 if label == "module-chain" else 1), key)
        elif label in ("module-ready", "module-warning", "module-body", "module-hygiene"):
            require(requested == 1 and admitted == (label != "module-body"), key)
        else:
            raise ValueError(f"unclassified additional case {key}")
    else:
        return
    checks.append(key)

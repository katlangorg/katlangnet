"""Recover report origin from actual pass boundaries and positions in DiagnosticBag."""
from Corpus import require

STRUCTURE = ("AstDepthLimitExceeded", "AstCycleDetected")

# The signature system of a program without declarations and rows.
EMPTY = {"equations": [{"name": "<root>", "own": [], "forwardable": [], "link": False, "reads": []}],
         "facts": [{"key": 0, "patterns": [], "violation": None, "lifted": False, "requires": False}],
         "refusals": []}


def raw_phases(row):
    syntax = row["syntax"]
    lexical = row["lexical"]
    require(0 <= lexical <= syntax["errors"], row["id"])
    return ["Retention" if d[1] == "DiagnosticCountExceeded" else
            "Lexer" if i < lexical else "Parser" for i, d in enumerate(syntax["list"])]


def phase(stage, code):
    if stage == "+pass:admit":
        return "Analysis" if code in STRUCTURE else "Loading"
    if stage == "-pass:detect":
        return "Detection"
    if stage == "-pass:resolve":
        return "Selection" if code == "SelfDependentInferredParameters" else "Rewrite"
    if stage in ("-pass:collisions", "-pass:open-providers", "-pass:outputs"):
        return "Validation"
    if stage in ("end", "loaded"):
        if code in ("StaticStructureLimitExceeded", *STRUCTURE):
            return "Analysis"
        if stage == "loaded":
            return "Loading"
        if code == "ParameterPropertyCollision":
            return "Validation"
        if code == "LocalOnlyProperty":
            return "Exposure"
    raise ValueError(f"Unknown pass and diagnostic pair {stage} {code}")


def origins(row):
    raw = raw_phases(row)
    boundary = row["boundaries"]
    if boundary is None:
        require(row["syntax"] == row["reports"], row["id"])
        return raw, raw, []
    positions = row["positions"]
    orders = positions["kept"]
    clock = positions["reservations"]
    require([b[0] for b in boundary] == ["syntax", *row["events"], "end"], row["id"])
    require(len(clock) == len(boundary), row["id"])
    require(boundary[0][1:] == [row["syntax"]["count"], row["syntax"]["errors"]], row["id"])
    require(boundary[-1][1:] == [row["reports"]["count"], row["reports"]["errors"]], row["id"])
    for before, after in zip(boundary, boundary[1:]):
        require(before[1] <= after[1] and before[2] <= after[2], row["id"])
    for before, after in zip(clock, clock[1:]):
        require(before[0] <= after[0] and before[1] <= after[1], row["id"])
    require(all(x < y for x, y in zip(orders, orders[1:])), row["id"])
    reports = row["reports"]["list"]
    require(len(orders) == len(reports) - int(reports[-1][1] == "DiagnosticCountExceeded"), row["id"])
    observed = []
    anchors = []
    for i, (base, anchor, ordinal) in enumerate(orders):
        require((anchor == 0) == (ordinal == 0), (row["id"], i, base, anchor, ordinal))
        # A late check belongs to the pass that reserved its position.
        # Its commit need not occur until after later in-place reports.
        axis, number = (1, anchor) if anchor else (0, base)
        index = next(j for j, counters in enumerate(clock) if counters[axis] >= number)
        stage = boundary[index][0]
        if anchor:
            anchors.append([i, stage, base, anchor, ordinal])
        if stage == "syntax":
            require(row["syntax"]["list"][i] == reports[i], row["id"])
            observed.append(raw[i])
        else:
            # Without any pass only the loader and the measurement of its result report.
            code = reports[i][1]
            # A limit can interrupt resolution after earlier rewrite errors.
            # The final clock still includes those committed reports.
            if (stage == "end" and row["events"][-1:] == ["+pass:resolve"]
                    and code in ("UnforwardableParameter", "OutputSpreadMarkerOnAlias",
                                 "OutputSpreadReferenceNeedsCall", "UnliftableClauseFamily")):
                stage = "-pass:resolve"
            observed.append(phase(stage if row["events"] else "loaded", code))
    if len(orders) < len(reports):
        observed.append("Retention")
    return raw, observed, anchors


def refusals(row):
    return [d for d in row["reports"]["list"][len(row["syntax"]["list"]):] if d[1] in STRUCTURE]


def composed(row):
    """The loader measures its own result first. After a refusal the C# passes run over an empty program."""
    if len(row["events"]) < 7 or not refusals(row):
        return False
    require("limit of 640 nodes" in refusals(row)[0][3], (row["id"], "composition"))
    return True


def stages(row, actual):
    key = row["id"]
    events = row["events"]
    flow = ("admit", "detect", "resolve", "collisions", "open-providers", "outputs", "exposure")
    if "+pass:open-providers" not in events:
        flow = tuple(k for k in flow if k != "open-providers")
    expected = [sign + "pass:" + name for name in flow for sign in "+-"]
    require(events == expected[:len(events)] and len(events) in (0, 1, 4, 5, 6, len(expected)), (key, events))
    state = {0: "structure", 1: "limit", 4: "detector-refusal", 5: "selection-limit",
             6: "selection-refusal"}.get(len(events), "complete")
    # The structure is measured before the first pass and again after the last one that changes the tree.
    deep = bool(refusals(row))
    require(actual["deep"] is deep, (key, "structural refusal", deep))
    if composed(row):
        state = "composition"
    elif deep:
        require(row["admission"] is None and not row["deferred"], (key, "the refused program is not published"))
        require(len(events) in (0, 4, 6), (key, events))
        if state == "selection-refusal" and not any(s["refusals"] for s in row["systems"]):
            state = "rewritten-structure"
    require(deep or state != "structure", (key, "no pass"))
    if state == "limit":
        required = {"additional/exhaustion": "source", "review-limit/next/C3/64": "entries"}
        require(key in required and actual["stop"] == required[key], (key, actual["stop"]))
    else:
        # The other bounds count work that each implementation measures for itself.
        work = key in {f"review-limit/again/C1/{unit}/{cap}"
                       for unit in ("main", "deferred") for cap in (1, 1000)}
        require(not work or state == "selection-limit", (key, state))
        stop = ("work" if work else "alternatives") if state == "selection-limit" else "none"
        require(actual["stop"] == stop, (key, stop, actual["stop"]))
        require(actual["settled"] is (state != "detector-refusal"), (key, "settlement"))
    require(actual["selected"] is (state in ("selection-refusal", "rewritten-structure", "complete")), (key, "selection"))
    # The rewrite reaches a loading clause before that clause is refused.
    clause = state == "selection-refusal" and not row["systems"][0]["refusals"]
    require(actual["rewritten"] is (clause or state in ("rewritten-structure", "complete")), (key, "rewritten"))
    require(actual["exposed"] is (state == "complete"), (key, "exposed"))
    missing = row["positions"]["provisional"] if row["positions"] else False
    if state == "composition" or state == "structure" and missing is None:
        # No pass looked for refused directives. After clean syntax each one has a report of its own.
        missing = actual["missing_at_load"] if row["syntax"]["errors"] else row["reports"]["errors"] > 1
    require(type(missing) is bool, (key, "no pre-admission observation"))
    for name in ("missing_at_load", "provisional"):
        require(actual[name] is missing, (key, name, missing))
    require((actual["held"] is not None) == missing, (key, "withheld"))
    require(actual["published"] is (row["admission"] is not None), (key, "publication"))
    require(actual["raw"] == row["syntax"]["errors"], key)
    if row["syntax"]["errors"]:
        require(not row["requests"] and row["admission"] is None, (key, "syntax gate"))
    if row["reports"]["errors"] or missing:
        require(row["admission"] is None, (key, "admitted after refusal"))
    return state

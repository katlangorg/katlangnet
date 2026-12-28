"""Freeze the production inputs of FixedVerdictTests without invoking the evaluator."""
import json
from pathlib import Path
import re
import sys

from Programs import ROOT, digest

BASE = "https://katlang.org/fixed-verdicts/"
URL = BASE + "a.kat"
HELD = BASE + "held.kat"
NEUTRAL = "public A = 1"
HELD_TEXT = "public G(x) = {\n    public F(z) = z + x\n    0\n}"
LITERAL = r'("(?:\\.|[^"\\])*")'


def programs():
    file = ROOT / "dotnet/tests/KatLang.Tests/FixedVerdictTests.cs"
    suite = file.read_text(encoding="utf-8-sig")
    literals = re.findall(r'^\s*\["([^"]+)"\] = new\(' + LITERAL, suite, re.M)
    if len(literals) != 52:
        raise ValueError("fixed verdict dictionary membership changed")
    for i, (name, literal) in enumerate(literals):
        kind = "control" if "$CALL" in literal else "witness"
        yield f"{kind}/{i:02}", json.loads(literal).replace("$CALL", "H(0)"), name
    pairs = re.findall(r'\[InlineData\(' + LITERAL + ', ' + LITERAL +
                       r', (DiagnosticCode|KatLangErrorCode)\.(\w+)\)\]', suite)
    if len(pairs) != 13:
        raise ValueError("missing MOD-10 timing pair")
    for i, (prefix, body, stage, code) in enumerate(pairs):
        yield (f"timing/{i:02}", json.loads(prefix) + "H(0) = 42\nH(n) = {\n" +
               json.loads(body) + "\n}\nH(0)", f"{stage}.{code}")
    forms = re.findall(r'\[InlineData\(' + LITERAL + ', ' + LITERAL + r'\)\]', suite)
    if len(forms) != 5:
        raise ValueError("missing directive witness")
    for i, (form, message) in enumerate(forms):
        yield (f"invalid/{i}", "H(0) = 42\nH(n) = {\n    X = " + json.loads(form) +
               "\n    n\n}\nH(0)", json.loads(message))
    anchors = re.findall(r'var \((\w+), \w+\) = Forms\(' + LITERAL + r'\);', suite)
    if len(anchors) != 5:
        raise ValueError("fixed verdict ordering anchors changed")
    for i, (label, script) in enumerate(anchors):
        yield f"anchor/{i}-{label}", json.loads(script), label
    ordered, = [s for s in re.findall(r'const string program = ' + LITERAL, suite) if "$CLAUSE" in s]
    for name, directive in [("opened", "$OPEN"), ("held", "Tmp = $LOAD")]:
        yield f"order/{name}", json.loads(ordered).replace("$CLAUSE", directive), name
    for name, prefix in [("writer", "P(x) = x\nA = P + 0\n"), ("reader", "P = 1\nA = P + 0\n")]:
        yield (f"import/{name}", prefix + "H(0) = 42\nH(n) = {\nTmp = $LOAD\nB = A + 1\nB(n)\n}\nH(0)",
               "A belongs to the eager system")


def render(source, deferred):
    module = f"'{URL}'" if deferred else "{ " + NEUTRAL + " }"
    load = f"load('{URL}')" if deferred else module
    held = f"load('{HELD}')" if deferred else "{\n" + HELD_TEXT + "\n}"
    result = (source.replace("$OPEN", "open " + module).replace("$MODULE", module)
              .replace("$LOAD", load).replace("$HELD", held).replace("$URL", f"'{URL}'"))
    if "$" in result:
        raise ValueError(result)
    return result


def save(path):
    rows = []
    for key, program, detail in programs():
        for stage in (["pending"] if key.startswith("invalid/") else ["pending", "eager"]):
            s = render(program, stage == "pending")
            row = dict(id=f"fixed/{stage}/{key}", source=s, sha256=digest(s), detail=detail)
            if stage == "pending":
                row["modules"] = {URL: NEUTRAL, HELD: HELD_TEXT}
            rows.append(row)
    if len({r["id"] for r in rows}) != len(rows):
        raise ValueError("duplicate verdict name")
    payload = "".join(json.dumps(r, separators=(",", ":"), ensure_ascii=False) + "\n" for r in rows)
    path.write_bytes(payload.encode("utf-8"))
    print(len(rows), digest(payload))


if __name__ == "__main__":
    save(Path(sys.argv[1]))

"""Preserve reviewer counterexamples and their nearby positive controls."""
import hashlib
import json
from pathlib import Path
import re
import sys

from Programs import ROOT, digest


def structure():
    tests = ROOT / "dotnet/tests/KatLang.Tests"
    handoff = (tests / "Infrastructure/StaticStructureWitnessSources.cs").read_text(encoding="utf-8-sig")
    literals = re.findall(r'^\s*\["([^"]+)"\] = (".*"),$', handoff, re.M)
    if len(literals) != 6:
        raise ValueError("unexpected B3 handoff")
    for key, text in literals:
        yield "11/" + key, json.loads(text)
    agreement = (tests / "StaticStructureBranchAgreementTests.cs").read_text(encoding="utf-8-sig")
    rows = re.findall(r'\[InlineData\(("(?:\\.|[^"\\])*"),', agreement)
    if len(rows) != 6:
        raise ValueError("unexpected branch agreement set")
    for i, line in enumerate(rows):
        yield f"05/agreement-{i}", json.loads(line)
    yield "05/ambiguity", "open L,R\nL={public A=1}\nR={public A=2}\nP=A.M\n0"
    yield "05/box", ("open Shapes\nShapes = { public Box = { public width = 3\npublic height = 4 } }\n"
                     "P = { B = Box\nBox.width * B.height }\nP")
    for tag, term in [("plain", "R.f + b + f(1)"), ("grace", "R.f + b + f~(1)")]:
        k = f"K = {term}\n"
        for order, source in [("after", k + "R = S\nS = 5\n"), ("before", "S = 5\nR = S\n" + k)]:
            yield f"01/{tag}-{order}", source + "Twice(v) = 2 * v\nK(Twice, 3)"
    for target in ["M", "A.B"]:
        yield f"19/{target}", ("open Lib\nLib = { public X = { public B = { public v = 1 } } }\n"
                               f"A = X\nM = A.B\nP = {{ open {target}\nv }}\nP")
    for tag, assignment in [("body", ""), ("assignment", "a, b = ")]:
        yield f"20/{tag}", "F(q) = {\nP = { " + assignment + "q.h }\n0\n}\nF(1)"


def remaining():
    reducers = "Inc(x) = x + 1\nAdd(a, b) = a + b\n"
    yield "18/spread", "G* = [[1, 2]]\n[G()*]"
    yield "18/call", "A(x, y)* = x, y\n[A(1, 2)*]"
    yield "18/extension", "Dup(x)* = x, x\n[3.Dup]"
    yield "18/receiver", "P(x)* = [x]\n" + reducers + "H = P.reduce(Add, Inc)\nH(1)"
    for param in ("x", "n"):
        yield "13/" + param, "P(n)* = n, n\n" + reducers + f"F({param}) = reduce(P, Add, Inc)\nF(1)"
    for term in ("F", "1"):
        yield "17/" + term, ("Cap(meta op) = op\nId(v) = v\nF(p) = p\n"
                              f"L = Cap(Id({term} + 0)).Algorithm\nD = L\nE = D\nE(3)")
    for size in (511, 512, 513, 620):
        a = "A" * size
        yield f"08/long-{size}", f"X(x) = x\nY(y) = y\n{a} = B + X\nB = {a} + Y\n0"
    yield "08/repeat", ("Cap(meta op) = op\nId(v) = v\nC(a, *p) = a\nA0 = C + 0\nB(p) = p\nOuter(a) = {\n"
                         "X = { public L = Cap(Id(Hx + 0)).Algorithm }\nHx = N.L.repeat(A0) + B\n"
                         "N = { public L = Cap(Id(Hn + 0)).Algorithm }\nHn = X.L.repeat(A0) + B\n0\n}\n0")
    yield "09/provisional", "open 'u'\nX(x) = x\nY(y) = y\nA = B + X\nB = A + Y\n0"


def save(path):
    rows = [dict(id="integration/" + k, source=s, sha256=digest(s))
            for k, s in [*structure(), *remaining()]]
    if len({r["id"] for r in rows}) != len(rows):
        raise ValueError("duplicate key")
    with path.open("xb") as out:
        for record in rows:
            out.write((json.dumps(record, separators=(",", ":")) + "\n").encode())
    print(len(rows), "review cases", hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    save(Path(sys.argv[1]))

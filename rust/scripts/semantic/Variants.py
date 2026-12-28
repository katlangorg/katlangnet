"""Deterministic stress cases added after the initial M4 reference freeze.

Each file is pinned separately, including the correspondence with C#.
Keep deliberate duplication, recovery cases and order controls intact.
"""
from pathlib import Path
import hashlib
import json
import sys


def intrinsics(minimal):
    rows = (["F(K)={public V=1.K\n0}\nF.V", "F(K)={public V=[1.K]\n0}\nF.V",
             "F(K)={V=1.K\n0}\nF.V", "F(K)={V=1.K\n0}\n0", "F(K)={V=K\n0}\nF.V"]
            if minimal else [
                "1.K\nK", "obj.K\nK", "K, obj.K", "F(K) = { public Value = [1.K]\n Value }\n0",
                "F(obj, K) = { public Value = [obj.K]\n Value }\n0",
                "F(K) = { public Value = [1.K]\n Value }\nF.Value",
                "F(K) = { public Value = [{ public K = 9\n 0 }.K]\n Value }\n0",
                "F(K) = { public Value = [K]\n Value }\nF.Value"])
    for key in ["string", "Algorithm", "Arguments", "Invoke", "ext"]:
        for row in rows:
            yield row.replace("K", key)


def member_case_pairs():
    # A separate tape keeps the original suggestion inventory byte-identical.
    greek = [n for start in (0x1F80, 0x1F90, 0x1FA0) for n in range(start, start + 8)]
    for n in [*greek, 0x1FB3, 0x1FC3, 0x1FF3]:
        upper = n + (8 if n in greek else 9)
        yield chr(n), chr(upper), True
        yield chr(upper), chr(n), True
    for target, member, suggest in [
        ("ſ", "S", False), ("S", "ſ", False), ("ß", "ẞ", False), ("ß", "SS", False),
        ("ı", "I", False), ("İ", "i", False), ("ς", "Σ", True), ("ﬁ", "FI", False),
        ("ſaa", "Saa", True), ("ſat", "Sad", True), ("ſa", "sa", False),
        ("Straße", "STRAẞE", True), ("ςα", "σα", True), ("ſad", "Ŝad", False),
    ]:
        yield target, member, suggest


def member_case_inputs():
    for index, (target, member, suggest) in enumerate(member_case_pairs()):
        yield {"id": f"case-suggestion/{index:02}", "source": f"M = {{ {member} = 1 }}\nF() = M.{target}\n0",
               "suggestion": member if suggest else None}


def write_member_cases(path):
    with path.open("x", encoding="utf-8", newline="\n") as out:
        for case in member_case_inputs():
            out.write(json.dumps(case, ensure_ascii=False, separators=(",", ":")) + "\n")


def suggestions():
    # Boundaries on names, alternatives and distinct failed uses.
    for name, members in [
        ("ceil", ["Ceil"]), ("Ceilig", ["Ceil"]), ("celi", ["Ceil"]),
        ("piE", ["Pi"]), ("sie", ["Pie"]), ("Pic", ["Pie", "Pip"]),
        ("Freen", ["Green"]), ("Me", ["Be"]), ("pi", ["PI"]), ("pi", ["PI", "Pi"]),
        ("p", ["P"]), ("p", ["pp"]), ("Green", ["Greenly"]), ("Œuvre", ["œuve"]),
        ("A"*64, ["A"*63]), ("a"*65, ["A"*65]), ("a"*64, ["a"*65]),
        ("Pee", ["Pie"] + [f"Zz{i}" for i in range(512)]),
        ("Pee", ["Pie"] + [f"Zz{i}" for i in range(511)]),
    ]:
        block = "{ " + " \n ".join(f"public {key}=1" for key in members) + "\n0}"
        for receiver, definition in [("Box", "Box=" + block + "\n"),
                                     ("Box.Sub", "Box={public Sub=" + block + "\n0}\n"),
                                     (block, "")]:
            yield f"{definition}F()={receiver}.{name}\n0"
    yield "G(x)=Math.Ceiling(x)\n0"
    yield "G(1)=Math.Celing\nG(x)=x\n0"
    yield "A=" + block + "\nF()=" + ", ".join(f"A.Pic{i}" for i in range(68)) + "\n0"


def identities():
    for k in ["Pow", "Atan2", "Sin", "Log", "Max", "Round"]:
        lower = k[:1].lower() + k[1:]
        for expr in [f"{lower} + {lower} + Math.{k} + Math.{k}",
                     f"{k} + {lower} + Math.{k} + {k}", f"A + B + {lower} + Math.{k} + {k}"]:
            yield f"open Math\nA = Math.{k}\nB = {lower}\nH = {expr}\n0"
    for arg in ["meta op", "*op", "(x, y)", "[x,y]", "[(x,q), y]"]:
        for u, v in [("Mk + 1", "Mk + 2"), ("Mk.Algorithm", "Mk.Algorithm"),
                     ("Mk+Other", "Mk"), ("Mk+Other", "Other+Mk"), ("Mk+own", "Mk+more"),
                     ("Mk + 1", "G + 2"), ("H + Mk", "G + Other")]:
            yield f"Mk({arg}) = 0\nOther(t)=t\nG = {u}\nH = {v}\nJ = G + H + Mk\n1"
    for h in ["(p,q)", "[p,q]", "[(p,q)]", "([p], [q])", "[(p, [q])]", "*p",
              "meta p", "p", "[[p,q],r]"]:
        for left, right in [("B + P + R", "A + Q"), ("P+B+R", "A+Q"), ("B+P", "A+P"),
                            ("B + P", "A + Q"), ("Q + R", "P + R")]:
            yield f"P({h})=0\nQ({h})=0\nR(r)=r\nA = {left}\nB = {right}\n0"
    for row in ["v", "~v", "v~", "v~ + 0", "v.Algorithm", "v.string", "v.f"]:
        for prefix, decl in [("open Lib\n", "v"), ("", "v"), ("open Lib\n", "z")]:
            yield ("Lib={public v=99}\nOuter={\nInner={" + prefix + row + "}\nNeed=" + decl
                   + "\nInner + Need\n}\nOuter(7)")


def ordering():
    for nested in ["Inner(y)=A", "Inner(y)={Deep(z)=A\n A}", "Inner(y)={Deep(z)=A\n 1}",
                   "Inner={open {B(z)=A\n0}\n1}", "B* = A", "AA(p)=A\nBB(r)=A"]:
        for row in ["A", "1", "1+{C(y)=A\n0}", "A + {C(y)=A\n1}"]:
            yield "A(x)=x\nF(q)={\n" + nested + "\n" + row + "\n}\nZ(t)=A\n1"
    prefix = "Q(x) = [[x]]\nA* = Q[0]\nAdd(a, b) = a + b\nInc(x) = x + 1\n"
    for marked in ["P* = A", "P = A", "P* = { A }", "P = { A }", "P* = {Z=1\n A}",
                   "T = A\nP* = T", "T* = A\nP = T"]:
        for rest in ["H = reduce(P, Add, Inc)\nJ = reduce(A, Add, Inc)\n",
                     "J = reduce(A, Add, Inc)\nH = reduce(P, Add, Inc)\n"]:
            yield prefix + rest + marked + "\n1"
            yield prefix + marked + "\n" + rest + "1"


def grace():
    for target in ["~P", "P~", "P", "P.string", "~P.string", "P~.string"]:
        for decl in ["P(x)=x", "P=1", "P(x)=x\nop=1", "P=F\nF(x)=x"]:
            for row in ["A=" + target, "A={" + target + "}"]:
                yield f"{decl}\n{row}\nB=A\nC=B+A+1\n0"
    for ops in ["pow", "Math.Pow", "Pow"]:
        for n in ["A", "B", "C", "D"]:
            yield ("open Math\nA = " + ops + "\nB = A\nC={" + ops + "}\nD = { B }\nH = " + n
                   + " + pow + Pow + Math.Pow + A + B + C + D\n0")


def prefixes():
    for target in ["B.M", "B.Z", "B.Z.D", "B.R", "B.R.X", "B.T", "B.T.X", "Top.C.X",
                   "Top.C", "A.X", "Top.N", "Top.P", "Top.P.N", "Top.N.D", "Top.T.A", "Top.Z.A"]:
        for read in ["Z", "T", "1"]:
            yield ("Outer(x,y)={\nTop = {public C={public R=y\nT=x\nx}\nZ=x\n0}\nB=Top.C\n"
                   "A=Top.Z\nK={open " + target + "\n" + read + "}\nK}\n0")
    for target in ["B.Algorithm", "B.Bad.Algorithm", "B.Z.Algorithm", "B.M.Algorithm",
                   "B.Algorithm.Algorithm", "B.Unknown"]:
        for decl in ["open U,V\nU={public B=1}\nV={public B=2}",
                     "B(0)={Algorithm=1\n0}\nB(x)=2", "B(0)={Bad=1\n0}\nB(x)=2"]:
            for end in ["\nT = A.X\n0", "\nK={open Q\nT=A.X\nT}\n0", "\nF=A\nG=F.Y\n0"]:
                yield f"{decl}\nA={target}{end}"


def contexts():
    for target in ["public P(x)=x", "public P=x", "public P(0)=1\npublic P(x)=x",
                   "public P(meta x)=x", "public P(*x)=x", "public P([x])=x", "public P={F(x)=x\n F}"]:
        for n in ["A", "B", "L.P", "P"]:
            for chosen in ["P", "L.P"]:
                yield ("open L\nL = {" + target + "\nInner = P+P\nInner+P}\nA = " + chosen
                       + "\nB = A\nC={" + chosen + "}\nH = " + n + " + L.P + P + A + B + C\n0")
    # Duplicates are deliberately rejected. Inspect the published recovery graph too.
    for target in ["T(x)=x", "T = x", "T(0)=0\nT(z)=z", "T = q.Algorithm", "T = 1", "T = A"]:
        for before in ["T=q.Algorithm\nq=1", "T=1", "T(x)=x", "T=W\nW(x)=x", "T=1.Algorithm"]:
            yield f"{before}\n{target}\nA = T\nAA = {{T}}\nB=A+T\n1"


def write(folder):
    for name, prefix, programs, expected in [
        ("intrinsics", "dot", intrinsics(False), 40),
        ("intrinsic-min", "minimal", intrinsics(True), 25),
        ("suggestions", "suggestions", suggestions(), 60),
        ("identities", "identities", identities(), 119),
        ("ordering-cases", "ordering", ordering(), 52),
        ("grace-cases", "grace-ref", grace(), 60),
        ("prefixes", "prefixes", prefixes(), 102),
        ("context", "context", contexts(), 86),
    ]:
        records = []
        for i, source in enumerate(programs):
            record = {"id": f"{prefix}/{i}", "source": source}
            if name in ("intrinsics", "intrinsic-min"):
                record["sha256"] = hashlib.sha256(source.encode()).hexdigest()
            records.append(json.dumps(record, separators=(",", ":")) + "\n")
        if len(records) != expected:
            raise ValueError(f"{name} produced {len(records)} examples, expected {expected}")
        with (folder / f"{name}.jsonl").open("xb") as out:
            out.write("".join(records).encode())


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--member-cases":
        write_member_cases(Path(sys.argv[2]))
    else:
        write(Path(sys.argv[1]))

"""Independent expectations for the additional review witnesses.

The original reference files and their denominators stay separate. Each
case fixes both its input and the visible error codes before either run.
"""
import json
from pathlib import Path
import sys

URL = "https://katlang.org/fixed-verdicts/a.kat"
OTHER = "https://katlang.org/fixed-verdicts/b.kat"
PUBLIC = {URL: "public A = 1"}
SELF = "SelfDependentInferredParameters"
STATIC = "StaticStructureLimitExceeded"
UNKNOWN = "UndeclaredIdentifier"
LOCAL = "LocalOnlyProperty"
DEPTH = "AstDepthLimitExceeded"
AGGREGATE = "AggregateSourceLengthExceeded"
FORWARD = "UnforwardableParameter"
FAMILY = "UnliftableClauseFamily"
ANONYMOUS = """T(v) = 0
Q = 1 + {
    L = { public x = R }
    R = C
    C = {
        open L
        public T = { public x = 1 }
        x
    }
    R.T.x + 0
}"""


def request(key, source, *errors, **fields):
    return {"id": "review-limit/" + key, "source": source, "expected": list(errors), **fields}


def slots():
    yield request("A3/block", f"M = load('{URL}')\n0", SELF, modules={URL: ANONYMOUS})
    prefix = "O = { public c = { public c = 7 } }\n"
    add = """Add* = {
        B = {
            open O
            T = Tmp
            public K = c
        }
        B.K.c
    }"""
    call = "reduce(P, Add, Inc)"
    for name, declaration, body in (
        ("callback", add, call),
        ("unmarked", add.replace("Add*", "Add"), call),
        ("decided", "Add(a, b)* = a + b", call),
        ("dotted", "Lib = { public " + add + " }", "reduce(P, Lib.Add, Inc)"),
        ("value", add, "repeat(Inc, 1, Add, P, Inc)"),
        ("extension", add, "reduce(P, 4.Dup, Inc)"),
        ("called", add, "reduce(P(x), Add, Inc)"),
    ):
        before = prefix + ("Dup(y)* = [y]\n" if name == "extension" else "")
        before += "Q(x) = [x]\nP* = Q + 0\nInc(x) = x + 1\nH(0) = 42\nH(n) = {\n"
        rows = f"    {declaration}\n    G(x) = {body}\n    n\n}}\nH(0)"
        explicit = name in ("extension", "called")
        pending = before + f"    Tmp = load('{URL}')\n" + rows
        errors = [] if explicit else ["OutputSpreadReferenceNeedsCall"]
        yield request("B2/" + name, pending, *errors, modules=PUBLIC, selection=[SELF] if explicit else None)
        eager = before + "    Tmp = { public A = 1 }\n" + rows
        yield request("B2/eager/" + name, eager, *(errors if name == "decided" else [SELF]))


def clipping():
    for length in (511, 512, 513):
        n = "T" * length
        literal = "a" * (length - 2) + "😀"
        for name, text, code in (
            ("member", f"{n}(x) = {{ public V = x + 1\n0 }}\n{n}.V", LOCAL),
            ("family", f"{n}(0) = 1\n{n}(1) = 2\nA = {n} + 1\n0", FAMILY),
            ("callable", f"{n}(0) = 1\n{n}(1) = 2\nA() = {n}\n0", "UnforwardableCallable"),
            ("parameter", f"{n}(k) = k\nA() = {n}\n0", FORWARD),
            ("position", f"Join({n}, {n}) = 0\nJoin(0, 0) = 1\nX = Join + 0\n0", FAMILY),
            ("open", f"open {n}.X\n{n} = {{ public Y = 1 }}\n0", "UnresolvedOpenTarget"),
            ("string", f"F(x) = '{literal}'.foo\n0", UNKNOWN),
        ):
            yield request(f"C4/{name}/{length}", text, code)


def links():
    ring = "Cap(meta op) = op\nId(v) = v\nD(z) = z\n" + "".join(
        f"L{i} = Cap(Id(K{i} + 0)).Algorithm\nK{i} = L{(i+1) % 62}.repeat(D) + 0\n" for i in range(62))
    directive = f"Lib = load('{URL}')\n"
    before = "F(k) = k\nUse() = F\n"
    later = "Z(k) = k\nLater() = Z\n"
    clause = "H(0) = 42\nH(n) = {\n    " + directive
    end = "    n\n}\n"
    inside = clause + ring + end + later + "H(0)"
    yield request("C1/limit", ring + "0", STATIC)
    for cap in (1000, 1):
        for name, suffix in (("disabled", "0"), ("held", "F() = typo\n0")):
            yield request(f"C1/{name}/{cap}", directive + ring + suffix,
                          "LoadElaborationUnavailable", STATIC, limit=cap)
        yield request(f"C7/early/{cap}", ring + "F() = typo\n0", UNKNOWN, STATIC, limit=cap)
        source = "Outer() = typo\nH(0) = 42\nH(n) = {\n" + directive + ring + "0\n}\nH(0)"
        yield request(f"C7/deferred/{cap}", source, UNKNOWN, STATIC, modules=PUBLIC, limit=cap)
        for label, script, codes in (
            ("earlier", before + inside, [FORWARD]),
            ("later", inside, []),
            ("atroot", before + ring + "0", []),
            ("earlier-both", before + "Other() = undeclared\n" + inside, [UNKNOWN, FORWARD]),
        ):
            yield request(f"C7/{label}/{cap}", script, *codes, STATIC, limit=cap, modules={URL: "0"})
        yield request(f"C7/materialized/{cap}", clause + end + "H(0)", limit=cap,
                      modules={URL: ring + "Anon() = typo\n0"}, selection=[UNKNOWN, STATIC])
    yield request("C7/alias", "A(x, y)* = x, y\nB* = A\n" + inside,
                  "OutputSpreadMarkerOnAlias", STATIC, modules={URL: "0"})
    yield request("C7/family", "F(0, x) = 1\nF(n, y) = 2\nA = F + 1\n" + inside,
                  FAMILY, STATIC, modules={URL: "0"})
    prior = f"G(0) = 0\nG(n) = {{\n    M = load('{URL}')\n{ANONYMOUS}\n    Q\n}}\n"
    yield request("C7/prior", prior + inside, SELF, modules={URL: "0"})


def budgets():
    for name, source in (
        ("load", f"open '{URL}'\nF() = X\n0"), ("parse", f"open '{URL}'\n1 +"),
        ("short", "1 +"), ("valid", "1 + 2"), ("utf16", "😀"),
    ):
        yield request("C2/" + name, source, AGGREGATE, aggregate=1, limit=1, modules={URL: "public X = 1"})
    yield request("C2/edge", "0", aggregate=1, limit=1, modules={})
    first = f"X = load('{URL}')\n"
    second = f"Y = load('{OTHER}')\n"
    yield request("C5/transitive", first + "0", "ModuleImportDepthExceeded",
                  modules={URL: second + "0", OTHER: "0"}, moduleDepth=1)
    yield request("C5/count", first + second + "0", "ModuleCountExceeded",
                  modules={URL: "0", OTHER: "0"}, moduleCount=1)
    body = "public A = 1"
    yield request("C5/charge", first + "0", AGGREGATE, modules=PUBLIC, aggregate=len(first) + len(body))
    yield request("C5/fits", first + "0", modules=PUBLIC, aggregate=len(first) + len(body) + 1)
    yield request("C5/initial", "-" * 301 + "1", DEPTH)
    yield request("C5/rewrite", "Inc(x) = x + 1\nG = " + "-" * 296 + "Inc\nG(1)", DEPTH)
    yield request("C5/marked", "A(x)* = x\n" + "A(" * 100 + "1" + ")" * 100, DEPTH)
    last = "https://katlang.org/fixed-verdicts/c.kat"
    def deep(url):
        return f"public M = load('{url}')" + ".a" * 230
    imports = f"A = load('{URL}')\nZ = load('{OTHER}')\nB = load('{last}')\ntrue"
    yield request("C5/composed", imports, DEPTH, modules={URL: "1" + "+1"*230, OTHER: deep(URL), last: deep(OTHER)})
    for n in (98, 99, 100):
        yield request(f"C5/admit/{n}", "X() = 1" + ".count" * n + "\ntrue",
                      verdict="admitted" if n == 98 else "DepthExceeded")
    waiting = f"H(0) = 42\nH(n) = {{\nopen '{URL}'\nA\n}}\nH(1)"
    for n in (70, 90):
        yield request(f"C5/join/{n}", waiting, modules={URL: "public A = " + "Math.Abs("*n + "1" + ")"*n},
                      joined="admitted" if n == 70 else "DepthExceeded")
    forward = f"G(y) = {{\nF(0) = 0\nF(n) = {{ open '{URL}'\nX }}\nR = F(1)\nR\n}}\nG(1), G(2)\nW = y + 1\nL = {{ public X = y * 100 }}"
    yield request("C5/forward", forward, modules={URL: "public X = y * 10"},
                  selection=["DeferredBranchForwardsEnclosingParameter"])
    reads = f"Z(1) = 1\nZ(a) = {{\nopen '{URL}'\nB = {{\nD = E\nE\n}}\nP, Q = B.D, 1\nQ\n}}\nZ(2)"
    yield request("C5/exposure", reads, modules={URL: "public Other = 7"}, selection=[LOCAL])
    yield request("C5/supplied", reads, modules={URL: "public E = 7"}, joined="admitted")


def paths():
    for name, member, path in (("branch", "Q", "Fam.Q"), ("chain", "Hidden", "Fam.Hidden.Q"),
                               ("extension", "Hidden", "1.Q")):
        text = f"G(x) = {{\n    Fam(1) = {{\n        {member} = 1\n        0\n    }}\n    Q = x + 1\n    public P = {path} + 0\n    0\n}}\nG.P"
        yield request("C6/" + name, text, LOCAL)


def link_ring(n):
    return "Cap(meta op) = op\nId(v) = v\nD(z) = z\n" + "".join(
        f"L{i} = Cap(Id(K{i} + 0)).Algorithm\nK{i} = L{(i+1) % n}.repeat(D) + 0\n" for i in range(n))


def expensive(n):
    return ("Cap(meta op) = op\nId(v) = v\nD(z) = z\n" + "".join(
        f"L{i} = Cap(Id(K{i} + 0)).Algorithm\nK{i} = L{i}.repeat(D) + L{i}.repeat(H) + 0\n" for i in range(n))
        + "H = 0" + "".join(f" + K{i}" for i in range(n)) + "\n")


def fixed(n, declaration):
    return f"Cap(meta op) = op\nId(v) = v\n{declaration}\n" + "".join(
        f"L{i} = Cap(Id(S + 0)).Algorithm\n" for i in range(n)) + "S = " + "".join(
        f"L{i}.repeat(C) + " for i in range(n)) + "0\n0"


def pending(name, content):
    return f"{name}(0) = 42\n{name}(n) = {{\nTmp = load('{URL}')\n{content}n\n}}\n{name}(0)"


def recheck():
    for n in (1, 13, 20, 61, 62):
        yield request(f"again/B2/{n}", fixed(n, "C = 5"), *([STATIC] if n == 62 else []))
    spread = "Q(x) = [x]\nP* = Q + 0\nAdd(a, b) = a + b\nInc(x) = x + 1\n"
    for cap in (1000, 1):
        for label, earlier, codes in (
            ("spread", "J = reduce(P, Add, Inc)\n", ["OutputSpreadReferenceNeedsCall"]),
            ("two", link_ring(63), []),
        ):
            left = "{\n" + pending("H", link_ring(62)) + "\n}"
            right = "{\n" + pending("G", earlier) + "\n}"
            yield request(f"again/B3/{label}/{cap}", spread + "a, b = " + left + ", 1\n" + right,
                          *codes, STATIC, modules=PUBLIC, limit=cap)
        yield request(f"again/C1/main/{cap}", expensive(30) + "F() = typo\n0", UNKNOWN, STATIC, limit=cap)
        yield request(f"again/C1/deferred/{cap}", "F(k) = k\nUse() = F\n" + pending("Outer", expensive(30)),
                      FORWARD, STATIC, limit=cap, modules=PUBLIC)
        yield request(f"again/C1/selected/{cap}", pending("Outer", ""), limit=cap,
                      modules={URL: expensive(30) + "F() = typo\n0"}, selection=[UNKNOWN, STATIC])
        yield request(f"again/C3/receiver/{cap}", "Get(obj) = obj.size + typo\n" + pending("H", link_ring(62)),
                      STATIC, modules=PUBLIC, limit=cap)
    for n in (511, 512, 513):
        name = "Z" * n
        decl = "(x) = { public Sub = { public F = 1\nx }\n0 }"
        yield request(f"again/C2/name/{n}", f"open {name}.Sub\n{name}{decl}\nF", LOCAL)
        yield request(f"again/C2/dot/{n}", f"open L.{name[2:]}.Sub\nL = {{ public {name[2:]}{decl}\n0 }}\nF", LOCAL)
        yield request(f"again/C2/ref/{n}", f"open {name}.Sub\nA{decl}\n{name} = A\nF", LOCAL)
    for label, earlier, codes in (
        ("spread", "J = reduce(P, Add, Inc)\n", ["OutputSpreadReferenceNeedsCall"]),
        ("two", link_ring(63), []),
    ):
        left = "{\n" + pending("H", link_ring(62)) + "\n}"
        right = "{\n" + pending("G", earlier) + "\n}"
        for cap in (1000, 1):
            yield request(f"again/B3/dot/{label}/{cap}", spread + f"R(a, b) = a\n{left}.R({right})",
                          *codes, STATIC, modules=PUBLIC, limit=cap)
    for label, decl in (("closed", "C() = 5"), ("collector", "C(*xs) = xs")):
        for n in (61, 62):
            yield request(f"again/B2/{label}/{n}", fixed(n, decl), *([STATIC] if n == 62 else []))


def fixed_paths():
    block = "{ F(x) = typo\n1 }"
    for label, target, visible in (
        ("group", f"({block}, 2)", False),
        ("operator", f"1 + {block}", False),
        ("index", f"items[{block}]", False),
        ("argument", f"Foo({block})", False),
        ("dot-argument", f"Obj.Foo({block})", False),
        ("nested", f"[({block}, 1)]", False),
        ("list", f"[{block}]", True),
        ("dot", f"{block}.Foo(2)", True),
    ):
        # A dot with arguments still has a path for open-target validation.
        later = ["UnresolvedOpenTarget"] if label in ("dot", "dot-argument") else []
        yield request(f"again/A2/{label}", f"open {target}\n0", "BadOpenForm",
                      *([UNKNOWN] if visible else []), *later)
    yield request("again/A2/valid", f"open {block}\n0", UNKNOWN)
    for position in ("inner", "outer"):
        for label, row in (("prefix", "~x"), ("postfix", "x~"), ("path", "~x.f"), ("ordinary", "x + 1")):
            for stage, use, end, error in (("detect", "A.foo", "n", UNKNOWN), ("resolve", "A", "Tmp + n", FORWARD)):
                before = f"A = {row}\n"
                head = "H(0) = 42\nH(n) = {\n"
                tail = f"G() = {use}\n{end}\n}}\nH(0)"
                start = (before if position == "outer" else "") + head + f"Tmp = load('{URL}')\n"
                source = start + (before if position == "inner" else "") + tail
                # A path infers both x and its fallback f, in that order.
                errors = [error, error] if stage == "resolve" and label == "path" else [error]
                yield request(f"again/A3/{position}/{label}/{stage}", source, *errors, modules=PUBLIC)
    for stage, use, end, error in (("detect", "A.foo", "n", UNKNOWN), ("resolve", "A", "Tmp + n", FORWARD)):
        source = f"H(0) = 42\nH(n) = {{\nTmp = load('{URL}')\nA = x\nG() = {use}\n{end}\n}}\nH(0)"
        yield request(f"again/A3/plain/{stage}", source, modules=PUBLIC, selection=[error])
        eager = source.replace(f"load('{URL}')", "1").replace("A = x", "A = ~x")
        yield request(f"again/A3/eager/{stage}", eager, error)


def next_reviews():
    # A late consulted guard has the same two possible answers as an
    # early one. The bound counts G and all the L nodes in this group.
    intro = "Cap(meta op) = op\nId(v) = v\nD(z) = z\nC() = 5\n"
    guard = "G = Cap(Id(S + 0)).Algorithm\n"
    for n in (20, 60, 61):
        others = "".join(f"L{i} = Cap(Id(K + 0)).Algorithm\n" for i in range(n))
        reads = "".join(f"L{i}.repeat(C) + " for i in range(n))
        for order, links in (("tail", others + guard), ("head", guard + others)):
            for label, term in (("false", "0"), ("true", "a")):
                source = intro + links + f"K = G.repeat(D) + {term}\nS = {reads}K + 0\n0"
                yield request(f"NEXT-B1/{n}/{order}/{label}", source, *([STATIC] if n + 1 >= 62 else []))

    # One module-dependent equation makes the whole refusal provisional.
    intro = ("Cap(meta op) = op\nId(v) = v\nC(a, *p) = a\nA0 = C + 0\nB(p) = p\n"
             f"F(0) = 42\nF(a) = {{\nLib = load('{URL}')\nS = 1\n")
    for mode in ("some", "none"):
        provisional = mode == "some"
        for order, ids in (("forward", [1, 2]), ("reverse", [2, 1])):
            source = intro
            for i in ids:
                extra = " + Lib" if provisional and i == 2 else ""
                source += f"L{i} = Cap(Id(H{i} + 0)).Algorithm\nH{i} = L{i}.repeat(A0) + B + S{extra}\n"
            source += "a\n}\nF(0)"
            when = {"selection": [SELF] * 4} if provisional else {}
            yield request(f"NEXT-B2/{mode}/{order}", source, *([] if provisional else [SELF] * 4),
                          modules={URL: "1"}, **when)

    # Settlement fails before detection can publish the spelling error.
    chain = "".join(f"A{i} = A{i + 1}\n" for i in range(299))
    yield request("next/C3/64", "F() = typo\n" + chain + "A299 = 1\n0", STATIC, bytes=65536, limit=1000)


def owner_lookup():
    # The pending module changes an inferred parameter of Outer, not
    # the set of opens visible to G. Pin both possible selections.
    for marker, row in (("plain", "x"), ("prefix", "~x"), ("postfix", "x~")):
        for mode, contents in (("yes", "public k = 5"), ("no", "public Other = 5")):
            for read in (("A.foo", "foo") if marker == "plain" else ("A.foo",)):
                source = ("open P\nP = { public k = { public foo = 1\n0 }\n0 }\n"
                          f"H(0) = 42\nH(n) = {{\nA = {row}\nOuter = {{\n"
                          f"Y = {{ open '{URL}'\npublic X = k\n0 }}\n"
                          f"G() = {read}\nG() + Y.X.foo\n}}\nn\n}}\nH(0)")
                yield request(f"NEXT-C1/{marker}/{mode}/{read}", source,
                              modules={URL: contents}, selection=[] if mode == "yes" else [UNKNOWN])
        for cause, body in (("AmbiguousOpen", "{ open P, Q\nA.foo }"),
                            ("UnboundLoadReference", "A.load")):
            source = (f"H(0) = 42\nH(n) = {{\nTmp = load('{URL}')\nP = {{ public foo = 1 }}\n"
                      f"Q = {{ public foo = 2 }}\nA = {row}\nG() = {body}\nn\n}}\nH(0)")
            yield request(f"NEXT-C4/{marker}/{cause}", source, cause, modules={URL: "public Other = 1"})


def generate():
    for group in (slots, clipping, links, budgets, paths, recheck, fixed_paths, next_reviews, owner_lookup):
        yield from group()


if __name__ == "__main__":
    with Path(sys.argv[1]).open("xb") as target:
        for case in generate():
            target.write((json.dumps(case, ensure_ascii=False, separators=(",", ":")) + "\n").encode())

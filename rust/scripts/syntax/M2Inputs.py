"""Reproduce the exact, ordered M2 public-consumer inputs. No expected results."""
import hashlib
import json
import random


def sample():
    examples = [
        "Id(a) = a\nId(true)", "K(a) = true\nK(K())", "Id(a) = a\nId(Id())",
        "Id(a) = a\nId(Id(), false)", "Id(a) = a\nId(false, Id()*)",
        "F(a) = a\nF(())", "F(a) = a\nF(()*)",
        "Middle(a, *xs, z) = xs\nMiddle(false, true)",
        "Middle(a, *xs, z) = xs\nMiddle(true, false, true)", "Id(a) = a\nId(true, )",
        "R(*m,s,t)=t\nR(true,false)", "R(*m,s,t)=t\nR(false,true)", "G()=()\nG()",
        "F(*a,*b,*c)=c\nF()", "\u2003(())\r\n", "F(a)=a\nF(F()*,F()*)",
        "F(a,b)=b\nF(F(),F())", "F(*xs)=xs\nF(F()*, )", "F(*xs)=xs\nF(F()*,true,F())",
        "F(a,*xs,z)=xs\nF(F(),true,F(),F(),true)", "F()=true\nF(F(),F()*)", "F(a)=a\nF((F()))",
        "I(*a,*b)=a\nI(I()*)", "Z()=true\nZ(Z()*, )", "F(*a,*b,*c,*d,*e)=true\nF(true)",
        "F(a)=a\nF(\rF()*)", "F(x)=x\r\nF(\u2005true,\r\u2028)", "Id(a)=a\nId(false, Id()*, Id()*)",
        "_()=true\n_()", "F(*xs)=xs\nF(F()*,(),F())",
    ]
    names = ("Id f0 a _2 __ _ Count TRUE false0 meta string While while repeat map first "
             "tick Math Algorithm Arguments Invoke min Order public2 Count0 TRUE_ Tick false_ div0 x K").split()
    for n in names:
        examples.extend([f"{n}({n})={n}\n{n}(true)", f"{n}(*{n})={n}\n{n}({n}(),(),{n}()*)",
                         f"{n}({n})={n}\n{n}({n}())"])
    for m in "MinDecimalPlaces MaxDecimalPlaces load0 meta _ not_".split():
        examples.extend([f"Z({m})={m}\nZ(false)", f"Z(*{m})={m}\nZ(()*)"])
    whitespace = [chr(x) for x in [9, 11, 12, 13, 32, 133, 160, 5760, *range(8192, 8203),
                                   8232, 8233, 8239, 8287, 12288]]
    for s in whitespace:
        examples.extend([f"{s}true{s}", f"{s}F{s}({s}a{s}){s}={s}a{s}\n{s}F({s}F()*)",
                         f"{s}F(a)=a\nF(true,{s})"])

    rng = random.Random(23670219)
    choose = rng.choice

    def space():
        return choose(["", "", "", " ", "\r", "\t", " \r ", choose(whitespace), choose(whitespace) * 2])

    def lines(minimum=0):
        return space() + "".join("\n" + space() for _ in range(rng.randint(minimum, minimum + 2)))

    def parens(s):
        return "(" + space() + s + space() + ")"

    def group(s):
        for _ in range(choose([0, 0, 0, 1, 1, 2, 3, 7])):
            s = parens(s)
        return s

    def sequence(xs):
        return (space() + "," + space()).join(xs)

    for i in range(4000):
        n = choose(names + [f"Test_{i}"])
        ps = rng.sample(names + [f"xs_{i}", f"x_{i}"], rng.randrange(6))
        k = len(ps)
        if i % 19 == 0 and k >= 2:
            collectors = rng.sample(ps, rng.randint(2, k))
        elif k and rng.randrange(3):
            collectors = [choose(ps)]
        else:
            collectors = []
        formals = parens(sequence([("*" if p in collectors else "") + p for p in ps]))
        body = group(choose(ps * 4 + ["true", "false", parens("")]))
        args = []
        for _ in range(choose([0, 1, k, max(0, k - 1), k + 2, rng.randrange(9)])):
            val = choose(["true", "false", parens(""), n + space() + parens("")])
            args.append(group(val) + choose(["", "", "", "*"]))
        trailing = "," if len(collectors) < 2 and args and i % 13 == 0 else ""
        examples.append(lines() + n + space() + formals + space() + "=" + space() + body +
                        lines(1) + n + space() + parens(sequence(args) + trailing) + lines())
    return list(dict.fromkeys(examples))


def edges():
    examples = []

    def add(s):
        if len(s) > 4096:
            raise ValueError("outside the historical source bound")
        examples.append(s.ljust(4096))

    def many(head, expr, count):
        add(head + ",".join([expr] * count) + ")")

    add("\n" * 4090 + "(())")
    add(" " * 4090 + "false")
    add("(" * 65 + "true" + ")" * 65)
    add("F(a)=a\nF(true," + "\r" * 4068 + " )")
    add("F(a)=a\nF(" + "\t" * 4072 + "(F())*)")
    for n in (260, 1000, 2040):
        long = "F" + "x" * n
        add(f"{long}(x)=x\n{long}()")
        add(f"F({long})=()\nF()")
        add(f"F(*m,{long})=true\nF()")
        add(f"F({long})={long}\nF(true)")
    add("F(" + "a" * 4084 + ")=()\nF()")
    names = [f"p{i}" for i in range(820)]
    add("F(" + ",".join(names) + ")=p818\nF()")
    add("F(*" + ",*".join(names[:689]) + ")=p621\nF()")
    for i in range(0, len(names), 215):
        args = ["true" if ix == i else "()" for ix in range(501)]
        add("F(" + ",".join(names[:501]) + f")=p{i%501}\nF(" + ",".join(args) + ")")
    many("Any(*x)=x\nAny(", "()", 1354)
    many("F(x)=x\nF(", "()*", 1021)
    many("F(*x)=x\nF(", "F()", 1021)
    many("F(*x)=x\nF(", "F()*", 816)
    many("F()=true\nF(", "F()*", 816)
    many("F(x)=x\nF(", "false", 680)
    many("F(a,*m,z)=m\nF(F(),", "true", 678)
    add("F(*a,b,c)=b\nF(" + ",".join(["()"] * 1346 + ["false", "true"]) + ")")
    add("F(a,b,*c)=c\nF(true,false," + ",".join(["true"] * 676 + ["F()", "F()"]) + ")")
    return examples


def longs(focused):
    examples = []
    for n in (510, 511, 512, 513, 514, 999):
        name = "L" + "v" * (n - 2) + "z"
        if focused:
            name = "a" * 512 + "b" if n == 513 else "a" * n
        examples.extend([
            f"{name}(x)=x\n{name}()", f"{name}()=true\n{name}(true)", f"{name}(y,*x)=x\n{name}()",
            f"{name}(x)=x\n{name}({name}())",
            f"{name}(a,*xs)=a\n{name}({name}())" if focused else f"{name}(y,*x)=x\n{name}({name}())",
            f"{name}()=true\n{name}({name}()*)", f"{name}(*x)=x\n{name}()", f"{name}(*a,*b)=a\n{name}()",
            f"F({name})=()\nF()" if focused else f"F({name})=true\nF()",
        ])
    return examples


def fingerprint(xs):
    return hashlib.sha256(json.dumps(xs, separators=(",", ":"), ensure_ascii=True).encode()).hexdigest()


def historical():
    # The source vectors and CLI subsequences were recovered independently
    # from the saved final2 library observations and process.json rows.
    for name, sources, indexes, lib_hash, cli_hash in [
        ("comparison-edges1", edges(), list(range(33)),
         "91f443e395dd31f10a63b4f09e277a98c3269687ba6e36a13920d75a67642636",
         "91f443e395dd31f10a63b4f09e277a98c3269687ba6e36a13920d75a67642636"),
        ("comparison-longs-before", longs(False), list(range(0, 54, 7)),
         "47f9c774e1d863692f5da2a50d8f029cfedd8e4d534f1b34daf2bab07989dfb8",
         "31c196fb328cecd7c3e51b52fad2888fa63318ff8f00812e7aa20ed18d9a5d38"),
        ("focused-long-ref", longs(True), list(range(4, 54, 9)),
         "b63e57fe5e27ff1faa97f3f24ba65ebc7622c0f21b62e48e233e2e1c13aceb8a",
         "cf36549390caf06b324a0d0262a3968149d01a4cca5b5808eab10dd549a51e0d"),
        ("comparison1", sample(), list(range(30)) + list(range(238, 4207, 200)),
         "f0f5291cc42a7fc8df7cfd445f3a8c35d1fc43d5c402a1ab871a61b2cbfde2a4",
         "a63a10171394be9190dc39199688a7e35ea904dc6470634ee3fb9a180c20718b"),
    ]:
        if fingerprint(sources) != lib_hash or fingerprint([sources[i] for i in indexes]) != cli_hash:
            raise RuntimeError(f"M2 input drift in {name}")
        yield name, sources, indexes


def extended():
    # Beyond the historical domain. Exercise newly recognized worksheets
    # and rejection independently, including mixed warnings and errors.
    sources = [
        "# c\n()", "public Id(a) = a\nId(true)", "Ä(x)=x\nÄ(true)",
        "Id(a)=a\n(Id(true))", "F(true)\nF(a)=a",
        "Collect(*items) = items\n()*.Collect",
        "F(Ā)=Ā\nF(false)", "Näme(*δ,a,b)=b\nNäme(true,false)",
        "Id(x)=x # body\nId( # comment\n((true)))",
        "A = F([1, 2)\nB = 2\nB", "a, b = 1\nB = 2\n)", "F(x) = 1\nF(0) = 2\n)",
        "F(a) = a\nA = F(1, )\nB = 2\nB", "F(a) = a\nF(1 2)", "1 2 3",
        "A *\nB = 5", "-\r2", "open \"here\"\n2", "'a\u001B\u202e\u2028\u2029\U000e0001Ž🦀' *, false",
    ]
    return sources

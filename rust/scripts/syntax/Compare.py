"""Raw differential for the repaired C# syntax stage. No engine execution."""
import argparse
import collections
from Evidence import candidate as verify_candidate, digest, git, REPAIRED, repaired_inputs
from M2Inputs import extended
import itertools
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RUST = HERE.parent.parent
ROOT = RUST.parent
SEED = 0x4B61744C616E67
COUNTS = dict(cases=1088, probes=2003, displays=678, publications=15)


def read(path):
    return json.loads(path.read_bytes())


def emit(row):
    return json.dumps(row, ensure_ascii=True, separators=(",", ":"), allow_nan=False)


def write_json(path, data):
    with path.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(data, out, ensure_ascii=True, indent=2)
        out.write("\n")


def records(path):
    with path.open(encoding="utf-8-sig") as src:
        for index, row in enumerate(src):
            if not row.strip():
                raise RuntimeError(f"blank row {index} in {path}")
            yield json.loads(row)


def portable(root):
    base = root / "conformance"
    manifest = read(base / "cases.json")
    if manifest["schemaVersion"] != 3:
        raise RuntimeError("unrecognized manifest")
    # One reviewed set shared with the execution floor. The portable
    # ParseError tag alone includes errors found only during elaboration.
    pins = RUST / "katlang/tests/conformance/raw-rejections.txt"
    names = pins.read_text(encoding="utf-8").splitlines()
    rejected = set(names)
    if len(rejected) != 53 or len(names) != 53 or "" in rejected:
        raise RuntimeError("invalid pinned syntax verdicts")
    counts = collections.Counter()
    seen = set()
    for feature in manifest["files"]:
        for case in read(base / feature):
            label = case["id"]
            if label in seen:
                raise RuntimeError(f"duplicate case {label}")
            seen.add(label)
            if label in rejected and case["outcome"] != "ParseError":
                raise RuntimeError(f"raw rejection without a ParseError expectation {label}")
            counts["cases"] += 1
            counts["displays"] += len(case.get("displayChecks") or [])
            counts["publications"] += int("expectedCachePublications" in case)
            yield dict(id="case/" + label, source=case["source"], feature=feature,
                       syntax="malformed" if label in rejected else "clean",
                       expected_code=case.get("expectedDiagnosticCode"),
                       fragment=case.get("expectedParseDiagnosticFragment"),
                       outcome=case["outcome"], excluded=bool(case.get("leanExclusionReason")))
            for i, probe in enumerate(case.get("probes") or []):
                counts["probes"] += 1
                yield dict(id=f"probe/{label}/{i}", source=probe["source"], feature=feature,
                           syntax="clean",
                           outcome=probe["expectedNeutral"], excluded=bool(probe.get("leanExclusionReason")))
    if rejected - seen:
        raise RuntimeError(f"absent pinned rejections {rejected - seen}")
    if counts != COUNTS:
        raise RuntimeError(f"expected the entire pinned corpus, discovered {counts}")


def inputs(path, sources):
    seen = set()
    with path.open("x", encoding="utf-8", newline="\n") as dest:
        for item in sources:
            if "units" in item:
                if "source" in item or not all(type(u) is int and 0 <= u <= 65535 for u in item["units"]):
                    raise RuntimeError(f"bad unit input {item['id']}")
            elif not isinstance(item["source"], str):
                raise RuntimeError(f"bad source {item['id']}")
            if item["id"] in seen:
                raise RuntimeError(f"bad input {item['id']}")
            seen.add(item["id"])
            dest.write(emit(item) + "\n")
    if not seen:
        raise RuntimeError("empty discovery")
    print("Selected", len(seen), path, digest(path), flush=True)


def judge(spec, observation):
    diagnostic = observation["diagnostics"]
    codes = [d[1] for d in diagnostic]
    flags = observation["limits"]
    if len(flags) != 4 or any(type(v) is not bool for v in flags) or sum(flags) > 1:
        raise RuntimeError(f"invalid terminal state {spec['id']}")
    limited = any(flags)
    reasons = ["SourceLengthExceeded", "NestingTooDeep", "ExpressionChainTooDeep", "AstDepthLimitExceeded"]
    limit = reasons[flags.index(True)] if limited else None
    if limited and (not observation["blocked"] or
                    (limit not in codes and "DiagnosticCountExceeded" not in codes)):
        raise RuntimeError(f"missing terminal reason {spec['id']}")
    if any(code in codes and code != limit for code in reasons):
        raise RuntimeError(f"terminal code disagrees with state {spec['id']}")
    if bool(observation["errors"]) != observation["blocked"]:
        raise RuntimeError(f"wrong error bit {spec['id']}")
    if observation["blocked"] != any(d[3] == "Error" for d in diagnostic):
        raise RuntimeError(f"hidden error {spec['id']}")
    raw = "limit" if limited else "malformed" if observation["blocked"] else "clean"
    stage = "n/a"
    if spec["id"].startswith("case/") and raw == "clean":
        stage = {"ParseError": "elaboration", "EvalError": "evaluation", "Evaluates": "evaluates"}[spec["outcome"]]
    if spec["id"].startswith("probe/") and raw == "clean":
        stage = "evaluates" if spec["outcome"].startswith("ok ") else "evaluation"
    # A portable failure pins the code and, independently, any required
    # fragment. A later elaboration error is recorded without demanding
    # that the raw parser produce it.
    if spec.get("syntax") == "malformed":
        code = spec["expected_code"]
        if not any(d[1] == code and d[3] == "Error" for d in diagnostic):
            raise RuntimeError(f"missing portable error {code} for {spec['id']}")
        fragment = spec["fragment"]
        if fragment and not any(fragment in d[5] for d in diagnostic):
            raise RuntimeError(f"missing portable diagnostic fragment for {spec['id']}")
    return dict(raw=raw, limit=limit, later=stage,
                expected_code=spec.get("expected_code"), codes=codes, severity=[d[3] for d in diagnostic])


def compare(inputs_file, reference, candidate, out):
    counts = collections.Counter()
    stages = collections.Counter()
    differences = collections.Counter()
    per_feature = collections.defaultdict(collections.Counter)
    expected_keys = set("id tokens diagnostics limits blocked errors reserved height tree".split())
    with (out / "results.jsonl").open("x", encoding="utf-8", newline="\n") as results, \
         (out / "differences.jsonl").open("x", encoding="utf-8", newline="\n") as mismatches:
        for case, ref, live in itertools.zip_longest(records(inputs_file), records(reference), records(candidate)):
            if case is None or ref is None or live is None or case["id"] != ref["id"] or case["id"] != live["id"]:
                raise RuntimeError("omitted, extra or reordered record")
            if set(ref) != expected_keys or set(live) != expected_keys:
                raise RuntimeError(f"missing field {case['id']}")
            differing = [k for k in sorted(expected_keys) if emit(ref[k]) != emit(live[k])]
            name = case["id"]
            feature = case.get("feature", name.split("/")[0])
            row = judge(case, ref)
            if "syntax" in case and row["raw"] != case["syntax"]:
                differing.append("portable_intent")
            required = {"valid": "clean", "clause-proof": "clean", "invalid": "malformed"}.get(feature)
            if required and row["raw"] != required:
                differing.append("generated_intent")
            if feature == "guard":
                expected = {"structure": "AstDepthLimitExceeded", "chain": "ExpressionChainTooDeep",
                            "nesting": "NestingTooDeep"}[name.split("/")[1]]
                if row["limit"] != expected or row["codes"][-1] != "DiagnosticCountExceeded":
                    differing.append("omitted_limit")
            if feature == "warnings":
                n = case["limit"]
                label = name.split("/")[-1]
                early = label == "early"
                warnings = n - int(early or label == "below")
                reasons = (["UnexpectedToken"] if early else []) + ["DeconstructionCountMismatch"] * warnings
                severities = (["Error"] if early else []) + ["Warning"] * warnings
                if label in ("extra", "late", "early"):
                    reasons.append("DiagnosticCountExceeded")
                    severities.append("Error" if label == "late" else "Warning")
                if (row["codes"] != reasons or row["severity"] != severities or
                        ref["errors"] != int(early or label == "late")):
                    differing.append("retention_order")
            if feature == "structure":
                target = int(name.split("/")[-1])
                reached = ref["height"] == target and not ref["blocked"] if target <= 640 else (
                    row["codes"] == ["AstDepthLimitExceeded"] and ref["height"] == -1)
                if not reached:
                    differing.append("structural_depth")
            if feature == "nesting":
                if ("NestingTooDeep" in row["codes"]) != (int(name.split("/")[-1]) > 384):
                    differing.append("weighted_depth")
            if differing:
                differences.update(differing)
                counts["disagreements"] += 1
                mismatches.write(emit(dict(case=case, fields=differing, reference=ref, rust=live)) + "\n")
            elif row["raw"] == "malformed":
                counts["correct_rejections"] += 1
            counts["attempted"] += 1
            counts[row["raw"]] += 1
            stages[row["later"]] += 1
            per_feature[feature][row["raw"]] += 1
            if differing:
                per_feature[feature]["disagreements"] += 1
            if "units" in case:
                counts["lower_unit_inputs"] += 1
            results.write(emit(dict(id=name, feature=feature, excluded=case.get("excluded"),
                                    differences=differing, **row)) + "\n")
    found = coverage(inputs_file, reference, candidate, out)
    counts["unexecuted"] = found["unexecuted"]
    if not counts["attempted"] or counts["attempted"] != found["paired"]:
        raise RuntimeError("incomplete comparisons")
    summary = dict(totals={k: counts[k] for k in ["attempted", "clean", "malformed", "correct_rejections",
                                                  "limit", "disagreements", "unexecuted", "lower_unit_inputs"]},
                   by_stage=dict(stages), differences=dict(differences), by_feature=dict(per_feature),
                   files={p.name:digest(p) for p in (inputs_file,reference,candidate)})
    write_json(out / "summary.json", summary)
    print(summary["totals"], dict(stages), dict(differences), flush=True)
    if counts["disagreements"]:
        raise RuntimeError("raw observations differ")



def generated():
    """Deterministic mutations of real productions, with all variants retained."""
    rng = random.Random(SEED)
    example = [
        "2 + 3 * 4", "1 2 3", "A*\nB", "A *\nB", "A *\nB = 5", "-2", "-\r2", "-\r\n2", "-\n2", "-\u20282",
        "a < b <= c", "(a < b) <= c", "not x > 3", "F = x", "F() = x", "F(()) = x", "F([]) = x",
        "F(a,b)=a+b\nF(1 2)", "F(a) = a\nA = F(1, )\nB = 2\nB", "A = F([1, 2)\nB = 2\nB",
        "'# {not a comment}'", 'A = "abc\nB = 2\nB', 'open "x"\nB=2\nB', "F(x) = x\nF(())",
        "F(x) = x\nF(()*)", "C(a,*xs,b,c)=xs\nC(true,(),false,true)", "a, b = { c, d = 7, 10\n c, d }\na + b",
        "F(* xs)=xs\nF()", "F(a)=G(a)\nF(true)", "load(a)=a\nload(false)", "--help", "--", "42", "-1",
        "F(a,a)=0\nF(a,b)=0\nF(a,1)=2", "(A.B)(x)", "A*(1)", "A*.B.C(1,2)", "x = (x)~",
        "open (X.Y), 'url', {public A=1}.A", "A()= {x=2}\nA", "A(()) = {x=2}\nA",
    ]
    # Revisit the consumer and CLI migration examples with both raw readers.
    # The last four use the C# nesting profile here. The native library
    # exercises these exact sources with its separate limit in consumer.rs.
    grouped = "(" * 2046 + "true" + ")" * 2046
    for i, source in enumerate([
        "", "1", "1 + 1", "()()", "false,true", "() *", "😀", "['text']", "open Math\ntrue",
        "F(a,a)=a\nF(true,true)", "F(*a,*b)=true\nF(true,)", "F(a)=x\nF(false)", "G()=true\nF()",
        "F(* xs)=xs\nF()", "F(x)=x\nF( () * )", "F(x)=x\nF(F(true))",
        "MinDecimalPlaces()=true\nMinDecimalPlaces()", "Y(x)=x\nY(Z())", "F(a)=a\nF(true, )\n1",
        "F()=true\nF()\nF()", "f()=true\nf(,)", "F(a)=G(a)\nF(true)", "load(a)=a\nload(false)",
        "--help", "--version", "--no-such-option", "--", "42", "-1",
        "F(a,*x,b,c)=((c))\nF((),true*,(),(),())", "a,*b,c=1\nb", "Z(true)=0\nZ(false)=1",
        "F((x)) = 1", 'open "abc\nB = 2\nB', "x #y \r+2", "A = F([1, 2)\nB = 2\nB",
        "F(-0)=1\nF(0.0)=1", grouped, grouped + " ", "(" * 4096, "()." * 1_000_000,
    ]):
        yield dict(id=f"migration/{i}", source=source)
    # Same written declarations as the closed Lean clause witnesses.
    for i, source in enumerate(["F()=()", "F(())=()", "F('')=()"]):
        yield dict(id=f"clause-proof/{i}", source=source)
    # Only a distinct plain binder can establish a catch-all.
    for i, source in enumerate([
        "F(meta x)=1\nF(y)=2\nF(1)=3",
        "F(y)=1\nF(meta x)=2\nF(1)=3",
        "F(meta x)=1\nF(y,z)=2\nF(1)=3",
        "F(meta x)=1\nF(y)=2\nF(z)=3\nF(1)=4",
        "F(x)=1\nF(y)=2\nF(1)=3",
    ]):
        yield dict(id=f"meta-duplicate/{i}", source=source)
    # A report about a written dot expression outlives open normalization.
    for i, source in enumerate([
        "open T.f() *, B", "open T.f(1) * , B", "open ~T.n() *, J", "open ~T *.",
        "open T.x(1).y() *, J", "open T.f(1) *; B", "open T.f() *:1", "open 1.x * , J",
        "open A.~X *.x", "open (Q.k(1) *), M", "open A.~X *.x(1) *, B", "(a *)", "(a.x() *)",
    ]):
        yield dict(id=f"open-recovery/{i}", source=source)
    spaces = ["", " ", "\t", "\r", "\n", "\r\n", "\u2028", "# comment\n", "©", "𐐀", " #\r", "\u00a0"]
    for i, source in enumerate(extended()):
        yield dict(id=f"public/{i}", source=source)
    for i, source in enumerate(example):
        yield dict(id=f"witness/{i}", source=source)
    fragments = ["a", "1", "'#'", "(a)", "[]", "true", "~x", "z~", "{}", "x.F", "x.F()", "(A,B)", "a*", "!", "1\u0301"]
    after = ["*", "-", ".", "+", ",", "(", "[", "{", "==", "and", "not", "~", ":", ";", "=", ")", "^"]
    right = ["", "b", "B=7", "F(x)=2", "public C=1", "*xs=2", "'x'", "()", "2*", ".f", "}", "open x", "x,y=0", "©"]
    for i, (op, gap, r) in enumerate(itertools.product(after, spaces, right)):
        yield dict(id=f"boundary/{i}", source=rng.choice(fragments)+rng.choice(spaces)+op+gap+r+"\nLater=3\nLater")
    patterns = ["x","z", "*x", "x*", "* x", "**x", "meta x", "meta", "meta meta x", "meta [x]", "(x)", "(x,y)", "[x]", "[]",
                "()", "(*xs)", "[*x,*y]", "[[x],()]", "x~", "~x", "-1", "- 1", "-x", "load", "true", "1.0", "1", "1e0", "-0", "0e1",
                "'#'", '"no"', "{x=1}", "©", "a?", ",", "--", " ", "open"]
    for i, item in enumerate(patterns):
        for j, tail in enumerate(["","x",",x",",meta x",",*x",",*y",",",",x,x",",[*x]",",()"]):
            s = f"F({item}{tail})=x\n" + rng.choice(["F(x)=1","F()=1,2",f"F({item}{tail})=2","public F(*b)=1", "F(())*=1"])
            yield dict(id=f"pattern/{i}/{j}", source=s+"\nF")
    atoms = ["a","ā９", "Foo","1","1__2.0e-1","false","true","()","'string { # }'","[]","{x=2\nx}", "z()"]
    operators = [" + "," - "," * "," / "," div "," mod "," ^ "," == "," < "," >= "," or "," xor "," and "]
    def expression(n):
        if not n:
            return rng.choice(atoms)
        child = lambda: expression(n-1)
        op = rng.randrange(13)
        if op == 0:
            return "(" + child() + ")"
        if op == 1:
            return "[" + child() + ", " + child() + "]"
        if op == 2:
            return "A(" + child() + ", " + child() + ")"
        if op == 3:
            return "{" + child() + "}"
        if op == 4:
            return "(" + child() + ").foo"
        if op == 5:
            return "(" + child() + ")[0,1]"
        if op == 6:
            return "not (" + child() + ")"
        if op == 7:
            return "-(" + child() + ")"
        if op == 8:
            return "("+child()+"*, "+child()+")"
        if op == 9:
            return "("+child()+") < ("+child()+") == ("+child()+")"
        return "("+child()+")"+rng.choice(operators)+"("+child()+")"
    for i in range(500):
        e = expression(i%4+1)
        valid = rng.choice(["","A = ", "public Fn(a,*xs,z)= ", "F((x,y),[a,*b])= ", "a,*m,z = ", "open M\n", "open 'url'\nFoo= "])+e+"\nNext = true\nNext"
        # A mixed formula can itself require recovery, in particular when
        # an operand ends in a spread. Keep that observation as generated.
        yield dict(id=f"formula/{i}",source=valid)
        indexes = [k for k,t in enumerate(valid) if t in "(){}[],="]
        at = rng.choice(indexes)
        for j, replacement in enumerate(["",rng.choice(")]}"),rng.choice(spaces),"~*#.\n"]):
            yield dict(id=f"mutated/{i}/{j}",source=valid[:at]+replacement+valid[at+1:])
    words = atoms+patterns+operators+spaces+after+right+[
        "x = ", "public", "open", "load('f')", "meta", "a*,", "**", "~~~", ".~", "[]", "}{",
        "#\n","*", "1e-99999999", "123_4", "٠", "'lost", '"{', '\x00', "~~b~", "1___", "()", "a(", "a, b = "]
    for i in range(6000):
        s = "".join(rng.choices(words,k=rng.randint(1,23)))
        yield dict(id=f"noise/{i}",source=s)
    for i,source in enumerate(["1 2 3 4", "!"*1002, "F(x)=1\nF(0)=2\n1 2", "a, b=1\nc, d=1\n1 2",
                                "1 2\nload(x)=3\n()", "©#a\n©b\n©", "a, b = 1\n"*20]):
        for n in [1,2,3,999,1000]:
            yield dict(id=f"cap/{i}/{n}",source=source,limit=n)
    for kind, prefix, core, suffix, boundary in [
            ("group","(","1",")",95), ("block","{","1","}",95), ("list","[","1","]",127), ("call","x(","y",")",127),
            ("not","not ","x","",382), ("minus","-","x","",382), ("power","1 ^ ","x","",256), ("product","1*","x","",256),
            ("dot","","x",".x",256), ("spread","","x","*",256), ("select","","x","[0]",256), ("compare","a<","x","",256),
            ("power-minus","-1 ^ ","1","",191)]:
        for i in range(boundary-1,boundary+3):
            yield dict(id=f"depth/{kind}/{i}",source=prefix*i+core+suffix*i)
    # The outer expression and unary frames cost two. Each group adds
    # four, a trailing-brace call five, and each pattern atom adds one.
    for depth in (383, 384, 385):
        for label, src in [
            ("list-head", "["*(depth-1)+"x"+"]"*(depth-1)),
            ("meta-head", "meta "*(depth-1)+"x"),
            ("star-head", ("*~"*depth)[:depth]+"x"),
            ("grace-head", ("~*"*depth)[:depth]+"x"),
        ]:
            yield dict(id=f"nesting/{label}/{depth}",source=f"F({src})=true")
        for label, prefix, suffix in [("trailing","x{","}"),("group","(",")"),("block","{","}")]:
            yield dict(id=f"nesting/{label}/{depth}",
                       source=prefix*(380//(5 if label == "trailing" else 4))+"-"*(depth-382)+"x"+
                       suffix*(380//(5 if label == "trailing" else 4)))
    for height in (639,640,641):
        # Three chains, each below 256, separated by two list literals.
        src = "[[x" + "+x"*(height-428) + ("]" + "+x"*212)*2
        yield dict(id=f"structure/{height}",source=src)
    # Rust str excludes these lower-boundary fixtures. Include bad units
    # inside quoted operands, rendered suggestions, duplicate heads and open.
    for i, bad in enumerate(["\ud800", "\udfff", "\udcbc\ud840", "𝔸\ud900X", "x"*510+"\udfff"]):
        for j, template in enumerate([
            "'X'", "A='X'", "'X' *,2", "('X' *)", "('X',true) *,2", "['X'] *,2",
            "F('X') *,2", "open 'X'", "open 'X' *,2", '("X" *)', "F('X') = 1\nF('X')=2",
            "'X \nY=2", "'X' + 1", "x.'X'",
        ]):
            raw = template.replace("X", bad).encode("utf-16-le", "surrogatepass")
            units = [int.from_bytes(raw[k:k+2], "little") for k in range(0, len(raw), 2)]
            yield dict(id=f"units/{i}/{j}", units=units)
    # A missing root and the kind of refusal are independent of prefix length.
    tail = "+x"*212
    for kind, body in [("structure", f"[[x{tail}+x]{tail}]{tail}"),
                       ("chain", "x" + "+x"*257), ("nesting", "("*97 + "x" + ")"*97)]:
        for i, (start, cap) in enumerate([("@", 1), ("1 2\n", 1), ("x,y = 1\n", 1),
                                            ("@"*1000, 1000), ("!@©\n", 3)]):
            yield dict(id=f"guard/{kind}/{i}",source=start + body, limit=cap)
    # Use distinct targets. Repeating one declaration also introduces
    # duplicate-name errors and cannot witness a warning-only overflow.
    for cap in (1, 2, 1000):
        rows = [f"a{i}, b{i} = 1\n" for i in range(cap + 1)]
        for label, src in [
            ("below", "".join(rows[:cap-1])),
            ("exact", "".join(rows[:cap])),
            ("extra", "".join(rows)),
            ("late", "".join(rows) + ")"),
            ("early", ")\n" + "".join(rows[:cap])),
        ]:
            yield dict(id=f"warnings/{cap}/{label}", source=src, limit=cap)
    for count in (999,1000,1001):
        yield dict(id=f"flood/{count}",source="!"*count)
    for i in [4095,4096,4097,2097151,2097152,2097153]:
        yield dict(id=f"length/{i}",source=" "*(i-4)+"true")

    # Guaranteed clean constructions and guaranteed failures have
    # independent checks in addition to the complete equality test.
    for i in range(512):
        a,b = rng.sample(["true", "()", "x", "33e-5", "'raw # 𐐀'", "[8,2]", "Q()", "Ā２"], 2)
        op = rng.choice(operators)
        block = rng.choice(["({a})", "[{a}, {b}]", "Q({a}, {b})", "({a}, {b})", "{{ {a}, {b} }}"])
        expr = block.format(a=a, b=b)
        gap = rng.choice([" ", "\t", "\r", "\u00a0", "\u2028"])
        source = f"F(x,*xs,y,z){gap}= ({expr}){op}({a}) #mixed\r\nF({a}, {b}, [])"
        yield dict(id=f"valid/{i}", source=source)
        yield dict(id=f"invalid/{i}", source=source + rng.choice(["]", "\n@", "\n)", "\n'bad", "\n1 2"]))
    for s in ["1e-1000000000", "1.0e-999999999", "1.0e-1000000000", "0e-1000000000"]:
        yield dict(id="exponent/" + s, source=s)

def suites(reference, out, env, root=ROOT):
    paths = HERE / "Suites.txt"
    names = paths.read_text(encoding="utf-8").splitlines()
    if len(names) != 67 or names != sorted(set(names)):
        raise RuntimeError("suite inventory changed")
    for p in names:
        if not (root / p).resolve().is_relative_to(root / "dotnet/tests") or not p.endswith(".cs"):
            raise ValueError(f"unexpected test path {p}")
    write_json(out / "suite-sources.json", {p: digest(root / p) for p in names})
    all_cases = out / "suite-literals.jsonl"
    subprocess.run(["dotnet", reference, "--suites", root, paths, all_cases],
                   cwd=root, env=env, check=True)
    by_path = collections.Counter()
    for record in records(all_cases):
        by_path[record["id"].removeprefix("suite/").rsplit("/", 2)[0]] += 1
        yield record
    if set(by_path) != set(names) or any(by_path[name] == 0 for name in names):
        raise RuntimeError(f"empty or unlisted suite: {set(by_path) ^ set(names)}")
    write_json(out / "suite-counts.json", {p: by_path[p] for p in names})


def coverage(inputs_file, reference, candidate, out):
    # Check every selected ID even if one observer stopped in the middle.
    discovered = [row["id"] for row in records(inputs_file)]
    expected = set(discovered)
    measured = {}
    executed = expected.copy()
    for path in (reference, candidate):
        ids = [row["id"] for row in records(path)] if path.is_file() else []
        observed = set(ids)
        executed.intersection_update(observed)
        measured[path.name] = dict(count=len(ids), missing=sorted(expected - observed),
                                   extra=sorted(observed - expected), exact_order=ids == discovered)
    result = dict(discovered=len(discovered), paired=len(executed), observers=measured,
                  unexecuted=len(expected - executed), unexecuted_ids=sorted(expected - executed))
    write_json(out / "coverage.json", result)
    if not discovered or len(discovered) != len(expected) or not all(v["exact_order"] for v in measured.values()):
        raise RuntimeError("observer coverage failure, see " + str(out / "coverage.json"))
    return result


def checked_test(command, env):
    proc = subprocess.run(command, cwd=RUST, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    print(proc.stdout, flush=True)
    proc.check_returncode()
    if "test result: ok. 1 passed; 0 failed; 0 ignored;" not in proc.stdout:
        raise RuntimeError("expected exactly one executed test")


def environment():
    return {k: v for k, v in os.environ.items()
            if not k.upper().startswith(("KATLANG_REGENERATE_", "KATLANG_FORCE_INVOCATION_PLANS"))}


def build_reader(root, out, env):
    build = out / "artifacts"
    subprocess.run(["dotnet", "build", root / HERE.relative_to(ROOT) / "Reference/Raw.csproj", "--artifacts-path",
                    build, "-c", "Release", "--nologo"], cwd=root, env=env, check=True)
    reader = build / "bin/Raw/release/KatLang.Tests.dll"
    table = out / "units.bin"
    subprocess.run(["dotnet", reader, "--units", table], cwd=root, env=env, check=True)
    if digest(table) != "3260c2f4ac609f13cd341f6fe102e93d302fe16d03fee4d54e7f4f45fee3d0af":
        raise RuntimeError("reference unit table drift")
    return reader, table


def run(out, manifest):
    if out.resolve().is_relative_to(ROOT):
        raise ValueError("use a new directory outside the checkout")
    out.mkdir(parents=True)
    identity = verify_candidate(manifest)
    root = out / "source"
    write_json(out / "reference-inputs.json", repaired_inputs(root, create=True))
    print("Working-tree manifest", identity, flush=True)
    (out / "manifest.tsv").write_bytes(manifest.read_bytes())
    env = environment()
    reader, table = build_reader(root, out, env)
    env.update(KATLANG_UNIT_TABLE=str(table))
    checked_test(["cargo","test","--locked","-p","katlang-kernel","--test","lexical",
                  "--","--ignored","--exact","compare_all_units"], env)
    selected = (portable(root), generated(), suites(reader, out, env, root))
    write_json(out / "generator.json", {"seed": SEED, "python": sys.version, "script": digest(Path(__file__)),
                                       "candidate": identity, "units": digest(table),
                                       "reference": REPAIRED, "checkout": git("rev-parse", "HEAD").strip()})
    input_file = out / "input.jsonl"
    inputs(input_file, itertools.chain.from_iterable(selected))
    reference = out / "reference.jsonl"
    candidate = out / "rust.jsonl"
    try:
        subprocess.run(["dotnet", reader, input_file, reference], cwd=root, env=env, check=True)
        env.update(KATLANG_RAW_INPUT=str(input_file), KATLANG_RAW_OUTPUT=str(candidate))
        checked_test(["cargo", "test", "--locked", "-p", "katlang", "--lib", "--", "--ignored",
                      "--nocapture", "--exact", "frontend::raw_tests::export"], env)
    finally:
        if verify_candidate(manifest) != identity:
            raise RuntimeError("candidate changed during the comparison")
        if repaired_inputs(root) != read(out / "reference-inputs.json"):
            raise RuntimeError("repaired observer inputs changed")
        coverage(input_file, reference, candidate, out)
    summaries(out)


def observed(path):
    """Count wire tags actually emitted. This measures observations, not paths
    through every helper or every variant of an error with the same code.
    """
    def variants(file, name):
        source = (RUST / file).read_text(encoding="utf-8")
        body = source.split(f"pub enum {name} {{", 1)[1].split("\n}", 1)[0]
        return set(re.findall(r"^    (\w+)(?:\s*=\s*\d+)?,", body, re.MULTILINE))

    def reported(*files):
        # Later stages report codes of their own. Raw syntax can show only
        # those chosen by the syntax renderer and by its retention rules.
        names = set()
        for file in files:
            source = (RUST / file).read_text(encoding="utf-8")
            names |= set(re.findall(r"\b(?:Diagnostic)?Code::(\w+)", source))
        if not names <= variants("katlang/src/diagnostic.rs", "DiagnosticCode"):
            raise RuntimeError("unknown syntax diagnostic")
        return names

    adapter = (HERE / "Reference/Program.cs").read_text(encoding="utf-8")
    alphabet = {
        "tokens": variants("katlang-kernel/src/lexer.rs", "Kind"),
        "tree": set(re.findall(r'\bAdd\(\s*"(\w+)"', adapter)),
        "diagnostics": reported("katlang/src/frontend.rs", "katlang/src/frontend/message.rs"),
        "severities": {"Input/Error", "Lexer/Error", "Parser/Error", "Parser/Warning",
                       "Retention/Warning", "Retention/Error"},
    }
    found = {kind: {} for kind in alphabet}
    for entry in records(path):
        def hit(kind, name):
            item = found[kind].setdefault(name, {"count": 0, "example": entry["id"]})
            item["count"] += 1
        for token in entry["tokens"]:
            hit("tokens", token[0])
        for node in entry["tree"] or ():
            hit("tree", node[0])
        for stage, reason, _, severity, _, _ in entry["diagnostics"]:
            hit("diagnostics", reason)
            hit("severities", stage + "/" + severity)
    for kind, expected in alphabet.items():
        seen = found[kind].keys()
        if not expected or seen != expected:
            raise RuntimeError(f"incomplete {kind} coverage in {path.name}: "
                               f"missing {sorted(expected - seen)}, unknown {sorted(seen - expected)}")
    return found


def summaries(out):
    groups = ["portable", "generated", "suites"]
    input_file = out / "input.jsonl"
    reference = out / "reference.jsonl"
    candidate = out / "rust.jsonl"
    # Keep a corpus-only summary and a single strict overall verdict. Every
    # source is sent through both observers once, regardless of earlier errors.
    streams = [records(p) for p in [input_file, reference, candidate]]
    errors = []
    for group in groups:
        target = out / group
        target.mkdir()
        count = (COUNTS["cases"] + COUNTS["probes"] if group == "portable" else
                 sum(1 for _ in generated()) if group == "generated" else
                 sum(read(out / "suite-counts.json").values()))
        files = [target / n for n in ["input.jsonl", "reference.jsonl", "rust.jsonl"]]
        for stream, path in zip(streams, files):
            with path.open("x", encoding="utf-8", newline="\n") as dest:
                for _ in range(count):
                    dest.write(emit(next(stream)) + "\n")
        try:
            compare(*files, target)
        except RuntimeError as err:
            errors.append(f"{group}: {err}")
    if any(next(stream, None) is not None for stream in streams):
        raise RuntimeError("observer or selection exceeded discovery")
    tags = {p.stem: observed(p) for p in (reference, candidate)}
    write_json(out / "observations.json", tags)
    if errors:
        raise RuntimeError(", ".join(errors))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path, help="New external evidence directory")
    cli.add_argument("manifest", type=Path, help="Frozen whole-tree manifest.tsv")
    opts = cli.parse_args()
    run(opts.out.resolve(), opts.manifest.resolve())

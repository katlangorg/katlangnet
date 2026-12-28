"""Assemble the M4 benchmark before reading any implementation answers."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[3]
PIN = {"decision/explorer": 2827, "decision/sem2b": 744, "decision/spec": 1088,
       "decision/tutorial": 184, "decision/witness": 48, "signature": 299}


def digest(text):
    return hashlib.sha256(text.encode("utf8")).hexdigest()


def portable():
    manifest = json.loads((ROOT / "conformance/cases.json").read_bytes())
    for name in manifest["files"]:
        for case in json.loads((ROOT / "conformance" / name).read_bytes()):
            key = "portable/" + case["id"]
            yield key, case["source"], {}
            for i, probe in enumerate(case.get("probes", [])):
                yield f"{key}/probe-{i}", probe["source"], {}


def decisions(path):
    counts = Counter()
    for line in path.read_bytes().splitlines():
        p = json.loads(line)
        if p["sha256"] != digest(p["source"]):
            raise ValueError(p["id"])
        counts[p["group"]] += 1
        yield p["group"] + "/" + p["id"], p["source"], {}
    if counts != PIN:
        raise ValueError(counts)


def additions(cases):
    witness = 'open "here"\n2'
    yield "recovered", witness, {}
    yield "recovered-async", witness, {"modules": {}}
    for size in (4095, 4096, 4097):
        for name, source in [("pass", "Id(a) = a\nId(true)"),
                             ("closed", cases["portable/empty-parameter-list-rejects-a-misspelled-name"])]:
            if not source.isascii():
                raise ValueError("use UTF-16 for padding")
            yield f"cutoff/{size}/{name}", source.ljust(size), {}
    yield "number-duplicate", "F(1) = 1\nF(1.0) = 2\nF(x) = 0\nF(1)", {}
    cycle = "X(x) = x\nY(y) = y\nA = B + X\nB = A + Y\n0"
    yield "oscillation", cycle, {}
    yield "exhaustion", cycle, {"bytes": 1024}
    pre = ("Cap(meta op) = op\nId(v) = v\nC(a, *p) = a\nW(x, y) = x\nX1(x) = x\nY1(y) = y\nD(z) = z\n"
           "Outer(a) = {\n    L = Cap(Id(K + ")
    end = ("0)).Algorithm\n    K = L.repeat(D) + 0\n    A = L.repeat(W) + B + X1\n"
           "    B = A + Y1\n    0\n}\n0")
    yield "self-supported", pre + end, {}
    yield "undetermined", pre + "A + " + end, {}
    for kind, body in [("transparent", "P"), ("carrier", "{ P }")]:
        yield kind, f"P(n) = {{ public N = 1\n n }}\nA = {body}\nA(true)", {}
    late = "Mk(n) = n + 1\nR = Mk.Algorithm\nUnused = R.load + load\n1"
    yield "late-full", late, {}
    yield "late-one", late, {"limit": 1}
    url = "https://modules.example/"
    load = "load('" + url + "good.kat')"
    modules = {url + "good.kat": "public Value = 10\nValue",
               url + "typo.kat": "public A = 1\npublic B = 2\npublic C = (1, 2\nA",
               url + "reserved.kat": "public load = 5\nA",
               url + "warn.kat": "F(x) = 1\nF(0) = 2\npublic Value = F(0)\nValue",
               url + "bad.kat": "F() = missing\npublic Value = 10\nValue",
               url + "chain.kat": "public Inner = " + load + "\nInner"}
    cfg = {"modules": modules}
    yield "module-ready", f"M = {load}\nM.Value", cfg
    yield "module-repeat", f"M = {load}\nN = {load}\nM.Value + N.Value", cfg
    yield "module-chain", f"M = {load.replace('good', 'chain')}\nM.Inner.Value", cfg
    yield "module-warning", f"M = {load.replace('good', 'warn')}\nM.Value", cfg
    yield "module-body", f"M = {load.replace('good', 'bad')}\nM.Value", cfg
    yield "module-skipped", f"F(x) = 1\nF(0) = 2\nload = 1\nM = {load}\nM", dict(cfg, limit=1)
    yield "module-truncated", f"F(x) = 1\nF(0) = 2\nF(1) = 3\nM = {load}\nM.Value + Probe()", dict(
        cfg, limit=1, probeHost=True)
    for earlier in ("absent", "typo"):
        yield f"module-sibling-{earlier}", f"M = {load.replace('good', earlier)}\nN = {load}\nN.Value", cfg
    for target in ("good", "typo", "reserved"):
        branch = "F(0) = 42\nF(n) = {\n  M = " + load.replace("good", target) + "\n  M.Value + n\n}\n"
        yield f"defer/{target}", branch + "F(0) + Probe()", dict(cfg, probeHost=True)
    yield "fixed", f"H(0) = 42\nH(n) = {{\n    Tmp = {load}\n    Tmp + Missing\n}}\nH(0)", cfg
    yield "wait", f"H(0) = 42\nH(n) = {{\n    open '{url}good.kat'\n    n + Missing\n}}\nH(0)", cfg
    yield "module-hygiene", f"Value = 13\nM = {load}\nM.Value", cfg
    rng = random.Random(0x4B415434)
    for i in range(16):
        a, b, x, y = [f"Name{j}" for j in rng.sample(range(9000), 4)]
        left = f"{a}({x}) = {x}"
        right = f"{b} = {a} + {y}"
        for tag, rows in [("direct", [left, right]), ("reverse", [right, left]),
                          ("shadow", [left, f"{b}({a}) = {a} + {a}"])]:
            yield f"scope/{i}/{tag}", "\n".join(rows + ["0"]), {}


def assemble(inputs, path):
    groups = list(portable())
    if len(groups) != 3091:
        raise ValueError(len(groups))
    groups.extend(decisions(inputs))
    extras = list(additions({k: s for k, s, _ in groups}))
    groups.extend(("additional/" + k, s, cfg) for k, s, cfg in extras)
    if len({k for k, _, _ in groups}) != len(groups):
        raise ValueError("duplicate observation key")
    with path.open("xb") as out:
        for key, source, options in groups:
            row = dict(id=key, source=source, sha256=digest(source), **options)
            out.write((json.dumps(row, separators=(",", ":")) + "\n").encode())
    print(len(groups), "programs", len(extras), "additions", hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    assemble(*map(Path, sys.argv[1:]))

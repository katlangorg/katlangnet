"""Instruments a SCRATCH copy of the test project for the owner establishment replay.

    python -I instrument.py <experiment-dir> <scratch-root>

Copies the replay's C# sources (and the receiver-head replay's Sources.cs) into the scratch KatLang.Tests project and
makes DetachedExportedEvaluationTests record every program it runs (OwnerEstablishmentCapture.Capture) together with
the source its helpers built it from (OwnerEstablishmentCapture.Source). Each edit must apply exactly once; nothing in
the repository is touched.
"""
import io
import os
import shutil
import sys

experiment, scratch = sys.argv[1], sys.argv[2]
tests = os.path.join(scratch, "dotnet", "tests", "KatLang.Tests")
target = os.path.join(tests, "OwnerEstablishment")
os.makedirs(target, exist_ok=True)
for name in ("OwnerEstablishmentProbe.cs", "Witnesses.cs"):
    shutil.copyfile(os.path.join(experiment, name), os.path.join(target, name))
shutil.copyfile(os.path.join(experiment, "..", "receiver-head", "Sources.cs"), os.path.join(target, "ReceiverHeadSources.cs"))

path = os.path.join(tests, "DetachedExportedEvaluationTests.cs")
text = io.open(path, encoding="utf-8", newline="").read()
newline = "\r\n" if "\r\n" in text else "\n"

edits = [
    ("bool expectCacheAccess = true)\n        => route switch",
     "bool expectCacheAccess = true)\n        => OwnerEstablishmentCapture.Pass(program, route) switch"),
    ("RunCountingPublications(Expr program, Route route)\n    {\n",
     "RunCountingPublications(Expr program, Route route)\n    {\n        OwnerEstablishmentCapture.Capture(program);\n"),
    ("        foreach (var path in paths)\n            root = Export(root, path.Split('.'), 0);\n        return new Expr.AlgorithmExpr(root);",
     "        foreach (var path in paths)\n            root = Export(root, path.Split('.'), 0);\n"
     "        return OwnerEstablishmentCapture.Source(new Expr.AlgorithmExpr(root), source, \"MisExposed(\" + string.Join(\", \", paths) + \")\");"),
    ("    private static Expr Parsed(string source) => new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);",
     "    private static Expr Parsed(string source) => OwnerEstablishmentCapture.Source(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root), source, \"Parsed\");"),
    ("    private static Expr HostParsed(string source) => new Expr.AlgorithmExpr(HostTree(source));",
     "    private static Expr HostParsed(string source) => OwnerEstablishmentCapture.Source(new Expr.AlgorithmExpr(HostTree(source)), source, \"HostParsed\");"),
    ("            Assert.Equal(exposure, property!.Exposure);\n        }\n\n        return new Expr.AlgorithmExpr(root);",
     "            Assert.Equal(exposure, property!.Exposure);\n        }\n\n"
     "        return OwnerEstablishmentCapture.Source(new Expr.AlgorithmExpr(root), source, \"Classified(\" + exposure + \": \" + string.Join(\", \", paths) + \")\");"),
]
for old, new in edits:
    old, new = old.replace("\n", newline), new.replace("\n", newline)
    count = text.count(old)
    if count != 1:
        sys.exit(f"instrument.py: expected one occurrence, found {count}: {old[:80]!r}")
    text = text.replace(old, new)
io.open(path, "w", encoding="utf-8", newline="").write(text)
print(f"instrumented {path} ({len(edits)} edits); copied the replay sources to {target}")

"""The owner establishment replay's Lean side and summary.

    python -I replay.py lean <out-dir> <repo-lean-dir> [--chunk N]
    python -I replay.py summarize <out-dir>

`lean` reads <out-dir>/witnesses.jsonl (written by the C# side), writes Lean drivers <out-dir>/lean/chunk-NNN.lean that
run every recorded program through today's evaluator (`runCountedM`) and the model under both statements of clause 6(c)
(`modelRunCountedWithState .literal` and `.requiredOwners`), runs them with `lake env lean` from the repository's `lean`
directory (one process per chunk), and writes <out-dir>/lean.tsv.
`summarize` joins the two sides into <out-dir>/table.md (every witness) and <out-dir>/summary.md (counts and every
difference), classifying each model outcome against today's Lean outcome.
"""
import json
import os
import subprocess
import sys

PRELUDE = """import CoreTests.HostParentDifferential
import KatLangArityLaws.OwnerEstablishmentModel
open KatLang HostParentDifferential KatLang.OwnerEstablishmentModel
set_option maxRecDepth 8192

def oePayload : Option SharedErrorPayload → String
  | some p => s!"{p.kind}[{String.intercalate "," p.names}]"
  | none => "-"

def oeOutcome : Except Error CountedResult → String
  | .ok (r, n) => s!"ok raw={neutral r} n={n}\\t-"
  | .error e => s!"err {errCategory e}\\t{oePayload (sharedError e)}"

def oeSetupError : Error → Bool
  | .withContext _ inner => oeSetupError inner
  | .illegalInEval msg => msg.startsWith "owner-establishment model:"
  | _ => false

def oeRetention (r : Retention) : String :=
  s!"act={r.activations} entries={r.entries} owners={r.entryOwners} cells={r.aliasCells} props={r.propertyEntries} r1={r.r1Records} r1items={r.r1Reads}"

-- Internal observation: each attempt uses the same admitted root and threads its failure state to the next reader.
def oeRetry (policy : Option Policy) (program : ProgramCase) : String := Id.run do
  let action := withAdmittedProgram program.expr fun e => do
    let .algorithmExpr root := e | throw (.illegalInEval "retry expects an algorithm")
    let base : EvalCtx := { callStack := [preludeAlg] }
    let ctx := if policy.isSome then marked base else base
    let caller ← enterAlgorithmBody (wireToCaller ctx root) ctx []
    let mut attempts := []
    for row in root.output do
      let outcome ← evalAttempt (match policy with
        | some p => modelOp p (.evalCounted row caller [])
        | none => evalCounted row caller [])
      let category := match outcome with
        | .ok _ => "value"
        | .error e => errCategory e
      attempts := attempts ++ [s!"{category}@{(← get).tickCounter}"]
    pure (String.intercalate "," attempts)
  let (outcome, _) := action.runState (if policy.isSome then initialState else EvalState.empty)
  return outcome.toOption.getD "retry driver failed"

def oeReport (id : String) (c : ProgramCase) : IO Unit := do
  let (lo, ls) := (runCountedM c.expr c.rootRows).runState EvalState.empty
  IO.println s!"OE\\t{id}\\tlive\\t{oeOutcome lo}\\t{ls.tickCounter}\\t{oeRetention (liveRetention ls)}"
  let (mo, ms) := modelRunCountedWithState .literal c.expr c.rootRows
  if let .error e := mo then
    if oeSetupError e then throw (IO.userError s!"{id}: {repr e}")
  IO.println s!"OE\\t{id}\\tc2\\t{oeOutcome mo}\\t{ms.tickCounter}\\t{oeRetention (modelRetention ms)}"
  let (ro, rs) := modelRunCountedWithState .requiredOwners c.expr c.rootRows
  if let .error e := ro then
    if oeSetupError e then throw (IO.userError s!"{id}: {repr e}")
  IO.println s!"OE\\t{id}\\tc2r\\t{oeOutcome ro}\\t{rs.tickCounter}\\t{oeRetention (modelRetention rs)}"
"""


def load(out):
    with open(os.path.join(out, "witnesses.jsonl"), encoding="utf-8") as handle:
        records = [json.loads(line) for line in handle if line.strip()]
    ids = {r["id"] for r in records}
    if not records or len(ids) != len(records):
        raise ValueError("Missing or repeated witness IDs")
    for r in records:
        if r.get("leanError") or not (r.get("lean") or r.get("leanName")) or not r["csharp"].startswith(("ok ", "err ")):
            raise ValueError(f"{r['id']}: incomplete observation: {r['csharp']} {r.get('leanError')}")
    return sorted(records, key=lambda r: (r["group"], r["id"]))


def lean_string(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def host_limited(record):
    """A run C# stops at a host limit (RUN-03) has no Lean counterpart: Lean has no such limit and would not stop."""
    return (record["id"].startswith("R1_AKnownDependentCell_IsRefusedBeforeItsChannelRuns#")
            and record["csharp"] == "err collectionSizeLimitExceeded" and "999999999" in (record["source"] or ""))


def program_lines(index, record):
    if host_limited(record):
        return []
    if record.get("leanName"):
        name = record["leanName"]
        lines = []
    elif record.get("lean"):
        name = f"oeW{index}"
        lines = [f"def {name} : Expr := {record['lean']}"]
    else:
        return []
    reference = f"(withRootRows {name} {record['rootRows']})" if record.get("rootRows") else name
    lines.append(f"#eval oeReport {lean_string(record['id'])} {reference}")
    if record["group"] == "RETRY":
        expected = "div0@1,div0@1" if record["id"].startswith("RetryAlias") else "div0@1,div0@2"
        if record.get("retry") != expected:
            raise ValueError(f"{record['id']}: C# retry yielded {record.get('retry')}, expected {expected}")
        for policy in ("none", "(some .literal)", "(some .requiredOwners)"):
            lines.append(f"#guard oeRetry {policy} {reference} == {lean_string(expected)}")
    return lines


def lean_phase(out, lean_dir, chunk):
    if chunk < 1:
        raise ValueError("Chunk must be positive")
    records = load(out)
    drivers = os.path.join(out, "lean")
    os.makedirs(drivers, exist_ok=True)
    runnable = [(i, r) for i, r in enumerate(records) if not host_limited(r)]
    results = []
    for start in range(0, len(runnable), chunk):
        part = runnable[start:start + chunk]
        path = os.path.join(drivers, f"chunk-{start // chunk:03d}.lean")
        with open(path, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(PRELUDE + "\n")
            for i, r in part:
                handle.write("\n".join(program_lines(i, r)) + "\n")
        log = path + ".log"
        with open(log, "wb") as handle:
            done = subprocess.run(["lake", "env", "lean", path], cwd=lean_dir, stdout=handle, stderr=subprocess.STDOUT)
        if done.returncode:
            raise RuntimeError(f"{path}: Lean exited {done.returncode}; see {log}")
        with open(log, encoding="utf-8") as handle:
            lines = [line.rstrip("\n") for line in handle if line.startswith("OE\t")]
        expected = [(r["id"], kind) for _, r in part for kind in ("live", "c2", "c2r")]
        actual = [tuple(line.split("\t")[1:3]) for line in lines]
        if actual != expected:
            raise ValueError(f"{path}: missing, reordered or duplicate observations; see {log}")
        print(f"{os.path.basename(path)}: {len(part)} programs", flush=True)
        results.extend(lines)
    with open(os.path.join(out, "lean.tsv"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write("\n".join(results) + "\n")
    print(f"{len(results)} Lean observations across {len(runnable)} programs", flush=True)


def outcome_of(neutral, payload):
    if neutral.startswith("ok "):
        return neutral
    return f"{neutral} {payload}" if payload and payload != "-" else neutral


def kind_of(outcome):
    return "value" if outcome.startswith("ok ") else ("refusal" if outcome.startswith("err ") else "other")


def classify(live, model):
    if "unavailable" in (live, model):
        return "unavailable"
    if live == model:
        return "same"
    a, b = kind_of(live), kind_of(model)
    if a == "refusal" and b == "value":
        return "refusal→value"
    if a == "value" and b == "refusal":
        return "value→refusal"
    if a == "refusal" and b == "refusal":
        return "refusal→other refusal"
    if a == "value" and b == "value":
        return "value change"
    return "unavailable"


def summarize_phase(out):
    records = load(out)
    lean = {}
    with open(os.path.join(out, "lean.tsv"), encoding="utf-8") as handle:
        for line in handle:
            parts = line.rstrip("\n").split("\t")
            if len(parts) != 7 or parts[0] != "OE":
                raise ValueError(f"Malformed Lean observation: {line[:100]}")
            _, wid, kind, neutral, payload, ticks, retention = parts
            if (wid, kind) in lean:
                raise ValueError(f"Duplicate observation: {wid} {kind}")
            if kind in ("c2", "c2r") and not retention.endswith(" r1=0 r1items=0"):
                raise ValueError(f"Retained legacy record or scratch reads: {wid} {kind} {retention}")
            lean[(wid, kind)] = (outcome_of(neutral, payload), ticks, retention)
    expected = {(r["id"], kind) for r in records if not host_limited(r) for kind in ("live", "c2", "c2r")}
    if set(lean) != expected:
        raise ValueError("The observations in lean.tsv do not match the witness inventory")
    rows, counts, differences = [], {}, []
    for r in records:
        csharp = outcome_of(r["csharp"], r["payload"])
        live = lean.get((r["id"], "live"), ("unavailable", "-", "-"))
        c2 = lean.get((r["id"], "c2"), ("unavailable", "-", "-"))
        c2r = lean.get((r["id"], "c2r"), ("unavailable", "-", "-"))
        agree = "yes" if csharp == live[0] and str(r.get("ticks")) == live[1] else ("outcome" if csharp == live[0] else "no")
        if host_limited(r):
            agree = "host limit (not run in Lean)"
        k1 = classify(live[0], c2[0])
        k2 = classify(live[0], c2r[0])
        # A disagreement is a result to record. The original brief requires both measured baselines.
        if not host_limited(r) and agree != "yes":
            print(f"Baseline difference {r['id']}: {csharp}@{r.get('ticks')} / {live[:2]}")
        if live[1] != c2[1] and k1 == "same":
            k1 = "ticks " + live[1] + "→" + c2[1]
        if live[1] != c2r[1] and k2 == "same":
            k2 = "ticks " + live[1] + "→" + c2r[1]
        counts[(r["group"], k1, k2)] = counts.get((r["group"], k1, k2), 0) + 1
        note = r.get("note", "")
        if r.get("retry"):
            note += " (caught attempts in order, all engines: " + r["retry"] + ")"
        row = (r["group"], r["id"], note, csharp, str(r.get("ticks")), live[0], live[1], c2[0], c2[1], c2r[0], c2r[1], agree, k1, k2,
               live[2], c2[2])
        rows.append(row)
        if k1 != "same" or k2 != "same" or agree not in ("yes",):
            differences.append((row, r.get("source")))

    def cell(text):
        return str(text).replace("|", "\\|").replace("\n", " ")

    header = ("| Group | Id | Note | C# today | C# ticks | Lean today | ticks | Model c2 | ticks | Model c2+req | ticks | C#=Lean | c2 vs today | c2+req vs today |\n"
              "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |\n")
    with open(os.path.join(out, "table.md"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write(header)
        for row in rows:
            handle.write("| " + " | ".join(cell(x) for x in row[:14]) + " |\n")
    with open(os.path.join(out, "summary.md"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write(f"{len(rows)} witnesses.\n\n| Group | c2 vs today | c2+req vs today | Witnesses |\n| --- | --- | --- | --- |\n")
        for (group, k1, k2), n in sorted(counts.items()):
            handle.write(f"| {group} | {k1} | {k2} | {n} |\n")
        handle.write("\n## Every witness that differs or disagrees\n\n")
        for row, source in differences:
            handle.write(f"### {row[1]} ({row[0]}) — {cell(row[2])}\n\n")
            handle.write(f"- C# today: `{row[3]}` ticks {row[4]}\n- Lean today: `{row[5]}` ticks {row[6]} ({row[14]})\n"
                         f"- Model c2: `{row[7]}` ticks {row[8]} ({row[15]})\n- Model c2+req: `{row[9]}` ticks {row[10]}\n"
                         f"- C#=Lean: {row[11]}; c2: {row[12]}; c2+req: {row[13]}\n\n")
            if source:
                handle.write("```katlang\n" + source.rstrip("\n") + "\n```\n\n")
    print(f"wrote table.md and summary.md: {len(rows)} witnesses, {len(differences)} listed", flush=True)


def main():
    if len(sys.argv) >= 4 and sys.argv[1] == "lean":
        chunk = 25
        args = sys.argv[4:]
        if "--chunk" in args:
            chunk = int(args[args.index("--chunk") + 1])
        lean_phase(sys.argv[2], sys.argv[3], chunk)
    elif len(sys.argv) == 3 and sys.argv[1] == "summarize":
        summarize_phase(sys.argv[2])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()

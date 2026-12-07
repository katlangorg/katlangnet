using System.Text;
using KatLang;
using KatLang.Tests;

if (args.Length != 1)
{
    Console.Error.WriteLine("Usage: Replay <experiment-output-directory>");
    return 2;
}

var output = Directory.CreateDirectory(args[0]);
var lean = new StringBuilder("""
    import CoreTests.HostParentDifferential
    import CoreTests.ExposureJudgment
    open KatLang HostParentDifferential ExposureJudgmentGuards
    set_option maxRecDepth 8192

    def records (c : ProgramCase) : String :=
      let (_, s) := (runResultM c.expr c.rootRows).runState EvalState.empty
      String.intercalate "; " (s.cellInputs.records.reverse.map fun (a, r) =>
        s!"{a}: reads={r.reads} readers={r.readers} forwards={r.forwards}")

    def reportCase (id : String) (c : ProgramCase) : String :=
      let outcome := obs c
      let payload := if outcome.startsWith "err " then s!" {repr (errorObs c)}" else ""
      s!"{id} Lean {outcome}{payload} P={cacheEntries c "P"} Q={cacheEntries c "Q"} total={cacheTotal c}"
    """);
lean.AppendLine();

// Use the corpus's own modified tree only for the historical negative calibration.
var forced = HostParentDifferentialCorpus.AllCases().Single(c => c.Id == "HP-25a");
Observe("Forced", forced);
RunSource("Original", Read("original.kat"));
foreach (var (id, source) in Sources.Variants(Read("witness.kat")))
    RunSource(id, source);

lean.AppendLine("""
    example : treeForced = hp_25a := rfl
    example : treeOriginal = hp_25i := rfl
    #guard obs runW == "err localOnlyProperty"
    #guard errorObs runW == .matched (some { kind := "localOnlyProperty", names := ["Mk", "captured"] })
    #guard cacheEntries runW "P" == some 1 && cacheEntries runW "Q" == some 0
    #guard obs runWC1 == obs runW && errorObs runWC1 == errorObs runW
    #guard obs runWC2 == "ok raw=S[7, L[6], L[6], 1, 6] n=5"
    #guard cacheEntries runWC2 "P" == some 1 && cacheEntries runWC2 "Q" == some 0
    #guard obs runWC4 == "err localOnlyProperty"
    #guard errorObs runWC4 == .matched (some { kind := "localOnlyProperty", names := ["A", "exported", "namedAliasReuse"] })
    #guard cacheTotal runWC4 == some 0
    #eval match runResult treeW with | .error e => reprStr e | .ok _ => "success"
    #eval repr (memberExposures treeOriginal)
    #eval repr (memberExposures treeW)
    """);
File.WriteAllText(Path.Combine(output.FullName, "Replay.lean"), lean.ToString());
return 0;

static string Read(string name) =>
    File.ReadAllText(Path.Combine(AppContext.BaseDirectory, name)).ReplaceLineEndings("\n");

void RunSource(string id, string source)
{
    var root = SourceProvenance.ParseValid(source).Root;
    var program = new Expr.AlgorithmExpr(root);
    var run = KatLangEngine.Run(source);
    var result = run switch
    {
        RunResult.Success ok => SemanticExplorerHarness.Neutral(ok.Value),
        RunResult.EvalFailure failure => string.Join(" | ", failure.Errors.Select(e => e.Message)),
        _ => throw new InvalidOperationException($"{id}: unexpected engine result {run}")
    };
    Console.WriteLine($"{id} KatLangEngine.Run: {result}");
    File.WriteAllText(Path.Combine(output.FullName, id + ".kat"), source);
    Observe(id, new HostParentCase("HP-25-" + id, "source replay", program, ["P", "Q"]));
}

void Observe(string id, HostParentCase c)
{
    var result = HostParentDifferentialHarness.Observe(c);
    string names = result.ErrorPayload is { } e ? string.Join(",", e.Names) : "";
    Console.WriteLine($"{id} C# {result.Neutral} [{names}] P={result.Published("P")} " +
        $"Q={result.Published("Q")} total={result.PublishedTotal}");
    if (result.OpenConsumptions is { PlainRouteEntries.Count: > 0 } open)
        Console.WriteLine($"{id} C# plain route heads: {string.Join("; ", open.PlainRouteEntries)}");

    var tree = "tree" + id;
    var run = "run" + id;
    var root = ((Expr.AlgorithmExpr)c.Program).Algorithm;
    lean.AppendLine($"def {tree} : Expr := {LeanAstEncoder.EncodeExpr(c.Program)}");
    lean.AppendLine($"def {run} : ProgramCase := " +
        LeanAstEncoder.RunReference(tree, LeanAstEncoder.EncodeRootRowInputs(root)));
    lean.AppendLine($"#eval reportCase \"{id}\" {run}");
    lean.AppendLine($"#eval (\"{id}\", openPlanRouteStates {run}, records {run})");
    lean.AppendLine($"#guard exposureAgrees {tree} csharpPrelude == {(id == "Forced" ? "false" : "true")}");
}

// Supply-visit study (8 December 2026; docs/design/experiments/alias-scope-identity/supply-visit/README.md). reproduce.sh
// copies this file into a scratch export of dotnet/tests/KatLang.Tests, beside SupplyVisitProbe.cs and the patch.pl
// hooks in the production copy. It is never built in the repository. Probe() runs the six single-visit row-alias cases,
// the two wrapped-both controls, two counterfactual families and four positive controls on the five routes of
// HostParentDifferentialHarness.Observe, in production and with the supply-time classification skipped (the Lean-like
// mutant), asserts the expected decisions and writes trace.txt, summary.tsv and the Lean driver. Family() compares the
// two modes on every non-recovering case of the consulted-level family and writes family.tsv. Output: SUPPLY_VISIT_OUT.
using System.Globalization;
using System.Text;
using System.Text.RegularExpressions;
using KatLang.Evaluation;
using KatLang.ParserFuzz;
using Xunit;

namespace KatLang.Tests;

public sealed class SupplyVisitProbeTests
{
    private static readonly string[] SixIds =
    [
        "clr/root-level/alias-outside-argument/row-alias",
        "clr/wrapped-level/alias-inside-member/row-alias",
        "clr/wrapped-outer/name-list/row-alias",
        "clr/wrapped-outer/alias-inside-member/row-alias",
        "clr/wrapped-outer/alias-outside-argument/row-alias",
        "clr/wrapped-outer/qualified-argument/row-alias",
    ];

    private static readonly string[] ControlIds =
    [
        "clr/wrapped-both/name-list/row-alias",
        "clr/wrapped-both/qualified-argument/row-alias",
    ];

    // A runtime-target alias (its row is its owner's parameter) that nothing reads.
    private const string UnrelatedRuntimeAlias = "W(w) = {\n  V = w\n  V\n}\n";

    private enum Expect
    {
        // The run gate is open and the supply of `A.D` classifies it: one first visit of `A = L`, inside the
        // classification, on every route; nothing else visits.
        ClassificationVisit,
        // The run gate is closed: nothing is classified and nothing visits.
        GateClosed,
        // `Apply(f) = f` demands the argument: the classification visit, then the demand's own structure visit.
        ClassificationThenDemand,
        // A plain alias call: one invocation-chase visit, no classification.
        InvocationOnly,
    }

    private static IEnumerable<(string Id, string Source, Expect Expect)> Programs()
    {
        var all = ConsultedLevelReentryFamily.Cases.Where(static c => !c.Recovering).ToDictionary(static c => c.Id, static c => c.Source);
        foreach (var id in SixIds)
            yield return (id, all[id], Expect.ClassificationVisit);
        foreach (var id in ControlIds)
            yield return (id, all[id], Expect.GateClosed);
        // Counterfactual 1: each control with the unrelated runtime-target alias declared first.
        foreach (var id in ControlIds)
            yield return ("cf-runtime-alias/" + id, UnrelatedRuntimeAlias + all[id], Expect.ClassificationVisit);
        // Counterfactual 2: each of the six with U's row `z` or `m` changed to `z + 0` or `m + 0` (U is then no alias).
        foreach (var id in SixIds)
        {
            var source = all[id];
            var changed = Regex.Replace(source, "public C = 1\n( +)([zm]) }", "public C = 1\n$1$2 + 0 }");
            Assert.NotEqual(source, changed);
            yield return ("cf-no-runtime-alias/" + id, changed, Expect.GateClosed);
        }
        // Positive controls for both traces: the argument demanded, and a plain alias call (with and without the gate).
        foreach (var id in SixIds.Take(2))
        {
            var source = all[id];
            var demanded = source.Replace("Apply(f) = 0\n", "Apply(f) = f\n", StringComparison.Ordinal);
            Assert.NotEqual(source, demanded);
            yield return ("cf-demanded/" + id, demanded, Expect.ClassificationThenDemand);
        }
        yield return ("control/alias-call", "L(z) = z + 1\nA = L\nA(2)", Expect.InvocationOnly);
        yield return ("control/alias-call-with-runtime-alias", UnrelatedRuntimeAlias + "L(z) = z + 1\nA = L\nA(2)", Expect.InvocationOnly);
    }

    // Budget: the alias-chase visit counter (test observation only) and the run gate; Effects: everything else compared.
    private sealed record RouteObservation(
        string Route, string Outcome, string Counters, string Budget, string Effects = "-", string Publications = "-");

    private const string ClassificationVisitText = "root=SupplyClassification follow=False project=False alias=ref->L first=True";

    [Fact]
    public void Probe()
    {
        var output = Environment.GetEnvironmentVariable("SUPPLY_VISIT_OUT") ?? throw new InvalidOperationException("Set SUPPLY_VISIT_OUT.");
        Directory.CreateDirectory(output);
        var trace = new StringBuilder();
        var summary = new StringBuilder("case\tmode\troute\toutcome\tcounters\tbudget\teffects\tpublications\n");
        var lean = new StringBuilder();
        var leanEntries = new List<string>();
        var index = 0;
        var differences = new List<string>();

        foreach (var (id, source, expect) in Programs())
        {
            trace.Append(CultureInfo.InvariantCulture, $"===== {id} (expect {expect})\n{source}\n");
            var root = SourceProvenance.ParseValid(source).Root;
            var program = new Expr.AlgorithmExpr(root);

            var byMode = new Dictionary<bool, List<RouteObservation>>();
            foreach (var skip in new[] { false, true })
            {
                var mode = skip ? "skip-classification" : "production";
                SupplyVisitProbe.SkipClassification = skip;
                SupplyVisitProbe.Enabled = true;
                SupplyVisitProbe.Drain();
                List<RouteObservation> observations;
                try { observations = Observe(id, program); }
                finally
                {
                    SupplyVisitProbe.Enabled = false;
                    SupplyVisitProbe.SkipClassification = false;
                }
                var events = SupplyVisitProbe.Drain();
                byMode[skip] = observations;
                trace.Append(CultureInfo.InvariantCulture, $"--- mode {mode}\n");
                foreach (var observation in observations)
                {
                    CheckOutcome(expect, observation);
                    trace.Append(CultureInfo.InvariantCulture, $"  route {observation.Route}: {observation.Outcome} {observation.Publications}\n    {observation.Counters}\n    {observation.Budget}\n    {observation.Effects}\n");
                    summary.Append(CultureInfo.InvariantCulture, $"{id}\t{mode}\t{observation.Route}\t{observation.Outcome}\t{observation.Counters}\t{observation.Budget}\t{observation.Effects}\t{observation.Publications}\n");
                }
                var runs = events.GroupBy(static e => e.Run).OrderBy(static g => g.Key).ToList();
                Assert.True(runs.Count == 5, $"{id} {mode}: {runs.Count} runs recorded");
                // Per run (the five routes in order: plain, counted, generic, optimized, async): its decisions.
                foreach (var run in runs)
                {
                    trace.Append(CultureInfo.InvariantCulture,
                        $"    run {run.Key}: visits={run.Count(static e => e.Kind == "VISIT")} classificationVisits={run.Count(static e => e.Kind == "VISIT" && e.InClassification)} " +
                        $"classifications=[{string.Join(",", run.Where(static e => e.Kind == "CLASSIFY").Select(static e => e.Text))}] " +
                        $"classificationCheckpoints={run.Count(static e => e.Kind == "CHECKPOINT")} routes={run.Count(static e => e.Kind == "ROUTE")} " +
                        $"openRoutes={run.Count(static e => e.Kind == "OPEN-ROUTE")} settledRoutes={run.Count(static e => e.Kind == "SETTLED-ROUTE")} " +
                        $"memo={run.Count(static e => e.Kind == "MEMO")} aliasCellAccesses={run.Count(static e => e.Kind == "ALIAS-CELL")} " +
                        $"demandsOfA=[{string.Join(",", run.Where(static e => e.Kind == "DEMAND-A.D").Select(static e => e.Text))}] " +
                        $"supplyOfA=[{string.Join(",", run.Where(static e => e.Kind == "SUPPLY" && e.Text.Contains("expr=A.", StringComparison.Ordinal)).Select(static e => e.Text))}] " +
                        $"preflight=[{string.Join(",", run.Where(static e => e.Kind == "PREFLIGHT").Select(static e => e.Text))}]\n");
                    Check(id, mode, expect, skip, run.ToList());
                }
                // The distinct call paths of the visits, with the runs that took each, and of each classification.
                foreach (var path in events.Where(static e => e.Kind is "VISIT").GroupBy(static e => (e.Text, e.Stack)))
                    trace.Append(CultureInfo.InvariantCulture, $"    [VISIT {path.Key.Text}] runs {string.Join(",", path.Select(static e => e.Run))}:\n      {path.Key.Stack}\n");
            }

            // What the classification changes: production versus the Lean-like mutant, route by route.
            var production = byMode[false];
            var mutant = byMode[true];
            for (var route = 0; route < production.Count; route++)
            {
                Assert.True(production[route].Outcome == mutant[route].Outcome, $"{id} {production[route].Route}: outcome differs");
                Assert.True(production[route].Publications == mutant[route].Publications, $"{id} {production[route].Route}: publications differ");
                Assert.True(production[route].Effects == mutant[route].Effects, $"{id} {production[route].Route}: effects differ");
                if (production[route].Budget != mutant[route].Budget)
                    differences.Add($"{id}\t{production[route].Route}\t{production[route].Budget}\t{mutant[route].Budget}");
            }

            var name = $"c{index++}";
            lean.Append(CultureInfo.InvariantCulture, $"def {name} : Expr :=\n  {LeanAstEncoder.EncodeProgram(root)}\n\n");
            var rootRows = LeanAstEncoder.EncodeRootRowInputs(root);
            leanEntries.Add(string.IsNullOrEmpty(rootRows)
                ? $"({LeanAstEncoder.QuoteString(id)}, ({{ expr := {name} }} : ProgramCase))"
                : $"({LeanAstEncoder.QuoteString(id)}, withRootRows {name} {rootRows})");
        }

        trace.Append("===== production versus skip-classification: outcomes and effects agree on every route (asserted); the visit counter differs\n");
        foreach (var difference in differences)
            trace.Append(difference).Append('\n');

        File.WriteAllText(Path.Combine(output, "trace.txt"), trace.ToString().ReplaceLineEndings("\n"));
        File.WriteAllText(Path.Combine(output, "summary.tsv"), summary.ToString().ReplaceLineEndings("\n"));
        File.WriteAllText(Path.Combine(output, "SupplyVisitDriver.lean"), Driver(lean.ToString(), leanEntries).ReplaceLineEndings("\n"));
    }

    private static void CheckOutcome(Expect expect, RouteObservation observation)
    {
        var outcome = expect switch
        {
            Expect.ClassificationThenDemand => "err LocalOnlyProperty",
            Expect.InvocationOnly => "ok 3",
            _ => "ok 0",
        };
        if (observation.Route != "plain" && expect != Expect.ClassificationThenDemand)
            outcome += " n=1";
        Assert.Equal(outcome, observation.Outcome);

        if (expect is Expect.ClassificationVisit or Expect.GateClosed)
        {
            var publications = observation.Route switch
            {
                "generic" => "pub=[X:1] order=[X]",
                "optimized" => "order=[X]",
                "async" => "publishedTotal=1",
                _ => "-",
            };
            Assert.Equal(publications, observation.Publications);
        }
    }

    // The expected decisions of one run.
    private static void Check(string id, string mode, Expect expect, bool skip, List<SupplyVisitProbe.Event> run)
    {
        var where = $"{id} {mode} run {run[0].Run}";
        var visits = run.Where(static e => e.Kind == "VISIT").ToList();
        var classifications = run.Where(static e => e.Kind == "CLASSIFY").ToList();
        var preflight = Assert.Single(run, static e => e.Kind == "PREFLIGHT");
        Assert.DoesNotContain(run, static e => e.Kind is "CHECKPOINT" or "ROUTE" or "OPEN-ROUTE" or "SETTLED-ROUTE");
        if (expect is Expect.ClassificationVisit or Expect.GateClosed)
        {
            Assert.DoesNotContain(run, static e => e.Kind is "DEMAND-A.D" or "ALIAS-CELL" or "MEMO");
            var supply = Assert.Single(run, static e => e.Kind == "SUPPLY" && e.Text.StartsWith("expr=A.D ", StringComparison.Ordinal));
            Assert.Equal($"expr=A.D runtimeProjection=False suspension=ExpressionSuspension runMayReach={expect == Expect.ClassificationVisit}", supply.Text);
        }
        switch (expect)
        {
            case Expect.GateClosed:
                Assert.True(preflight.Text.StartsWith("programMayReachRuntimeAlias=False", StringComparison.Ordinal), where);
                Assert.True(classifications.Count == 0 && visits.Count == 0, $"{where}: classified or visited with the gate closed");
                break;
            case Expect.ClassificationVisit:
            case Expect.ClassificationThenDemand:
                Assert.True(preflight.Text.StartsWith("programMayReachRuntimeAlias=True", StringComparison.Ordinal), where);
                var classified = Assert.Single(classifications);
                Assert.Equal(skip ? "expr=A.D result=False skipped=True" : "expr=A.D result=False skipped=False", classified.Text);
                var inClassification = visits.Where(static e => e.InClassification).ToList();
                if (skip)
                    Assert.Empty(inClassification);
                else
                {
                    var visit = Assert.Single(inClassification);
                    Assert.Equal(ClassificationVisitText, visit.Text);
                    Assert.Contains("Evaluator.ChaseAlias <- Evaluator.DotPathReachesRuntimeAlias <- Evaluator.ReferenceReachesRuntimeAliasCore <- Evaluator.ReferenceReachesRuntimeAlias <- Evaluator.SupplyCell <- Evaluator.TrySupplyArgument", visit.Stack);
                }
                var demand = visits.Where(static e => !e.InClassification).ToList();
                if (expect == Expect.ClassificationVisit)
                    Assert.Empty(demand);
                else
                {
                    Assert.Equal("value", Assert.Single(run, static e => e.Kind == "DEMAND-A.D").Text);
                    Assert.Equal("root=Structure follow=False project=True alias=ref->L first=True", Assert.Single(demand).Text);
                }
                Assert.True(run.Count(static e => e.Kind == "MEMO" && e.InClassification) == 0, $"{where}: the classification published a memo");
                break;
            case Expect.InvocationOnly:
                Assert.Empty(classifications);
                Assert.Equal("root=Invocation follow=True project=True alias=ref->L first=True", Assert.Single(visits).Text);
                break;
        }
    }

    // The five routes of HostParentDifferentialHarness.Observe: plain, counted, and the three cache-recording routes,
    // whose published entries are compared too.
    private static List<RouteObservation> Observe(string id, Expr program)
    {
        var observations = new List<RouteObservation>();
        var plain = Evaluator.Run(program);
        observations.Add(new("plain", plain.IsError ? "err " + Kind(plain.Error) : "ok " + SemanticExplorerHarness.Neutral(plain.Value), "-", "-"));
        var counted = Evaluator.RunCounted(program);
        observations.Add(new("counted", Describe(counted), "-", "-"));
        var routes = ZeroArgPublicationObserver.Observe("supply-visit", id, program);
        var publications = string.Join(",", routes.Publications.ByName.OrderBy(static p => p.Key, StringComparer.Ordinal).Select(static p => $"{p.Key}:{p.Value}"));
        observations.Add(new("generic", Describe(routes.Generic),
            SupplyVisitProbe.Of(routes.Budgets.Generic).Describe(), BudgetFacts(routes.Budgets.Generic), Effects(routes.Budgets.Generic),
            "pub=[" + publications + "] order=[" + string.Join(",", routes.GenericOrder) + "]"));
        observations.Add(new("optimized", Describe(routes.Optimized),
            SupplyVisitProbe.Of(routes.Budgets.Optimized).Describe(), BudgetFacts(routes.Budgets.Optimized), Effects(routes.Budgets.Optimized),
            "order=[" + string.Join(",", routes.OptimizedOrder) + "]"));
        observations.Add(new("async", Describe(routes.Asynchronous),
            SupplyVisitProbe.Of(routes.AsynchronousBudget).Describe(), BudgetFacts(routes.AsynchronousBudget), Effects(routes.AsynchronousBudget),
            "publishedTotal=" + routes.Publications.Total));
        return observations;
    }

    private static string Describe(EvalResult<Evaluator.CountedResult> result)
        => result.IsError ? "err " + Kind(result.Error) : $"ok {SemanticExplorerHarness.Neutral(result.Value.Value)} n={result.Value.EmittedCount}";

    private static string Kind(EvalError error)
    {
        while (error is EvalError.WithContext framed)
            error = framed.Inner;
        return error.GetType().Name;
    }

    // The alias-chase visit counter (test observation only) and the run gate.
    private static string BudgetFacts(EvaluationBudget budget)
        => $"mayReach={budget.MayReachRuntimeAliases} chaseVisits={budget.AliasChaseVisits}";

    // Everything else the classification could write or charge: the run-scoped static-end memo and settled route
    // decisions, the resource accounting (steps, expression checkpoints, structural work units), host ticks, async
    // resolution retries and parked resumes, the activation serials minted, and the probe's checkpoint, memo, route,
    // supply and runtime-projection counts.
    private static string Effects(EvaluationBudget budget)
    {
        var c = SupplyVisitProbe.Of(budget);
        return $"aliasTargets={budget.AliasTargets.Count} routeDecisions={budget.AliasRouteDecisions.Count} steps={budget.ConsumedSteps} " +
            $"exprCheckpoints={budget.ConsumedExpressionCheckpoints} structuralUnits={budget.ConsumedStructuralWorkUnits} ticks={budget.TickCount} " +
            $"retries={budget.ResolutionRetries} parkedResumes={budget.ParkedChaseResumes} activationWatermark={budget.ActivationWatermark} " +
            $"continuationChecks={c.ContinuationChecks} tokenChecks={c.TokenChecks} cancellationChecks={c.CancellationChecks} " +
            $"memoPub={c.MemoPublications} routeNav={c.RouteNavigations} settledHits={c.SettledRouteHits} " +
            $"leftOpen={c.RoutesLeftOpen} supplies={c.Supplies} rtSupplies={c.RuntimeProjectionSupplies}";
    }

    // The whole consulted-level family (non-recovering cases), production against the Lean-like mutant: which cases
    // classify a supplied reference at all, with which answers and visits; outcomes and effects must agree.
    [Fact]
    public void Family()
    {
        var output = Environment.GetEnvironmentVariable("SUPPLY_VISIT_OUT") ?? throw new InvalidOperationException("Set SUPPLY_VISIT_OUT.");
        Directory.CreateDirectory(output);
        var table = new StringBuilder("case\tgate\tclassifications\tclassificationsTrue\tclassificationVisits\tvisits\n");
        var visiting = new List<string>();
        foreach (var reentryCase in ConsultedLevelReentryFamily.Cases.Where(static c => !c.Recovering))
        {
            var program = new Expr.AlgorithmExpr(SourceProvenance.ParseValid(reentryCase.Source).Root);
            var byMode = new List<List<RouteObservation>>();
            foreach (var skip in new[] { false, true })
            {
                SupplyVisitProbe.SkipClassification = skip;
                SupplyVisitProbe.Enabled = true;
                SupplyVisitProbe.Drain();
                try { byMode.Add(Observe(reentryCase.Id, program)); }
                finally
                {
                    SupplyVisitProbe.Enabled = false;
                    SupplyVisitProbe.SkipClassification = false;
                    SupplyVisitProbe.Drain();
                }
            }
            for (var route = 0; route < byMode[0].Count; route++)
            {
                Assert.True(byMode[0][route].Outcome == byMode[1][route].Outcome, $"{reentryCase.Id} {byMode[0][route].Route}: outcome differs");
                Assert.True(byMode[0][route].Publications == byMode[1][route].Publications, $"{reentryCase.Id} {byMode[0][route].Route}: publications differ");
                Assert.True(byMode[0][route].Effects == byMode[1][route].Effects, $"{reentryCase.Id} {byMode[0][route].Route}: effects differ");
            }
            // The generic route's counters (the three counted routes agree on the eight cases; see trace.txt).
            var generic = byMode[0][2].Counters;
            string Field(string name) => generic.Split(' ').First(p => p.StartsWith(name + "=", StringComparison.Ordinal))[(name.Length + 1)..];
            if (Field("classVisits") != "0")
                visiting.Add(reentryCase.Id);
            table.Append(CultureInfo.InvariantCulture,
                $"{reentryCase.Id}\t{Field("programMayReach")}\t{Field("classifications")}\t{Field("classTrue")}\t{Field("classVisits")}\t{Field("visits")}\n");
        }
        File.WriteAllText(Path.Combine(output, "family.tsv"), table.ToString().ReplaceLineEndings("\n"));
        Assert.Equal(SixIds.Order(StringComparer.Ordinal), visiting.Order(StringComparer.Ordinal));
    }

    private static string Driver(string definitions, List<string> entries)
    {
        var text = new StringBuilder();
        text.Append("""
            import KatLang

            /-! Generated by SupplyVisitProbeTests (docs/design/experiments/alias-scope-identity/supply-visit). Run with
                `lake env lean --run`. Against the instrumented scratch build (patch-lean.pl) every chase visit, every
                supplied expression cell and every first VALUE demand of one also prints an `SVP` trace to stderr. -/

            set_option maxRecDepth 4096

            namespace SupplyVisitDriver
            open KatLang


            """).Append(LeanObsTemplate.SharedDefinitions).Append("""


            /-- Both public routes of one case, each announced by a RUN trace: the binding cells and supplied cells each
                run leaves, and the shared observation. -/
            def traced (id : String) (c : ProgramCase) : String :=
              let plain := dbgTrace ("SVP\tRUN\t" ++ id ++ "\tplain") fun _ => (runResultM c.expr c.rootRows).runState EvalState.empty
              let counted := dbgTrace ("SVP\tRUN\t" ++ id ++ "\tcounted") fun _ => (runCountedM c.expr c.rootRows).runState EvalState.empty
              let o := match counted.1, plain.1 with
                | .ok (r, n), .ok r2 =>
                    if r == r2 then s!"ok raw={neutral r} n={n}"
                    else s!"internalMismatch counted={neutral r} plain={neutral r2}"
                | .error e1, .error e2 =>
                    if errCategory e1 == errCategory e2 then s!"err {errCategory e1}"
                    else s!"internalMismatch countedErr={errCategory e1} plainErr={errCategory e2}"
                | .ok (r, _), .error e2 => s!"internalMismatch counted=ok:{neutral r} plain=err:{errCategory e2}"
                | .error e1, .ok r2 => s!"internalMismatch counted=err:{errCategory e1} plain=ok:{neutral r2}"
              let names (state : EvalState) := String.intercalate "," (state.zeroArgPropertyCache.map (·.1.propertyName))
              s!"cells={plain.2.aliasCells.length}/{counted.2.aliasCells.length}\tneeds={plain.2.needs.size}/{counted.2.needs.size}\tpub=[{names plain.2}]/[{names counted.2}]\tticks={plain.2.tickCounter}/{counted.2.tickCounter}\t{o}"


            """).Append(definitions);
        text.Append("def cases : List (String × ProgramCase) := [\n  ")
            .Append(string.Join(",\n  ", entries))
            .Append("]\n\nend SupplyVisitDriver\n\n")
            .Append("""
                def main : IO Unit := do
                  for (id, c) in SupplyVisitDriver.cases do
                    IO.println s!"{id}\t{SupplyVisitDriver.traced id c}"

                """);
        return text.ToString();
    }
}

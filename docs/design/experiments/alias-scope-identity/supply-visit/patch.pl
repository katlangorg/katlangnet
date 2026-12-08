#!/usr/bin/perl
# Supply-visit study (8 December 2026, README.md here). Instruments the C# sources of a scratch export made by
# reproduce.sh (argument: the export root), never the repository. Every anchor must occur exactly once. The hooks
# call SupplyVisitProbe (copied beside them): AliasChaseMachine.Visit, both static-end memo publications, the route
# decision and its open-route exit, the supply-time classification (renamed ...Core behind a wrapper that can also
# skip it), the cell SupplyCell forms, the budget's continuation and cancellation checkpoints, and the run gate.
use strict;
use warnings;

my $root = shift or die "usage: patch.pl <export root>";

sub slurp { my ($p) = @_; open my $f, '<:raw', $p or die "$p: $!"; local $/; my $t = <$f>; close $f; return $t; }
sub spit { my ($p, $t) = @_; open my $f, '>:raw', $p or die "$p: $!"; print $f $t; close $f; }
sub rep {
    my ($tref, $old, $new, $what) = @_;
    my $count = () = $$tref =~ /\Q$old\E/g;
    die "$what: expected 1 match, found $count\n" unless $count == 1;
    my $i = index($$tref, $old);
    substr($$tref, $i, length($old)) = $new;
}

# --- Evaluator.Aliases.cs ------------------------------------------------------------------------------------------
my $ap = "$root/dotnet/src/KatLang/Evaluator.Aliases.cs";
my $a = slurp($ap);
rep(\$a, q<            if (!frame.Visited!.Add(visit))
                return false;
            frame.Ctx.Budget.NoteAliasChaseVisit();>,
q<            var svpAdded = frame.Visited!.Add(visit);
            SupplyVisitProbe.Visit(frame.Ctx.Budget, _rootChase.ToString(), frame.Follow, frame.Project, SupplyVisitProbe.ShowAlias(frame.Current), svpAdded);
            if (!svpAdded)
                return false;
            frame.Ctx.Budget.NoteAliasChaseVisit();>, 'Visit');
rep(\$a, q<                PublishAliasTargetMemo(ref frame.Pending, new AliasStaticEnd(frame.Current, frame.Last));>,
q<                SupplyVisitProbe.MemoPublication(frame.Ctx.Budget, frame.Pending?.Count ?? 0);
                PublishAliasTargetMemo(ref frame.Pending, new AliasStaticEnd(frame.Current, frame.Last));>, 'memo end');
rep(\$a, q<                    PublishAliasTargetMemo(ref frame.Pending, new AliasStaticEnd(step, frame.Last));>,
q<                {
                    SupplyVisitProbe.MemoPublication(frame.Ctx.Budget, frame.Pending?.Count ?? 0);
                    PublishAliasTargetMemo(ref frame.Pending, new AliasStaticEnd(step, frame.Last));
                }>, 'memo runtime');
rep(\$a, q<            if (SettledRoute(step, frame.Ctx) is { } settled)
                return TakeStep(frame, step, settled, out child);>,
q<            if (SettledRoute(step, frame.Ctx) is { } settled)
            {
                SupplyVisitProbe.SettledHit(frame.Ctx.Budget);
                return TakeStep(frame, step, settled, out child);
            }
            SupplyVisitProbe.RouteNavigation(frame.Ctx.Budget, SupplyVisitProbe.ShowAlias(step));>, 'route');
rep(\$a, q<        private ChaseFrame? LeaveRouteOpen(ChaseFrame frame)
        {
            _taints++;>,
q<        private ChaseFrame? LeaveRouteOpen(ChaseFrame frame)
        {
            SupplyVisitProbe.RouteLeftOpen(frame.Ctx.Budget);
            _taints++;>, 'left open');
rep(\$a, q<    internal static NeedCell AliasBindingCell(Algorithm.Alias wired, EvalCtx ctx)
    {>,
q<    internal static NeedCell AliasBindingCell(Algorithm.Alias wired, EvalCtx ctx)
    {
        SupplyVisitProbe.AliasCellAccess(ctx.Budget, "binding");>, 'alias binding cell');
rep(\$a, q<    private static NeedCell? ValueViewCell(Algorithm algorithm, EvalCtx ctx)
    {
        if (!ctx.Budget.MayReachRuntimeAliases || algorithm is not Algorithm.User { ParameterPatterns.Count: 0, Output.Count: 1 })
            return null;>,
q<    private static NeedCell? ValueViewCell(Algorithm algorithm, EvalCtx ctx)
    {
        if (!ctx.Budget.MayReachRuntimeAliases || algorithm is not Algorithm.User { ParameterPatterns.Count: 0, Output.Count: 1 })
            return null;
        SupplyVisitProbe.AliasCellAccess(ctx.Budget, "value-view");>, 'alias value-view cell');
spit($ap, $a);

# --- Evaluator.Needs.cs --------------------------------------------------------------------------------------------
my $np = "$root/dotnet/src/KatLang/Evaluator.Needs.cs";
my $n = slurp($np);
rep(\$n, q<    private static bool ReferenceReachesRuntimeAlias(Expr expression, EvalCtx caller)
    {>,
q<    private static bool ReferenceReachesRuntimeAlias(Expr expression, EvalCtx caller)
    {
        if (SupplyVisitProbe.SkipClassification)
        {
            SupplyVisitProbe.Classification(caller.Budget, SupplyVisitProbe.Show(expression), false, skipped: true);
            return false;
        }
        SupplyVisitProbe.EnterClassification();
        bool svpResult;
        try { svpResult = ReferenceReachesRuntimeAliasCore(expression, caller); }
        finally { SupplyVisitProbe.ExitClassification(); }
        SupplyVisitProbe.Classification(caller.Budget, SupplyVisitProbe.Show(expression), svpResult, skipped: false);
        return svpResult;
    }

    private static bool ReferenceReachesRuntimeAliasCore(Expr expression, EvalCtx caller)
    {>, 'classification');
rep(\$n, q<        return new NeedCell(expression, suspension, caller.Budget, runtimeProjection, caller.Budget.CancellationToken);>,
q<        SupplyVisitProbe.Supply(caller.Budget, SupplyVisitProbe.Show(expression), runtimeProjection, suspension.GetType().Name, caller.Budget.MayReachRuntimeAliases);
        return new NeedCell(expression, suspension, caller.Budget, runtimeProjection, caller.Budget.CancellationToken);>, 'supply');
rep(\$n, q<    internal static EvalResult<CountedResult> EvalSuspendedValue(NeedCell cell, ExpressionSuspension suspension)
    {
        var source = cell.Source!;>,
q<    internal static EvalResult<CountedResult> EvalSuspendedValue(NeedCell cell, ExpressionSuspension suspension)
    {
        var source = cell.Source!;
        SupplyVisitProbe.Demand(suspension.Caller.Budget, source, "value");>, 'value demand');
rep(\$n, q<    internal static async ValueTask<EvalResult<CountedResult>> EvalSuspendedValueAsync(NeedCell cell, ExpressionSuspension suspension)
    {
        var source = cell.Source!;>,
q<    internal static async ValueTask<EvalResult<CountedResult>> EvalSuspendedValueAsync(NeedCell cell, ExpressionSuspension suspension)
    {
        var source = cell.Source!;
        SupplyVisitProbe.Demand(suspension.Caller.Budget, source, "value");>, 'async value demand');
rep(\$n, q<    internal static EvalResult<Algorithm?> ProjectSuspendedCallable(NeedCell cell, Expr expression, ExpressionSuspension suspension)
    {
        var caller = suspension.Caller;>,
q<    internal static EvalResult<Algorithm?> ProjectSuspendedCallable(NeedCell cell, Expr expression, ExpressionSuspension suspension)
    {
        var caller = suspension.Caller;
        SupplyVisitProbe.Demand(caller.Budget, expression, "callable");>, 'callable demand');
spit($np, $n);

# --- EvaluationBudget.cs -------------------------------------------------------------------------------------------
my $bp = "$root/dotnet/src/KatLang/Evaluation/EvaluationBudget.cs";
my $b = slurp($bp);
rep(\$b, q<        if (_carriesHostTermination) return CheckContinuationCarried();>,
q<        SupplyVisitProbe.Checkpoint(this, "CheckContinuation");
        if (_carriesHostTermination) return CheckContinuationCarried();>, 'CheckContinuation');
rep(\$b, q<        if (!token.IsCancellationRequested) return null;>,
q<        SupplyVisitProbe.Checkpoint(this, "ObserveToken");
        if (!token.IsCancellationRequested) return null;>, 'ObserveToken');
rep(\$b, q<        if (_carriesHostTermination) ObserveCancellationCarried();>,
q<        SupplyVisitProbe.Checkpoint(this, "ObserveCancellation");
        if (_carriesHostTermination) ObserveCancellationCarried();>, 'ObserveCancellation');
rep(\$b, q<    internal void DecideRuntimeAliasReach(bool programMayReach, bool hasDeferredModuleRegions)
    {>,
q<    internal void DecideRuntimeAliasReach(bool programMayReach, bool hasDeferredModuleRegions)
    {
        SupplyVisitProbe.ProgramReach(this, programMayReach, hasDeferredModuleRegions);>, 'reach');
spit($bp, $b);
print "patched $root\n";

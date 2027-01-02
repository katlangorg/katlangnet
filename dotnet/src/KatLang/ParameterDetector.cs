namespace KatLang;

/// <summary>
/// Walks a parsed AST and classifies identifiers as parameters vs. algorithm references.
/// For each algorithm scope, identifiers not matching any local property name
    /// or any property name visible from a parent scope or any opened algorithm are converted from
    /// <see cref="Expr.Resolve"/> to <see cref="Expr.Param"/>, and added to the algorithm's
    /// <see cref="Algorithm.User.Parameters"/> list.
///
/// Lean spec anchor: <c>shouldTreatAsImplicitParam</c> — uses the full ownership-first
/// lookup order (local → parent chain → opens) to determine if a name is an implicit parameter.
/// No casing restriction: any unknown identifier becomes an implicit parameter, regardless of case.
/// That Lean probe is a PARTIAL executable reference model of promotion (Q-35, owner decision
/// 2026-11-30): it answers whether a candidate resolves in the lookup environment it is given,
/// while this pass decides eligibility, excludes established parameter bindings and supplies
/// the declarations visible at detection. Its boundaries are C#-only prelude members, which
/// Lean's prelude lacks, and an invalid open target, which this front end reports statically
/// (formal correspondence ledger FD-7).
///
/// <para><b>Internal by design (v0.8.187):</b> this is ONE stage of the authoritative
/// front-end pipeline (<see cref="FrontEndPipeline"/>), not a host-composable API.
/// A host that ran only detection (and implicit-argument resolution) obtained an AST
/// whose <see cref="Property.Exposure"/> metadata was never finalized by
/// <see cref="PropertyExposureResolver"/>, and the evaluator reads that stored flag —
/// since November 2026 it enforces it, so a falsely exported capture is refused rather
/// than evaluated with a caller's bindings, but with a different error than the
/// engine's — so the partial composition observably diverges from engine-parsed source
/// (see <c>FrontEndElaborationBoundaryTests</c>). Hosts elaborate through
/// <see cref="Parser.Parse(string)"/> / <see cref="Parser.ParseAsync"/> or run through
/// <see cref="KatLangEngine"/>, which always execute the complete pass sequence.</para>
/// </summary>
internal static class ParameterDetector
{
    /// <summary>
    /// Processes a root algorithm, detecting and classifying parameters throughout the tree.
    /// Returns a new AST with correct <see cref="Expr.Param"/> nodes and populated
    /// <see cref="Algorithm.User.Parameters"/> lists, along with any diagnostics (e.g. free
    /// identifiers in conditional branch bodies that violate the full-input-specification rule).
    ///
    /// <para><b>Host-AST contract:</b> the root may be a preconstructed (host-built) AST.
    /// A non-recursive structural preflight runs BEFORE this pass's recursive rewriting
    /// walk: a tree whose structural depth exceeds
    /// <see cref="EvaluationLimits.MaxSupportedAstDepth"/> — the shared fat-frame
    /// elaboration ceiling, measured with a ≥2x stack margin for this pass on the
    /// documented 1 MiB thread baseline — or a cyclic node graph is rejected with a
    /// placeholder root and one structured diagnostic instead of overflowing the
    /// process stack. Roots reaching this pass through the front-end pipeline are
    /// already gated and pass unchanged.</para>
    ///
    /// <para><b>Shared subtrees (acyclic DAGs) are legal and DAG-safe:</b> a node referenced
    /// from several parents elaborates exactly like the equivalent duplicated tree, but every
    /// walk of this pass is reference-identity memoized per constant-context region, so
    /// traversal work is bounded by the DISTINCT reachable nodes, never by the number of
    /// root-to-node paths, and rewritten output preserves the input's sharing instead of
    /// expanding it into a tree. The memos are run-local (created per detection, garbage
    /// afterwards). Grace weights are not summed by these walks: Q7 sums them per semantic
    /// occurrence, with each shared node's exact occurrence multiplicity
    /// (<c>StaticStructureQueries.Inputs</c>). The one deliberate per-NODE (rather than per-path) behavior is diagnostic
    /// multiplicity: an erroneous shared node is diagnosed once, not once per path.</para>
    /// </summary>
    public static DetectedProgram Detect(Algorithm root)
    {
        if (AstStructuralPreflight.Check(
                root,
                EvaluationLimits.MaxSupportedAstDepth,
                AstConsumerProfile.FullyRecursive) is { } structuralRejection)
        {
            var rejection = new DiagnosticBag();
            rejection.Add(AstStructuralPreflight.ToParseDiagnostic(
                structuralRejection, EvaluationLimits.MaxSupportedAstDepth));
            return new(new Algorithm.User(null, [], [], [], []), rejection, null, new(), null);
        }

        var detected = DetectPrevalidated(root);

        // Unlike the full front-end pipeline, this standalone single-pass entry
        // point does not subsequently run PropertyExposureResolver: the returned
        // tree keeps the exposure values it was given.
        return detected;
    }

    /// <summary>
    /// The detection core behind <see cref="Detect"/>, without the structural
    /// preflight. Only for callers that ALREADY gated the tree at the shared
    /// elaboration ceiling (the front-end pipeline's common gate); it must never
    /// become reachable with an unvalidated host tree.
    ///
    /// <para>When <paramref name="hostOperations"/> is supplied, detection resolves
    /// names against that configuration's extended signature-only prelude, so a
    /// referenced host operation name resolves like <c>Math</c> instead of becoming an
    /// implicit parameter — the front-end half of the runtime prelude's name-level
    /// agreement.</para>
    ///
    /// <para>Diagnostics go to <paramref name="diagnostics"/> — the operation's bag — or to a
    /// fresh bag. Detection is NAME RESOLUTION, and its verdicts are final: automatic parameter
    /// forwarding (<see cref="ImplicitArgumentResolver"/>) runs afterwards and never re-selects a
    /// binding (Q-04, decided September 28 2026), so nothing replaces these reports.</para>
    /// </summary>
    internal static DetectedProgram DetectPrevalidated(
        Algorithm root,
        HostOperations? hostOperations = null,
        FrontEndTraversalObservations? observations = null,
        DiagnosticBag? diagnostics = null,
        ModuleUnits? modules = null,
        StaticStructureOperation? structuralOperation = null)
    {
        diagnostics ??= new DiagnosticBag();
        structuralOperation ??= StaticStructureAdmission.Create(root, hostOperations).Operation;
        modules ??= new();
        var preludeScope = structuralOperation.CreatePreludeScope(observations);
        var run = new DetectionRun
        {
            ProgramRoot = root, Diagnostics = diagnostics, Modules = modules, SharedBodies = structuralOperation.SharedBodies,
            Elaborations = structuralOperation.NewElaborations(ModuleUnitPass.Detection),
            CancellationToken = structuralOperation.Queries.OperationToken,
        };
        var processed = ProcessAlgorithm(
            root,
            preludeScope,
            capturedParameters: ParameterOwnership.Empty,
            diagnostics,
            observations,
            run);
        RequireRefusalBehindUndecidedOrder(run);
        // Leaf roots (notably builtins) have no recursive body publication, but still complete this stage.
        if (structuralOperation.Published(structuralOperation.Root, StaticPublicationStage.Detected) is null)
            structuralOperation.Publish(structuralOperation.Root, StaticPublicationStage.Detected, processed);
        return new(processed, diagnostics, structuralOperation, modules, hostOperations);
    }

    private static Algorithm ProcessAlgorithm(
        Algorithm alg,
        ElaboratedPropertyScope parentScope,
        ParameterOwnership capturedParameters,
        DiagnosticBag? diagnostics,
        FrontEndTraversalObservations? observations,
        DetectionRun run) => alg switch
        {
            Algorithm.Builtin => alg,

            Algorithm.Conditional conditional => ProcessConditionalProperty(
                conditional, "<anonymous>", parentScope, capturedParameters, diagnostics, observations, run),

            // A synthetic assignment-deconstruction helper (`x, *y, z = RHS`) is already a
            // fully-formed elaboration leaf: one unpacking receiver over the N targets, no
            // opens, no properties, and an output that is exactly the single bound target name.
            // Its only required elaboration is rewriting that bound Resolve to a Param. Running
            // it through the general path builds an O(N) param-name set, param-order list,
            // parameter-ownership map, and MergeParameterPatterns per helper, so a wide
            // deconstruction is O(N^2) across its N sibling helpers. This leaf path is O(1) in
            // the capture count and produces the identical elaborated helper.
            Algorithm.User { AssignmentDeconstructionTarget: not null } deconstructionHelper
                => run.Identify(deconstructionHelper, RewriteAssignmentDeconstructionHelperOutput(deconstructionHelper)),

            Algorithm.User { IsModuleElaborated: true } module => ProcessModuleRoot(module, parentScope, observations, run),

            Algorithm.User user when run.SharedBodies?.Holds(user) == true
                => ProcessSharedBody(user, parentScope, null, default, diagnostics, observations, run,
                    () => ProcessUserAlgorithm(user, parentScope, capturedParameters, diagnostics, observations, run)),

            Algorithm.User user => ProcessUserAlgorithm(user, parentScope, capturedParameters, diagnostics, observations, run),

            // A callable alias is produced AFTER name resolution, by implicit-argument resolution
            // (FWD-02): parameter detection runs on the parser's output, which never holds one.
            Algorithm.Alias => throw new InvalidOperationException(
                "Parameter detection received a callable alias: aliases are elaborated after name resolution, never before it."),
        };

    /// <summary>
    /// One elaboration per shared body and SEMANTIC REGION across parents: a body reached in a second declaring context
    /// whose free names bind exactly as in the first (<see cref="BindingFootprint"/>) elaborates identically, so that context
    /// holds the first one's detected view and everything below it is read through the alias
    /// (<see cref="StaticStructureOperation.AliasDetectedRegion"/>). Only a CLEAN processing is reusable: one that reported
    /// nothing and left no check waiting for resolution. A diagnostic can depend on far more than the free names (a
    /// suggestion reads the whole visible scope) and is an occurrence's own, so a reported body stays once per reach.
    /// </summary>
    private static Algorithm ProcessSharedBody(
        Algorithm body,
        ElaboratedPropertyScope parentScope,
        Pattern? branchPattern,
        CanonicalNameSet boundByBranch,
        DiagnosticBag? diagnostics,
        FrontEndTraversalObservations? observations,
        DetectionRun run,
        Func<Algorithm> process)
    {
        // A provisional walk (a deferred region's body, diagnostics withheld) is an occurrence's own: its demand-time run
        // starts from exactly that context.
        if (diagnostics is null) return process();
        var context = parentScope.StaticContext!;
        var operation = context.Operation;
        var names = run.RegionNames.Of(body);
        if (boundByBranch.Count > 0) names = run.RegionNames.Names.Except(names, boundByBranch);
        if (BindingFootprint.At(operation, context.Key, names) is not { } footprint) return process();
        var key = new SharedBodyRegionKey(body, branchPattern, footprint);
        var regions = run.SharedBodyRegions ??= new();
        if (regions.TryGetValue(key, out var region))
        {
            var reach = operation.ContextOf(context.Key, body, branchPattern);
            operation.Publish(reach, StaticPublicationStage.Detected, region.Detected);
            operation.AliasDetectedRegion(reach, region.Context);
            observations?.RecordDetectorSharedRegionHit();
            return region.Detected;
        }

        observations?.RecordDetectorSharedRegionExpansion();
        var reported = diagnostics.ReportedCount;
        var waiting = run.ProvisionalMissCount;
        var detected = process();
        if (diagnostics.ReportedCount == reported && run.ProvisionalMissCount == waiting)
        {
            operation.Queries.Resources.Metadata(4);
            regions[key] = new(detected, operation.ContextOf(context.Key, body, branchPattern));
        }
        return detected;
    }

    private readonly record struct SharedBodyRegionKey(Algorithm Body, Pattern? BranchPattern, BindingFootprint Footprint)
    {
        public bool Equals(SharedBodyRegionKey other)
            => ReferenceEquals(Body, other.Body) && ReferenceEquals(BranchPattern, other.BranchPattern) && Footprint.Equals(other.Footprint);

        public override int GetHashCode()
            => HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(Body),
                BranchPattern is null ? 0 : System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(BranchPattern), Footprint);
    }

    private sealed record SharedBodyRegion(Algorithm Detected, StaticScopeKey Context);

    private static ElaboratedPropertyScope CreateStructuralScope(Algorithm source, Algorithm view,
        ElaboratedPropertyScope parent, Pattern? pattern = null)
    {
        var context = parent.StaticContext ?? throw new InvalidOperationException("Detection requires an admitted structural operation.");
        var key = context.Operation.ContextOf(context.Key, source, pattern);
        context.Operation.RegisterView(key, view);
        var level = ElaboratedScopeLookup.CreateScope(view, parent, staticContext: context.Operation.Context(key));
        context.Operation.RegisterLevel(level);
        return level;
    }

    private static bool CollectsStructuralName(string name, ElaboratedPropertyScope scope, FreeNameCollection mode)
        => scope.StaticContext is { } context && mode == FreeNameCollection.ImplicitSignature
            ? context.Operation.Read(StaticQueryKey.IsInput(context.Key, name)).Kind == StaticFactKind.Yes
            : !IsBoundName(name, scope);

    /// <summary>
    /// Q7's signature of an inferring body, with the collection pass that records its occurrence provenance in written
    /// order. Q7 has already applied Grace, with each shared node's occurrence multiplicity, so the pass sums no weight:
    /// until November 2026 it built per-visit weight vectors on every ancestor of a graced occurrence (quadratic in a
    /// nested sum of graced names) that this method then discarded. A circular classification keeps the pass's
    /// first-occurrence order, which Grace never moved.
    /// </summary>
    private static ImplicitParameterOccurrenceRecorder CollectStructuralInputs(IReadOnlyList<Expr> rows, ElaboratedPropertyScope scope,
        ParameterOwnership bindings, IReadOnlyList<string> written, HashSet<string> names, List<string> order,
        DetectionRun run, FrontEndTraversalObservations? observations, StaticStructureContext context, DiagnosticBag? diagnosticSink)
    {
        var inputs = context.Operation.Read(StaticQueryKey.Inputs(context.Key));
        var recorder = CollectInputPass(rows, scope, bindings, names, order, run, observations);
        if (inputs.IsUnknown)
        {
            var undecided = context.Operation.UndecidedInputs(context.Key);
            if (undecided.Length == 0)
            {
                // ANOTHER BODY'S SELF-DEPENDENCE. Which names this body infers is decided; only their order waits, for the
                // selection of a dot edge whose receiver some other body's inference leaves open. A1 refuses that body, once
                // and naming its undecided names (PAR-03), so this one, which has none, reports nothing. It keeps its names
                // in the order the collection pass met them, and no run ever sees it: the unit is refused, or, in a deferred
                // branch's provisional body, elaborated again when the branch is selected.
                run.UndecidedOrder = true;
                return recorder;
            }

            run.RefusedInference = true;
            var definition = context.Operation.DefinitionOf(context.Key);
            // In a loading clause's provisional text the refusal is reported when no module of the clause can change the
            // list it is about, nor any list it reads (MOD-10, FixedVerdicts.FixesList): every body of the circle is read by
            // a name this body's text reads.
            (diagnosticSink ?? (run.FixedVerdicts is { } fixedVerdicts && fixedVerdicts.FixesList(scope) ? fixedVerdicts.Diagnostics : null))?.Add(new Diagnostic(
                $"Cannot infer parameters for '{definition.Name}' because their classification is circular ({ExprNameRenderer.BoundedJoin(undecided, ", ")}). Declare the parameters explicitly or remove the circular dependency.",
                DiagnosticSeverity.Error, definition.Span ?? run.ImportSite) { Code = DiagnosticCode.SelfDependentInferredParameters });
            return recorder;
        }
        var inferred = (string[])inputs.Data!;
        names.Clear(); names.UnionWith(written); names.UnionWith(inferred);
        order.Clear(); order.AddRange(written); order.AddRange(inferred.Where(name => !written.Contains(name)));
        return recorder;
    }

    /// <summary>
    /// A loaded module (Q-31 H-P, decided 2026-10-06) is a hygienic source unit rooted at the
    /// prelude: its names resolve in its own declarations, its own opens, and the prelude — never
    /// in the scope that reached it, never against that scope's parameter bindings — exactly like a
    /// block written as an open target, whatever position holds it (a property value, an
    /// <c>open</c>, a dot path, an argument). So its elaboration is the same at every import site
    /// and the operation elaborates it ONCE (Q-32 I-U: one module declaration per canonical URL —
    /// load elaboration splices one import view per URL, and this memo maps it to one elaborated
    /// declaration). Its diagnostics belong to the module, never to the walk that first reached it,
    /// so they go to the operation's sink once, positioned at that first import site.
    /// </summary>
    private static Algorithm ProcessModuleRoot(
        Algorithm.User module,
        ElaboratedPropertyScope parentScope,
        FrontEndTraversalObservations? observations,
        DetectionRun run)
    {
        if (!run.Modules.TryGet(ModuleUnitPass.Detection, module, out var elaborated))
        {
            using var origin = run.Diagnostics?.EnterModule(module);
            using var identified = run.Elaborations?.EnterModule();
            var importing = run.Importing;
            run.Importing = true;
            try { elaborated = ProcessUserAlgorithm(module, parentScope.Root, ParameterOwnership.Empty, run.Diagnostics, observations, run); }
            finally { run.Importing = importing; }
            run.Modules.Add(ModuleUnitPass.Detection, module, elaborated);
        }

        return elaborated;
    }

    /// <summary>
    /// The ordinary-body half of <see cref="ProcessAlgorithm"/>: every read and every rewrite
    /// below is of USER-owned payload (parameters, opens, properties, output), so the body is
    /// narrowed to the owning variant and its output is a user algorithm.
    /// </summary>
    private static Algorithm.User ProcessUserAlgorithm(
        Algorithm.User alg,
        ElaboratedPropertyScope parentScope,
        ParameterOwnership capturedParameters,
        DiagnosticBag? diagnostics,
        FrontEndTraversalObservations? observations,
        DetectionRun run)
    {
        FrontEndStack.Ensure();
        run.ObserveCancellation(observations, FrontEndCancellationCheckpoint.DetectorAlgorithm);
        var newOpens = ProcessOpenExprs(alg.Opens, parentScope, diagnostics, observations, run);
        var algWithProcessedOpens = alg with { Opens = newOpens };
        var scope = CreateStructuralScope(alg, algWithProcessedOpens, parentScope);

        // ONE projection of the written/inferred signature serves every read below. Detection is
        // NAME RESOLUTION and runs before automatic parameter forwarding (Q-04), so every
        // parameter it sees here was written or inferred — never one forwarding appended.
        // A closed list needs only ownership/first occurrence and keeps its original shape below.
        // An open list retains occurrence order for Grace and the generic parameter merge.
        IReadOnlyList<string> parameterNames = alg.HasExplicitParameterList
            ? ParameterPattern.CapturesExpandingSharedNodesOnce(alg.ParameterPatterns).Select(static capture => capture.Name).ToArray()
            : ParameterPattern.CaptureNamesSkippingBarrenNodes(alg.ParameterPatterns);
        var paramNames = new HashSet<string>(parameterNames);
        var paramOrder = new List<string>(parameterNames);
        IReadOnlySet<string> ownParameterNames = paramNames;
        var hasExplicitParameterList = alg.HasExplicitParameterList;

        // The program root is never called: its signature (unresolved root names) binds
        // nothing, so this level is recorded as the never-called owner of its bindings (see
        // ParameterOwnership) — reference classification still captures them, callable-binding
        // decisions never do.
        var isProgramRoot = ReferenceEquals(alg, run.ProgramRoot);

        // The parameter bindings in force while this body's OWN rows are collected: the
        // inherited ones plus this algorithm's written parameters, all owned by THIS level.
        // Ordinary nested algorithms close over already-known outer params: those rewrite to
        // Expr.Param but must not become new local params.
        var boundParameters = capturedParameters.Extend(scope, parameterNames, isProgramRoot, observations);

        // Static-open ownership (F2): the head name of every open target is classified by the
        // SAME owner walk as every other bare-name occurrence, against the bindings established
        // BEFORE this body's rows are read — written parameters, captured ancestor parameters
        // and binders. A parameter-owned head is not an open target: it elaborates to Expr.Param
        // and is reported, and the scope is rebuilt over the corrected list so a farther
        // same-named declaration can never provide names through it — not to the closed-list
        // check, not to inference, not to the editor.
        var ownedOpens = ClassifyOpenTargetHeads(
            newOpens, scope, boundParameters, diagnostics, run, reclassifyParameterHeads: true);
        if (!ReferenceEquals(ownedOpens, newOpens))
        {
            newOpens = ownedOpens;
            algWithProcessedOpens = alg with { Opens = newOpens };
            scope = CreateStructuralScope(alg, algWithProcessedOpens, parentScope);
            boundParameters = capturedParameters.Extend(scope, parameterNames, isProgramRoot, observations);
        }

        // The static structure chase reads this level's bindings for a body that is still a written name
        // (M4★): a parameter-headed reference row, and whether a name nothing declares is an inferred input.
        scope.ParameterBindings = boundParameters;

        // Every row this body WRITES: its output rows plus each hoisted assignment-
        // deconstruction right-hand side (see WrittenRows) — the right-hand side obeys this
        // body's closed-input rule and seeds this body's implicit parameters like any row.
        var writtenRows = AstHelpers.WrittenRows(alg);

        ImplicitParameterOccurrenceRecorder? provenanceRecorder = null;
        if (hasExplicitParameterList)
        {
            ReportUndeclaredExplicitParameterNames(writtenRows, scope, boundParameters, diagnostics, run, observations);
        }
        else
        {
            // Q7's signature, Grace movement included (StaticStructureQueries.Inputs).
            provenanceRecorder = CollectOwnInputs(
                writtenRows, scope, boundParameters, parameterNames, paramNames, paramOrder, run, observations, diagnostics);
        }

        // The bindings in force inside this body: every inferred parameter is now known, and
        // all of them are owned by THIS level. One object serves both the rewrite of this
        // body's own rows and every nested descent, because a nested body sees exactly the
        // same bindings with exactly the same owners.
        // Collection only adds names; Grace changes their order, not this map's contents.
        // Reuse the established map when no names were inferred.
        var bodyParameters = paramOrder.Count == parameterNames.Count
            ? boundParameters
            : capturedParameters.Extend(scope, paramOrder, isProgramRoot, observations);

        scope.ParameterBindings = bodyParameters;

        // Static-open ownership (F2), inferred bindings: a head this body's own rows just
        // promoted to an implicit parameter (`open Lib` beside `Lib.X` with no visible `Lib`)
        // is parameter-owned by exactly the same rule. Such a head resolved to nothing during
        // collection (an inferred name has no visible property, and open-head lookup is the
        // direct chain), so the scope's providers are unchanged: only the stored target and
        // the report change. Heads already classified above are not reported twice.
        if (!ReferenceEquals(bodyParameters, boundParameters))
        {
            var reclassifiedOpens = ClassifyOpenTargetHeads(
                newOpens, scope, bodyParameters, diagnostics, run, reclassifyParameterHeads: false);
            if (!ReferenceEquals(reclassifiedOpens, newOpens))
            {
                newOpens = reclassifiedOpens;
                algWithProcessedOpens = alg with { Opens = newOpens };
            }
        }

        // Process properties recursively (each property body is an algorithm scope).
        // Two properties may legally share ONE value algorithm by reference (host-built
        // trees, and module elaboration splicing one cached module at several load
        // sites); the per-loop reference memo processes such a shared value once —
        // context is constant across the loop (same scope, same captured names, same
        // diagnostics sink), so the results coincide, and the sharing is preserved in
        // the detected tree. Conditional values are exempt: their branch diagnostics
        // cite the property NAME, which differs per referencing property.
        Dictionary<Algorithm, Algorithm>? processedSharedValues =
            alg.Properties.Count > 1 ? new(ReferenceEqualityComparer.Instance) : null;
        // ALLOCATION TRIM (implementation only, AstHelpers.SharesEmptyPropertyList): a body with output rows and no
        // property gets the shared empty array instead of an empty list of its own (one per leaf body `A = expr`).
        var newProperties = AstHelpers.SharesEmptyPropertyList(alg) ? null : new List<Property>(alg.Properties.Count);
        foreach (var prop in alg.Properties)
        {
            run.ObserveCancellation(observations, FrontEndCancellationCheckpoint.DetectorRow);
            if (prop.Value is Algorithm.User { IsAssignmentDeconstructionSource: true })
            {
                // Hoisted deconstruction right-hand side: its rows were collected with this
                // body's rows above and are rewritten with them below (never as a nested
                // scope of its own, which would make its free names ITS parameters).
                newProperties!.Add(prop);
            }
            else if (prop.Value is Algorithm.Conditional condAlg)
            {
                newProperties!.Add(prop.WithValue(ProcessConditionalProperty(
                    condAlg, prop.Name, scope, bodyParameters, diagnostics, observations, run)));
            }
            else if (processedSharedValues is null)
            {
                using var importSite = run.EnterImportSite(ImportSite.OfProperty(prop));
                newProperties!.Add(prop.WithValue(ProcessAlgorithm(
                    prop.Value,
                    scope,
                    bodyParameters,
                    diagnostics,
                    observations,
                    run)));
            }
            else
            {
                if (!processedSharedValues.TryGetValue(prop.Value, out var processedBody))
                {
                    using var importSite = run.EnterImportSite(ImportSite.OfProperty(prop));
                    processedBody = ProcessAlgorithm(
                        prop.Value,
                        scope,
                        bodyParameters,
                        diagnostics,
                        observations,
                        run);
                    processedSharedValues[prop.Value] = processedBody;
                }

                newProperties!.Add(prop.WithValue(processedBody));
            }
        }

        // Rewrite Resolve → Param for detected parameters. ONE reference memo spans all
        // output rows: they share this exact rewrite context, so a node shared between
        // rows (or reached twice within one row) rewrites once. The memo also carries
        // this level's Grace eligibility policy (F10, Q-16 G-O): under a closed explicit
        // list nothing is inferred, so no marker of this level is eligible; otherwise a
        // marker is eligible exactly on the names this level binds as its own parameters
        // (paramNames — the inferred signature), whether or not its weight moves them.
        var rewriteMemo = new RewriteWalkMemo(
            run,
            observations,
            diagnostics,
            hasExplicitParameterList ? GraceEffectPolicy.ClosedExplicitList : GraceEffectPolicy.ImplicitSignature,
            ownParameterNames,
            scope,
            provenanceRecorder?.DotMembers);
        var rewrittenOutput = new List<Expr>(alg.Output.Count);
        foreach (var expr in alg.Output)
        {
            run.ObserveCancellation(observations, FrontEndCancellationCheckpoint.DetectorRow);
            rewrittenOutput.Add(RewriteParams(expr, scope, bodyParameters, rewriteMemo));
        }
        // A body without properties has no deconstruction source to rewrite.
        if (newProperties is not null)
        {
            AstHelpers.RewriteDeconstructionSourceRows(
                alg, newProperties, expr => RewriteParams(expr, scope, bodyParameters, rewriteMemo),
                (source, view) => scope.StaticContext!.Operation.Publish(
                    scope.StaticContext.Operation.ContextOf(scope.StaticContext.Key, source), StaticPublicationStage.Detected, view),
                identify: run.Identify);
        }

        // Lean: withParams on the processed body — the merged pattern list keeps every written
        // or earlier-inferred pattern and appends a fresh capture per newly inferred name.
        // One declaration, one written body (FrontEndElaborations): identified before it is published or embedded.
        var detected = run.Identify(alg, algWithProcessedOpens with
        {
            // A closed list neither infers nor reorders inputs. Preserve its whole written
            // shape, including every shared occurrence, without flattening it to compare names.
            ParameterPatterns = hasExplicitParameterList
                ? alg.ParameterPatterns.ToList()
                : Algorithm.MergeParameterPatterns(alg.ParameterPatterns, paramOrder, provenanceRecorder?.Provenance),
            Properties = (IReadOnlyList<Property>?)newProperties ?? Array.Empty<Property>(),
            Output = rewrittenOutput,
        });
        if (scope.StaticContext is { } completedContext)
            completedContext.Operation.Publish(completedContext.Key, StaticPublicationStage.Detected, detected);
        return detected;
    }

    /// <summary>
    /// Elaborates one clause family (a property whose value is an
    /// <see cref="Algorithm.Conditional"/>) branch by branch under the
    /// full-input-specification rule of <see cref="ProcessConditionalBranchBody"/>. This is
    /// the ONE owner of that per-branch dispatch: <see cref="ProcessAlgorithm"/>'s property
    /// loop and <see cref="ProcessConditionalBranchBody"/>'s own property loop both route
    /// conditional values here, so a family declared inside a branch body is elaborated
    /// exactly like one declared in any other body (its binders become
    /// <see cref="Expr.Param"/>, its undeclared names are reported).
    /// General algorithm descent also routes host-built root/expression conditionals here.
    /// Previously it returned the family untouched, leaving its binders as bare resolves
    /// that later bound whatever outer name happened to match. Parsed families have no family-level opens;
    /// host-built families may have them and retain that parent scope for their branches.
    /// </summary>
    private static Algorithm.Conditional ProcessConditionalProperty(
        Algorithm.Conditional condAlg,
        string propertyName,
        ElaboratedPropertyScope scope,
        ParameterOwnership capturedParameters,
        DiagnosticBag? diagnostics,
        FrontEndTraversalObservations? observations,
        DetectionRun run)
    {
        FrontEndStack.Ensure();
        var familyContext = scope.StaticContext!;
        var publicationKey = familyContext.Operation.ContextOf(familyContext.Key, condAlg);
        var canonical = familyContext.Operation.Published(publicationKey, StaticPublicationStage.Detected) as Algorithm.Conditional;
        var newOpens = canonical?.Opens ?? ProcessOpenExprs(condAlg.Opens, scope, diagnostics, observations, run);
        var processedConditional = canonical ?? condAlg with { Opens = newOpens };
        var branchParentScope = newOpens.Count == 0
            ? scope
            : canonical is not null ? run.FamilyScopes[publicationKey]
            : CreateStructuralScope(condAlg, processedConditional, scope);

        // Static-open ownership (F2) for a host-built family's own open list (parsed families
        // own no opens): the family binds nothing itself, so its heads are classified against
        // the captured bindings from the family's level outward.
        if (newOpens.Count > 0 && canonical is null)
        {
            var ownedOpens = ClassifyOpenTargetHeads(
                newOpens, branchParentScope, capturedParameters, diagnostics, run, reclassifyParameterHeads: true);
            if (!ReferenceEquals(ownedOpens, newOpens))
            {
                newOpens = ownedOpens;
                processedConditional = condAlg with { Opens = newOpens };
                branchParentScope = CreateStructuralScope(condAlg, processedConditional, scope);
            }
        }

        // Process each conditional branch body with the full-input-specification rule:
        // - Pattern binder names are rewritten to Expr.Param (resolved via valEnv at runtime)
        // - NO other free identifiers become implicit parameters
        // - The branch body's Params list is empty (bindings come from pattern matching)
        var processedBranches = canonical is null ? new List<CondBranch>(condAlg.Branches.Count) : null;
        for (var index = 0; index < condAlg.Branches.Count; index++)
        {
            var branch = condAlg.Branches[index];
            var binderNames = run.BranchContexts.NamesOf(branch.Pattern).Names;
            if (branch.Body.DeferredRegion is { } region)
            {
                if (canonical is not null) continue;
                // B2c: a deferred module region. The body's modules — and with them its full
                // elaboration and every diagnostic that could depend on their members — wait
                // for the branch to be selected. Eagerly the body is elaborated PROVISIONALLY:
                // the same walk with the diagnostics sink withheld, so binder and
                // ancestor-parameter references become Params (what the exposure summary
                // channel needs to classify the family soundly) while no undeclared-identifier
                // diagnostic can be raised against names a deferred module may provide. This
                // pass's output view of the placeholder carries the region forked with this
                // exact context for the demand-time run — one view per family occurrence, so
                // a placeholder reached under two contexts yields two independent regions.
                // The body is elaborated again when it materializes, so a block this view changes holds an elaboration
                // identity (FrontEndElaborations).
                var structural = branchParentScope.StaticContext
                    ?? throw new InvalidOperationException("Deferred detection requires the admitted structural operation.");
                run.Modules.AttachRegistry(region.Loader.ModuleUnits);
                // A nested clause was already examined with its outer clause. At materialization only newly
                // imported source is being seen for the first time. Do not move a waiting verdict to an intervening
                // selection just because its enclosing module or inferred bindings are known by then.
                var written = diagnostics is not null && (run.ProgramRoot is not null || run.Importing)
                    ? FixedVerdicts.Inspect(region.RawBody, run.CancellationToken) : null;
                var detectedRegion = region.WithStructure(new StaticStructureDeferredContext(
                    run.Modules.Registry!, structural.Key, branch.Pattern, propertyName, capturedParameters)
                    { WrittenClause = written });
                Algorithm provisionalBody;
                // The verdicts no module of the clause can change are reported all the same (MOD-10): the outermost
                // loading clause of a reporting walk is the one judged, and a clause nested in its text is part of it.
                var enclosingVerdicts = run.FixedVerdicts;
                var verdicts = written is null ? null : new FixedVerdicts(diagnostics!, branchParentScope, written, run.CancellationToken);
                if (verdicts is not null) run.FixedVerdicts = verdicts;
                try
                {
                    using (run.Elaborations?.EnterDeferredBranch(detectedRegion))
                    {
                        provisionalBody = ProcessConditionalBranchBody(
                            branch.Body,
                            branchParentScope,
                            binderNames,
                            propertyName,
                            capturedParameters,
                            diagnostics: null,
                            observations,
                            run, branch.Pattern);
                    }
                }
                finally
                {
                    run.FixedVerdicts = enclosingVerdicts;
                    verdicts?.Release();
                }
                processedBranches!.Add(branch with
                {
                    Body = provisionalBody with
                    {
                        DeferredRegion = detectedRegion,
                    },
                });
                continue;
            }

            var processedBody = ProcessConditionalBranchBody(
                branch.Body,
                branchParentScope,
                binderNames,
                propertyName,
                capturedParameters,
                diagnostics,
                observations,
                run, branch.Pattern);
            if (canonical is not null)
            {
                if (!ReferenceEquals(canonical.Branches[index].Body, processedBody))
                    throw new InvalidOperationException("A detected family's branch view cannot change.");
            }
            else processedBranches!.Add(branch with { Body = processedBody });
        }

        if (canonical is not null) return canonical;
        var detectedFamily = run.Identify(condAlg, processedConditional with { Branches = processedBranches! });
        familyContext.Operation.Publish(publicationKey, StaticPublicationStage.Detected, detectedFamily);
        if (newOpens.Count > 0)
        {
            familyContext.Operation.Queries.Resources.Metadata(2);
            run.FamilyScopes.Add(publicationKey, branchParentScope);
        }
        return detectedFamily;
    }

    /// <summary>
    /// The detection context of one deferred module region (B2c): exactly what
    /// <see cref="ProcessConditionalBranchBody"/> received when the eager walk reached the
    /// branch, so the demand-time run elaborates the loaded body under the same scope chain,
    /// binder names, family name, and captured ancestor parameter bindings — the last WITH
    /// their owning levels, so the deferred elaboration makes the same ownership decisions
    /// the eager provisional one did.
    /// </summary>
    internal sealed record DeferredBranchContext(
        ElaboratedPropertyScope ParentScope,
        IReadOnlySet<string> BinderNames,
        string BranchName,
        ParameterOwnership CapturedParameters);

    /// <summary>
    /// Demand-time detection of a deferred region's LOADED body: the ordinary branch-body
    /// walk, with diagnostics — the closed-branch rule and every nested closed-list check
    /// now run against the real module members.
    /// </summary>
    internal static Algorithm ElaborateDeferredBranch(
        Algorithm loadedBody,
        DeferredBranchContext context,
        DiagnosticBag diagnostics,
        FrontEndTraversalObservations? observations = null,
        SourceSpan? importSite = null,
        ModuleUnits? modules = null,
        Pattern? branchPattern = null)
    {
        var run = new DetectionRun
        {
            ImportSite = importSite, Diagnostics = diagnostics, Modules = modules ?? new(),
            // The deferred operation owns the materialization's linked token.
            CancellationToken = context.ParentScope.StaticContext?.Operation.Queries.OperationToken ?? default,
            // The program's materializations identify their elaborations as one admission run would, against the
            // program's provisional views among others (MaterializedElaborations).
            Elaborations = modules?.MaterializationElaborations(ModuleUnitPass.Detection,
                context.ParentScope.StaticContext?.Operation.Queries.OperationToken ?? default),
        };
        var detected = ProcessConditionalBranchBody(
            loadedBody,
            context.ParentScope,
            context.BinderNames,
            context.BranchName,
            context.CapturedParameters,
            diagnostics,
            observations,
            run, branchPattern);
        RequireRefusalBehindUndecidedOrder(run);
        return detected;
    }

    /// <summary>
    /// What an undecided ORDER of a body's inferred names rests on (<see cref="CollectStructuralInputs"/>): another body
    /// whose inference is self-dependent, which the same walk met and A1 refused, reported or, in a provisional walk,
    /// withheld. An order left open in a run that refused nothing is a defect of the resolver, never a program's error, so
    /// it fails loudly instead of admitting a signature in an order nothing decided.
    /// </summary>
    private static void RequireRefusalBehindUndecidedOrder(DetectionRun run)
    {
        if (run.UndecidedOrder && !run.RefusedInference)
            throw new InvalidOperationException("Q7 has unresolved occurrence ordering without an unresolved input classification.");
    }

    /// <summary>
    /// Records the diagnostic-only origin of each implicit parameter at the
    /// exact moment <see cref="CollectFreeParams(Expr, ElaboratedPropertyScope, ParameterOwnership, HashSet{string}, List{string}, FreeNameCollection, ImplicitParameterOccurrenceRecorder?, FreeNameWalkMemo)"/>
    /// first promotes the unresolved name: its first semantic source
    /// occurrence span (the same occurrence order the inference itself uses)
    /// and the context of a conservative near-miss suggestion, captured against
    /// the SAME elaborated scope the promotion decision consulted and evaluated
    /// only when a diagnostic renders it (<see cref="SuggestionContexts"/>).
    /// Purely observational: it changes nothing about which names are promoted
    /// or their order.
    /// </summary>
    private sealed class ImplicitParameterOccurrenceRecorder
    {
        // Suggestions are best-effort diagnostics. Provenance remains complete,
        // but cap edit-distance/candidate enumeration for adversarial bodies
        // containing hundreds of distinct unresolved names.
        private const int MaxSuggestionAttempts = NameSuggestions.MaxSuggestionsPerBody;

        private readonly ElaboratedPropertyScope _scope;
        private readonly ParameterOwnership _parameters;
        private readonly SuggestionContexts _suggestions;
        private Dictionary<string, ImplicitParameterProvenance>? _provenance;
        private int _suggestionAttempts;

        /// <summary>
        /// The dot edge whose member/fallback occurrence is being collected,
        /// when its receiver is a statically known algorithm that provably
        /// lacks the member (the edge's fallback is then the selected
        /// resolution), or — M4★ — the receiver of a MAY edge claimed as
        /// WRITTEN (<see cref="WrittenReceiverProvider"/>), which the
        /// post-exposure finalizer keeps exactly when the elaborated receiver
        /// certainly lacks the member; null for bare-name occurrences and for
        /// receivers no claim names (a parameter, an ambiguous open). Save/restore via
        /// <see cref="EnterDotMemberContext"/> so nested (host-built) fallback
        /// shapes cannot leak the context.
        /// </summary>
        private KnownReceiverMember? _dotMember;

        public ImplicitParameterOccurrenceRecorder(ElaboratedPropertyScope scope, ParameterOwnership parameters, SuggestionContexts suggestions)
        {
            _scope = scope;
            _parameters = parameters;
            _suggestions = suggestions;
        }

        public IReadOnlyDictionary<string, ImplicitParameterProvenance>? Provenance => _provenance;

        public Dictionary<Expr.DotCall, ImplicitParameterProvenance>? DotMembers { get; private set; }

        public KnownReceiverMember? EnterDotMemberContext(KnownReceiverMember? dotMember)
        {
            var previous = _dotMember;
            _dotMember = dotMember;
            return previous;
        }

        public void ExitDotMemberContext(KnownReceiverMember? previous) => _dotMember = previous;

        public void RecordFirstOccurrence(string name, Expr occurrence)
        {
            _provenance ??= new Dictionary<string, ImplicitParameterProvenance>(StringComparer.Ordinal);
            if (_provenance.ContainsKey(name))
                return;

            // The occurrence is the member of a dot edge on a known receiver
            // only when it IS that edge's member name (the elaborated fallback
            // identity carries the member's own spelling; a host-built fallback
            // naming something else is an ordinary bare occurrence). The receiver
            // is described exactly as the evaluator's dot-call context describes
            // it, rendered lazily here — once per promoted name, never per edge.
            DotMemberReceiver? receiver = null;
            DotMemberFallbackOrigin? origin = null;
            if (_dotMember is { } dotMember && string.Equals(dotMember.MemberName, name, StringComparison.Ordinal))
            {
                var description = ExprNameRenderer.RenderDotReceiver(dotMember.ReceiverExpr);
                receiver = DotMemberSuggestionReceiver(dotMember.Algorithm, dotMember.ReceiverExpr, description);
                origin = new DotMemberFallbackOrigin(description);
            }

            // Only the candidate context is captured here; the suggestion is computed when a
            // diagnostic renders it (see NameSuggestions).
            var suggestion = _suggestionAttempts++ < MaxSuggestionAttempts
                ? _suggestions.Capture(
                    name,
                    _scope,
                    _parameters,
                    receiver)
                : null;
            var provenance = new ImplicitParameterProvenance(name, occurrence.Span, suggestion, origin);
            _provenance[name] = provenance;
            if (origin is not null && _dotMember is { } member)
                (DotMembers ??= new(ReferenceEqualityComparer.Instance))[member.Edge] = provenance;
        }

    }

    /// <summary>
    /// The near-member suggestion receiver of a dot member on a statically known receiver: its
    /// algorithm (whose declared members are the suggestion surface) and, when the receiver is
    /// written as a dotted name path the user can write a member after (<c>Math</c>,
    /// <c>Lib.Sub</c>), that spelling, so a member suggestion is offered as <c>Math.Ceil</c>; an
    /// inline block, any other receiver shape, or a truncated spelling keeps the bare member
    /// suggestion. Shared by the inferred-parameter provenance (G-24) and the closed-body report of
    /// a MUST-selected fallback (Q-75 F-A).
    /// </summary>
    private static DotMemberReceiver DotMemberSuggestionReceiver(Algorithm algorithm, Expr receiverExpr, string description)
    {
        return new DotMemberReceiver(
            algorithm,
            IsDottedNamePath(receiverExpr)
                && !description.EndsWith(ExprNameRenderer.TruncationMarker, StringComparison.Ordinal)
                    ? description : null);

        static bool IsDottedNamePath(Expr receiver)
        {
            while (true)
            {
                switch (receiver)
                {
                    case Expr.Resolve:
                        return true;
                    case Expr.DotCall { Args: null } edge:
                        receiver = edge.Target;
                        continue;
                    default:
                        return false;
                }
            }
        }
    }

    /// <summary>
    /// A dot edge whose receiver is a statically known algorithm that lacks the
    /// member — or, M4★, a MAY edge's receiver claimed as written, which only
    /// resolution decides: the receiver's algorithm (its structural members are the member
    /// suggestion surface), the written receiver expression (rendered for the
    /// diagnostic only when a provenance note is actually recorded), and the
    /// member name the fallback occurrence must carry to count as this edge's.
    /// </summary>
    private readonly record struct KnownReceiverMember(Algorithm Algorithm, Expr ReceiverExpr, string MemberName, Expr.DotCall Edge);

    /// <summary>
    /// Run-scoped state of ONE detection (a <see cref="DetectPrevalidated"/> or
    /// <see cref="ElaborateDeferredBranch"/> call), threaded through every algorithm-processing
    /// path so a node reached through several paths of a shared (acyclic) host tree is
    /// elaborated once per SEMANTIC REGION rather than once per path (M4). Run-local: created
    /// per detection, garbage afterwards — never static, never ambient.
    /// </summary>
    private sealed class DetectionRun
    {
        /// <summary>
        /// The PROGRAM ROOT this run entered at (by reference), or null for a run that enters
        /// at a nested owner (a deferred branch body). The root is never called, so its
        /// signature is recorded as the never-called owner of its bindings (see
        /// <see cref="ParameterOwnership"/>): reference classification still captures them,
        /// callable-binding decisions — the static open-target head classification — never do.
        /// </summary>
        public Algorithm? ProgramRoot;
        public bool Importing;

        /// <summary>
        /// The structural operation's source-processing token (a deferred compile's operation owns the
        /// materialization's linked token), observed once per algorithm and per property or output row
        /// (2.06; see <see cref="FrontEndTraversalObservations.ObserveCancellation"/>).
        /// </summary>
        public CancellationToken CancellationToken;

        public void ObserveCancellation(FrontEndTraversalObservations? observations, FrontEndCancellationCheckpoint kind)
            => FrontEndTraversalObservations.ObserveCancellation(observations, kind, CancellationToken);

        /// <summary>
        /// Conditional branch bodies elaborated so far, by <see cref="BranchBodyRegionKey"/>.
        /// A branch body's rewrite depends on exactly the key's dimensions (parent scope,
        /// binder names, captured names, and whether diagnostics are reported); the family's
        /// NAME only words the body's closed-branch diagnostics, so a second family sharing
        /// the body reuses the rewrite and REPLAYS those diagnostics under its own name (see
        /// <see cref="BranchBodyRegion.UndeclaredNames"/>). Diagnostics of nodes nested inside
        /// the body do not mention the family and are reported once per region, exactly like
        /// every other shared node within one diagnostic context.
        /// </summary>
        public Dictionary<BranchBodyRegionKey, BranchBodyRegion>? BranchBodyRegions;

        /// <summary>A1 refused a body of this run: reported, or withheld with the diagnostics of a provisional walk.</summary>
        public bool RefusedInference;

        /// <summary>
        /// Set while the provisional text of the outermost clause that loads a module is walked, its diagnostics withheld: the
        /// verdicts no module of the clause can change are reported anyway, through it (MOD-10, <see cref="KatLang.FixedVerdicts"/>).
        /// </summary>
        public FixedVerdicts? FixedVerdicts;

        /// <summary>
        /// A body of this run has decided inputs in an undecided order (<see cref="CollectStructuralInputs"/>), which only
        /// a refused body leaves (<see cref="RequireRefusalBehindUndecidedOrder"/>).
        /// </summary>
        public bool UndecidedOrder;

        /// <summary>Open-target algorithms this run elaborated with its diagnostics, by node.</summary>
        public readonly Dictionary<Algorithm, Algorithm> OpenBlocks = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// Open-target algorithms this run elaborated PROVISIONALLY (a deferred region's body, diagnostics withheld), by node:
        /// one map per run like <see cref="OpenBlocks"/>, because a block written as an open target is one context per
        /// operation (<see cref="ProcessSharedOpenAlgorithm"/>). Created on first use.
        /// </summary>
        public Dictionary<Algorithm, Algorithm>? ProvisionalOpenBlocks;

        /// <summary>What this admission shares across paths; null when nothing is, and in a deferred unit's own run.</summary>
        public SharedBodyCensus? SharedBodies;

        /// <summary>
        /// The declaration identities of this run's elaborations (<see cref="FrontEndElaborations"/>); null when the
        /// operation's graph holds every declaration once (<see cref="StaticStructureOperation.MayHoldOneDeclarationTwice"/>)
        /// and no deferred branch. A deferred materialization's run is given the table its program's materializations share
        /// (<see cref="MaterializedElaborations"/>).
        /// </summary>
        public FrontEndElaborations? Elaborations;

        /// <summary>
        /// <paramref name="elaboration"/>, this run's elaboration of <paramref name="source"/>, under its declaration
        /// identity (see <see cref="Elaborations"/>).
        /// </summary>
        public T Identify<T>(Algorithm source, T elaboration) where T : Algorithm
            => Elaborations is { } elaborations ? elaborations.Identify(source, elaboration) : elaboration;

        /// <summary>Shared bodies elaborated cleanly so far, across parents (see <see cref="ProcessSharedBody"/>).</summary>
        public Dictionary<SharedBodyRegionKey, SharedBodyRegion>? SharedBodyRegions;

        private RegionFreeNames? _regionNames;
        public RegionFreeNames RegionNames => _regionNames ??= new(new NameSetInterner());

        /// <summary>The checks created so far that wait on resolution: a processing that adds one is not a clean one.</summary>
        public long ProvisionalMissCount;
        public readonly Dictionary<StaticScopeKey, ElaboratedPropertyScope> FamilyScopes = new(ReferenceEqualityComparer.Instance);

        // The provisional misses of this run (Expr.DotCall.ProvisionalMiss), by the INPUT edge and the scope that reads it
        // (a host tree may share one body under two scopes): the checks that wait on an edge attach to its one cell, which
        // the rewrite attaches to the edge it produces from it in that scope.
        private Dictionary<(Expr.DotCall Edge, ElaboratedPropertyScope Scope), ProvisionalMiss>? _provisionalMisses;

        /// <summary>The provisional miss of the input edge <paramref name="edge"/> read in <paramref name="scope"/> (created on first use).</summary>
        public ProvisionalMiss ProvisionalMissOf(Expr.DotCall edge, ElaboratedPropertyScope scope)
        {
            ProvisionalMissCount += _provisionalMisses?.ContainsKey((edge, scope)) == true ? 0 : 1;
            _provisionalMisses ??= new(EdgeInScopeComparer.Instance);
            if (!_provisionalMisses.TryGetValue((edge, scope), out var miss))
                _provisionalMisses.Add((edge, scope), miss = new ProvisionalMiss());
            return miss;
        }

        /// <summary>The provisional miss of the input edge <paramref name="edge"/> read in <paramref name="scope"/>, when a check waits on it.</summary>
        public ProvisionalMiss? ExistingProvisionalMissOf(Expr.DotCall edge, ElaboratedPropertyScope scope)
            => _provisionalMisses?.GetValueOrDefault((edge, scope));

        /// <summary>Keys an edge read in a scope by both OBJECTS.</summary>
        private sealed class EdgeInScopeComparer : IEqualityComparer<(Expr.DotCall Edge, ElaboratedPropertyScope Scope)>
        {
            public static readonly EdgeInScopeComparer Instance = new();

            public bool Equals((Expr.DotCall Edge, ElaboratedPropertyScope Scope) x, (Expr.DotCall Edge, ElaboratedPropertyScope Scope) y)
                => ReferenceEquals(x.Edge, y.Edge) && ReferenceEquals(x.Scope, y.Scope);

            public int GetHashCode((Expr.DotCall Edge, ElaboratedPropertyScope Scope) key)
                => HashCode.Combine(
                    System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Edge),
                    System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Scope));
        }

        private NameSetInterner? _capturedNameSets;
        private Dictionary<ParameterOwnership, CanonicalNameSet>? _canonicalCapturedNames;
        private SuggestionContexts? _suggestionContexts;
        public readonly BranchContextInterner BranchContexts = new();

        /// <summary>
        /// The operation's diagnostics sink — the run entry's. A loaded module reports into it
        /// whichever walk reaches the module first (<see cref="ProcessModuleRoot"/>): the module's
        /// diagnostics are its own, never the reaching walk's (a transparent open-target walk
        /// reports nothing of its own).
        /// </summary>
        public DiagnosticBag? Diagnostics;

        /// <summary>
        /// The operation's loaded module units (Q-32 I-U): every spliced import view (one per
        /// canonical URL) to its one detected declaration (<see cref="ProcessModuleRoot"/>).
        /// </summary>
        public ModuleUnits Modules = new();

        /// <summary>
        /// This run's near-miss suggestion contexts (FE-1): every promotion of the run captures its
        /// candidate context through the one instance, so the scope levels and parameter maps the
        /// promotions share are derived once.
        /// </summary>
        public SuggestionContexts SuggestionContexts(FrontEndTraversalObservations? observations)
            => _suggestionContexts ??= new SuggestionContexts(observations);

        /// <summary>
        /// The CONTENT identity of <paramref name="captured"/>'s name set within this run (FE-1): a
        /// canonical name set, so maps with equal names share one id whatever their derivation,
        /// derived from the canonical set of the map it EXTENDED plus the names that extension
        /// added. A branch body's region key therefore costs the names each ownership map adds —
        /// never a sort, join, and hash of every captured name per branch body.
        /// </summary>
        public int CapturedNamesId(ParameterOwnership captured, FrontEndTraversalObservations? observations)
        {
            var interner = _capturedNameSets ??= new NameSetInterner(observations);
            var canonical = _canonicalCapturedNames ??= new(ReferenceEqualityComparer.Instance);
            if (canonical.TryGetValue(captured, out var known))
                return known.Id;

            // The maps between this one and its nearest canonicalized ancestor, outermost last.
            var pending = new Stack<ParameterOwnership>();
            var set = NameSetInterner.Empty;
            for (ParameterOwnership? current = captured; current is not null; current = current.Parent)
            {
                if (canonical.TryGetValue(current, out set))
                    break;
                pending.Push(current);
            }

            while (pending.TryPop(out var map))
            {
                set = interner.With(set, map.AddedNames);
                canonical.Add(map, set);
            }

            return set.Id;
        }

        /// <summary>
        /// The import site of the module content the walk is currently inside (see
        /// <see cref="KatLang.ImportSite"/>): where a diagnostic raised against imported content —
        /// which carries no source location — is positioned. Null over the document's own
        /// text; a deferred branch run starts from the site its region recorded. Walk state
        /// only: it decides no rewrite, keys no memo, and is consulted exactly where a
        /// diagnostic's own span is absent.
        /// </summary>
        public SourceSpan? ImportSite;

        /// <summary>
        /// Enters the content reached through an import edge: a non-null <paramref name="site"/>
        /// becomes the current site for the scope's duration (a nested view inherits the
        /// enclosing site when its own edge carries none); disposal restores the outer site.
        /// </summary>
        public ImportSiteScope EnterImportSite(SourceSpan? site)
        {
            var saved = ImportSite;
            if (site is not null)
                ImportSite = site;
            return new ImportSiteScope(this, saved);
        }

        public readonly struct ImportSiteScope(DetectionRun run, SourceSpan? saved) : IDisposable
        {
            public void Dispose() => run.ImportSite = saved;
        }
    }

    /// <summary>
    /// The minimal complete semantic context of one conditional branch-body elaboration:
    /// body and parent scope by REFERENCE, binder and captured names by CONTENT (the captured
    /// names as their canonical id within the run — <see cref="DetectionRun.CapturedNamesId"/>),
    /// plus the reporting mode (a provisional, diagnostic-free elaboration of a deferred module
    /// region never stands in for a reporting one).
    /// </summary>
    private sealed record BranchBodyRegionKey(
        Algorithm Body,
        ElaboratedPropertyScope ParentScope,
        int BinderNames,
        int CapturedNamesId,
        bool ReportsDiagnostics)
    {
        public bool Equals(BranchBodyRegionKey? other)
            => other is not null
                && ReferenceEquals(Body, other.Body)
                && ReferenceEquals(ParentScope, other.ParentScope)
                && BinderNames == other.BinderNames
                && CapturedNamesId == other.CapturedNamesId
                && ReportsDiagnostics == other.ReportsDiagnostics;

        public override int GetHashCode()
            => HashCode.Combine(
                System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(Body),
                System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(ParentScope),
                BinderNames,
                CapturedNamesId,
                ReportsDiagnostics);
    }

    /// <summary>
    /// A completed branch-body region: the rewritten body, and the closed-branch undeclared
    /// identifiers it reported (name, first-occurrence span and, for a checked dot fallback, its
    /// edge) — the one diagnostic whose wording names the family, re-issued for every further
    /// family that shares the body.
    /// </summary>
    private sealed record BranchBodyRegion(Algorithm Rewritten, IReadOnlyList<UndeclaredName>? UndeclaredNames)
    {
        /// <summary>The region's check when it waits for implicit-argument resolution (<see cref="DeferredUndeclaredNames"/>).</summary>
        public DeferredUndeclaredNames? DeferredNames { get; init; }

        /// <summary>The context the body was processed in; null for a body below which detection processes nothing (a family, an alias).</summary>
        public StaticScopeKey? Context { get; init; }
    }

    /// <summary>
    /// Reference-identity memo state for ONE <see cref="CollectFreeParams(IReadOnlyList{Expr}, ElaboratedPropertyScope, ParameterOwnership, HashSet{string}, List{string}, FreeNameCollection, ImplicitParameterOccurrenceRecorder?, FreeNameWalkMemo)"/>
    /// walk (one algorithm's collection region — scope, bound names, target sets, mode and
    /// recorder are all constant for the walk's lifetime). A legal shared (acyclic) subtree is
    /// expanded once, and a later reach of the same node reference adds nothing: every
    /// contribution of this walk is complete after the first reach (name sets, first-occurrence
    /// order and provenance dedup by name; checked and provisional fallbacks are recorded per
    /// edge), so skipping the re-walk preserves exactly the semantics of the equivalent
    /// duplicated tree. Grace weight, the one per-occurrence-additive
    /// fact of free-name collection, is not this walk's: Q7 sums it with each shared node's
    /// occurrence multiplicity (<c>StaticStructureQueries.Inputs</c>). Until November 2026 the walk
    /// also kept a per-visit weight vector for every in-progress node and re-applied it on every
    /// reach, data no caller read since Q7 took Grace over (October 2026).
    /// </summary>
    private sealed class FreeNameWalkMemo(FrontEndTraversalObservations? observations)
    {
        /// <summary>
        /// Completed nodes. Completion-marked: a node appears only after its subtree finished, so
        /// an (illegal, preflight-rejected) cycle keeps today's non-terminating behavior instead of
        /// silently truncating the walk.
        /// </summary>
        public readonly HashSet<Expr> Completed = new(ReferenceEqualityComparer.Instance);

        public readonly FrontEndTraversalObservations? Observations = observations;

        /// <summary>
        /// DeclaredNameCheck only (Q-75 F-A): the dot edges whose MUST-selected fallback NAME this
        /// walk checked, by reference, with each edge's receiver provider — so the report sits on
        /// the member token and is worded receiver-aware — and its place in the edge's occurrence order
        /// (<see cref="CheckedFallback.IsCallee"/>). Scope is constant for the walk, so one
        /// verdict per edge reference; <c>null</c> until an edge is recorded.
        /// </summary>
        public Dictionary<Expr.DotCall, CheckedFallback>? CheckedFallbacks;

        public void RecordCheckedFallback(Expr.DotCall edge, StaticStructuralMemberProvider receiver, bool isCallee)
            => (CheckedFallbacks ??= new(ReferenceEqualityComparer.Instance)).TryAdd(edge, new CheckedFallback(receiver, isCallee));

        /// <summary>
        /// DeclaredNameCheck only: the dot edges whose fallback name this walk did NOT check because the runtime receiver
        /// decides whether the edge misses (MAY). Implicit-argument resolution may find the miss certain from the processed
        /// receiver (M4★: a body whose parameters inference and lifting decide), and then the check is made again with that
        /// verdict (<see cref="DeferredUndeclaredNames"/>). Each edge once (the walk memoizes shared nodes). A loading clause's
        /// provisional text (<see cref="FixedVerdicts"/>) records none: resolution is provisional for it too, so the edge waits.
        /// </summary>
        public List<Expr.DotCall>? ProvisionalFallbacks;

        /// <summary>
        /// DeclaredNameCheck, made again once implicit-argument resolution decided the provisional misses
        /// (<see cref="DeferredUndeclaredNames"/>): the MAY edges whose miss it found certain, checked exactly as
        /// MUST-selected ones; every other MAY edge stays unchecked. Null on detection's own walk.
        /// </summary>
        public IReadOnlySet<Expr.DotCall>? CertainMisses;

        /// <summary>
        /// DeclaredNameCheck of a loading clause's provisional text (<see cref="ReportFixedUndeclaredNames"/>): the walk then
        /// checks a fallback name only where no module of the clause can change the miss (<see cref="ChecksFallback"/>). Null
        /// on every other walk.
        /// </summary>
        public FixedVerdicts? FixedVerdicts;

        // Distinct edges can share the same receiver path. Once an edge certainly misses in the provisional
        // text, whether its receiver can change depends only on that path and the scope of this walk.
        public Dictionary<Expr, bool>? FixedMissReceivers;
    }

    /// <summary>
    /// Reference-identity memo state for ONE <see cref="RewriteParams(Expr, ElaboratedPropertyScope, ParameterOwnership, RewriteWalkMemo)"/> region:
    /// an algorithm's output rows or a conditional branch body. Both use the same
    /// owner-aware rewrite. The rewrite context (parameter ownership, scope) is constant
    /// for the region, so an original node reference maps to exactly one rewritten node: shared
    /// input rewrites once and stays shared in the output. <see cref="Algorithms"/> additionally
    /// memoizes the region's nested-algorithm processing so two distinct
    /// <see cref="Expr.AlgorithmExpr"/> wrappers over ONE shared algorithm elaborate it once.
    /// The region's diagnostics sink travels with the memo: a brace block in expression
    /// position (an output row, a call argument, a capture element) is a scope-owning body
    /// under the same rules as the enclosing one, so its closed explicit lists and clause
    /// families report undeclared identifiers exactly as they would at the root. The memo
    /// keeps that per NODE within the region — a shared block reports once.
    /// </summary>
    private sealed class RewriteWalkMemo(
        DetectionRun run,
        FrontEndTraversalObservations? observations,
        DiagnosticBag? diagnostics,
        GraceEffectPolicy gracePolicy,
        IReadOnlySet<string>? ownParameterNames = null,
        ElaboratedPropertyScope? level = null,
        IReadOnlyDictionary<Expr.DotCall, ImplicitParameterProvenance>? dotMembers = null)
    {
        public readonly Dictionary<Expr, Expr> Rewrites = new(ReferenceEqualityComparer.Instance);
        public readonly HashSet<Expr> ReportedGrace = new(ReferenceEqualityComparer.Instance);
        public HashSet<Expr.Resolve>? ReportedUnboundLoads;

        public readonly IReadOnlyDictionary<Expr.DotCall, ImplicitParameterProvenance>? DotMembers = dotMembers;

        public Dictionary<Algorithm, Algorithm>? Algorithms;

        /// <summary>
        /// Set while a dot edge's stored fallback name is rewritten and the edge does not certainly
        /// select it (Q-29 A-U × Q-75): that occurrence is no written use of an opened name, so
        /// <see cref="ReportAmbiguousOpenUse"/> stays silent.
        /// </summary>
        public bool AmbiguousOpenUseSuppressed;

        /// <summary>
        /// Set while the callee of a written <c>load(...)</c> directive is rewritten: that name is
        /// module syntax, not a value reference, so <see cref="ReportUnboundLoadReference"/> stays silent.
        /// </summary>
        public bool DirectiveCalleeSuppressed;

        /// <summary>
        /// The receiver of the dot edge whose stored fallback name is being rewritten: a verdict on that name in a loading
        /// clause's provisional text also reads the receiver's structure, which decides whether the edge falls back (MOD-10).
        /// </summary>
        public Expr? FallbackReceiver;

        public readonly DetectionRun Run = run;

        public readonly FrontEndTraversalObservations? Observations = observations;

        public readonly DiagnosticBag? Diagnostics = diagnostics;

        /// <summary>Which Grace markers of this region are eligible (Q-16 G-O; see <see cref="GraceEffectPolicy"/>).</summary>
        public readonly GraceEffectPolicy GracePolicy = gracePolicy;

        /// <summary>
        /// The names the region's algorithm binds as ITS OWN parameters — for an
        /// implicit-signature body exactly the names its collection inferred. Grace is eligible on precisely
        /// these occurrences, because they are the ones the collection weighted and ordered, whether or not
        /// the weight then moves them (saturation is no error).
        /// </summary>
        public readonly IReadOnlySet<string>? OwnParameterNames = ownParameterNames;

        /// <summary>The region's own scope level, so an owned parameter can be told apart from a captured one.</summary>
        public readonly ElaboratedPropertyScope? Level = level;
    }

    /// <summary>
    /// Grace eligibility of ONE owner region (F10, Q-16 G-O, decided 2026-10-07): Grace belongs
    /// to the owner whose written rows contain the marked occurrence, and a marker is valid
    /// exactly when that occurrence becomes one of the owner's OWN inferred parameters — the
    /// one place its weight is consumed (Q7, <c>StaticStructureQueries.Inputs</c>, which sums the
    /// weights of the inferred names and applies <see cref="GraceMovement.Apply"/>). Eligibility never depends on whether the weight
    /// moves the name: a single own name, a name already at the boundary it points to, excess
    /// weight, a tie, a cancelled weight and the own/lifted boundary are saturation, not errors.
    /// Every other occurrence has no inferred parameter for the weight to attach to and is
    /// <see cref="DiagnosticCode.InvalidGraceMarker"/>: a name bound before collection (an
    /// explicit parameter or clause binder, a captured parameter, a visible property, a
    /// builtin, an opened name), a dot member that always resolves structurally, `.string`,
    /// and every occurrence on a CLOSED level, which infers nothing. Each region decides only
    /// its own rows: a nested brace block or property is an owner of its own with its own
    /// policy, whatever owner (a closed one included) encloses it.
    /// </summary>
    private enum GraceEffectPolicy
    {
        /// <summary>A body inferring its implicit signature: eligible exactly on the names it inferred.</summary>
        ImplicitSignature,

        /// <summary>A body under a closed explicit parameter list: nothing is inferred, so no marker of this level is eligible.</summary>
        ClosedExplicitList,

        /// <summary>
        /// The own level of a clause branch: its head is the branch's complete input
        /// specification, so nothing is inferred here and no marker in any row the branch
        /// WRITES — its output rows and its hoisted deconstruction right-hand sides alike
        /// (<see cref="AstHelpers.WrittenRows"/>, exactly the rows this region rewrites) — is
        /// eligible. Algorithms nested in the branch are ordinary owners with their own policy.
        /// </summary>
        ClosedBranch,
    }

    /// <summary>
    /// Reference-identity memo state for ONE open-target region
    /// (<see cref="ProcessOpenExprs"/> over one algorithm's open list). The region runs two
    /// distinct walks over the same nodes — <see cref="ProcessOpenExpr(Expr, ElaboratedPropertyScope, DiagnosticBag?, OpenWalkMemo)"/>
    /// (open-form rewriting) and <see cref="ProcessExpr"/>
    /// (transparent argument/capture rewriting) — with different results for the same node, so
    /// each keeps its own map; both contexts are constant for the region (the open-parent
    /// prelude scope, empty captured names, one diagnostics sink). The open walk's BLOCKS are not
    /// memoized here: a block written as an open target is one context per operation, so the run
    /// keeps them (<see cref="DetectionRun.OpenBlocks"/>, <see cref="DetectionRun.ProvisionalOpenBlocks"/>);
    /// the transparent walk keeps its own algorithm map, because it elaborates nested algorithms
    /// without the diagnostics sink.
    /// </summary>
    private sealed class OpenWalkMemo(DetectionRun run, FrontEndTraversalObservations? observations)
    {
        public readonly Dictionary<Expr, Expr> OpenRewrites = new(ReferenceEqualityComparer.Instance);

        public Dictionary<Expr, Expr>? TransparentRewrites;

        public Dictionary<Algorithm, Algorithm>? TransparentAlgorithms;

        public readonly DetectionRun Run = run;

        public readonly FrontEndTraversalObservations? Observations = observations;
    }

    /// <summary>
    /// Cheap elaboration of a synthetic assignment-deconstruction helper. The general
    /// <see cref="ProcessAlgorithm"/> path would rewrite the helper's output <see cref="Expr.Resolve"/>
    /// to an <see cref="Expr.Param"/> (the target is one of the helper's explicit captures), so this
    /// does exactly that and nothing else. The helper carries no free identifiers, no opens, and no
    /// nested algorithms, so no scope, param-name set, or pattern merge is needed — only the output
    /// rewrite. Every output slot of such a helper is a bare reference to a bound capture by
    /// construction (see <c>Parser.AddDeconstructionProperties</c>), so the rewrite is unconditional.
    /// </summary>
    private static Algorithm.User RewriteAssignmentDeconstructionHelperOutput(Algorithm.User helper)
    {
        var rewrittenOutput = new List<Expr>(helper.Output.Count);
        foreach (var expr in helper.Output)
            rewrittenOutput.Add(expr is Expr.Resolve resolve ? new Expr.Param(resolve.Name) { Span = expr.Span } : expr);
        return helper with { Output = rewrittenOutput };
    }

    private static IReadOnlyList<Expr> ProcessOpenExprs(
        IReadOnlyList<Expr> opens,
        ElaboratedPropertyScope parentScope,
        DiagnosticBag? diagnostics,
        FrontEndTraversalObservations? observations,
        DetectionRun run)
    {
        if (opens.Count == 0)
            return opens;

        // The detection's prelude scope is the chain root, since every chain of
        // this detection starts at the prelude scope DetectPrevalidated created.
        // Anchoring open-target processing on it (rather than allocating a second
        // prelude) also keeps the host-operation extended prelude — when one is
        // configured — in force for open targets.
        var openParentScope = parentScope.Root;
        var memo = new OpenWalkMemo(run, observations);
        var processed = new List<Expr>(opens.Count);
        foreach (var open in opens)
            processed.Add(ProcessOpenExpr(open, openParentScope, diagnostics, memo));
        return processed;
    }

    /// <summary>
    /// Static-open ownership (SYN-03 / F2): classifies the HEAD NAME of every open target in
    /// one algorithm's open list by THE owner walk
    /// (<see cref="ElaboratedScopeLookup.SelectOwnedDeclaration"/>) from the opening
    /// algorithm's own level outward, in the owner-walk order in which <see cref="ShouldRewriteAsParam"/>
    /// classifies every other bare-name occurrence. The head is the innermost name of a core open form —
    /// the bare name of <c>open Lib</c>, or <c>Root</c> in <c>open Root.Sub.Leaf</c>; every
    /// other form (an inline block, a capture, a spread, a call-like dot edge) has no lexical
    /// head and passes through unchanged to its own validation.
    ///
    /// <para><c>open</c> is STATIC, and the nearest established binding owns the name. When the
    /// walk selects a parameter — written, inferred, lifted, collecting, grouped, a branch
    /// binder, or any of these captured from an enclosing owner — that parameter owns the head,
    /// and a parameter cannot be opened: the head elaborates to <see cref="Expr.Param"/>, which
    /// is not an open form in either engine (<c>IsCoreOpenForm</c> / Lean
    /// <c>Expr.openForm?</c>), so no evaluation of the elaborated or recovery tree can reach a
    /// farther same-named declaration, and the front end reports
    /// <see cref="DiagnosticCode.OpenTargetIsParameter"/> at the head's own span. Nothing is
    /// evaluated dynamically and nothing searches farther outward: whether a farther
    /// <c>Lib</c> exists changes neither the verdict nor the report. The walk receives the
    /// CALLABLE bindings (<see cref="ParameterOwnership.CallableBindings"/>), so the never-called
    /// program root's phantom signature decides nothing here (see F1: a root name nothing
    /// resolves is reported by evaluation as the unresolved root input it is, not as a
    /// parameter that cannot be opened).</para>
    ///
    /// <para><paramref name="reclassifyParameterHeads"/> also verifies heads the INPUT already
    /// carries as <see cref="Expr.Param"/> (a host-built tree): a head the bindings own as a
    /// parameter is reported, and one they do not own is restored to an <see cref="Expr.Resolve"/>.
    /// The same region's second pass (after inference added names) passes <c>false</c>, so a head
    /// classified by the first pass is never reported twice within one run.</para>
    ///
    /// <para>Returns the same list instance when nothing changed. A shared open-target node
    /// reached twice within one list rewrites once and is reported once (reference-identity
    /// memo per region), and rewriting allocates only the rewritten spine: sharing outside the
    /// spine is preserved.</para>
    /// </summary>
    private static IReadOnlyList<Expr> ClassifyOpenTargetHeads(
        IReadOnlyList<Expr> opens,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        DiagnosticBag? diagnostics,
        DetectionRun run,
        bool reclassifyParameterHeads)
    {
        if (opens.Count == 0)
            return opens;

        var callableBindings = parameters.CallableBindings;
        List<Expr>? classified = null;
        Dictionary<Expr, Expr>? rewrites = null;
        for (var i = 0; i < opens.Count; i++)
        {
            var open = opens[i];
            var head = open.OpenTargetHead();
            // A new Expr variant must be classified here as a lexical open head or an
            // intentional no-head form (a skipped name-like head would be a bypass).
            string? headName = head switch
            {
                Expr.Resolve resolve => resolve.Name,
                Expr.Param parameter => reclassifyParameterHeads ? parameter.Name : null,

                // Intentional no-head forms: an inline algorithm or capture owns no lexical
                // head (inline targets are separate owner regions), an argument-bearing dot
                // edge, a spread, a join, a list, a literal, an operator form, a call, a
                // native call, and a Grace wrapper are never lexical heads — the parser and
                // open-form validation reject the illegal ones with their own diagnostics.
                Expr.AlgorithmExpr or Expr.Capture or Expr.DotCall or Expr.SequenceSpread
                    or Expr.ListLiteral or Expr.Call or Expr.Num
                    or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence
                    or Expr.NativeCall or Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index or Expr.Grace => null,
            };

            var rewritten = open;
            if (headName is not null)
            {
                // The membership test is a pure fast path of this walk: it can only select a
                // parameter for a name some level binds.
                var owner = parameters.Contains(headName)
                    ? ElaboratedScopeLookup.SelectOwnedDeclaration(scope, headName, callableBindings)
                    : OwnedDeclaration.None;
                var parameterOwned = owner.Kind == OwnedDeclarationKind.Parameter;

                if (parameterOwned)
                {
                    if (rewrites is null || !rewrites.TryGetValue(open, out var memoized))
                    {
                        if (head is Expr.Resolve)
                            rewritten = ReplaceOpenTargetHead(open, new Expr.Param(headName) { Span = head.Span });

                        if (diagnostics is not null)
                            diagnostics.Add(CreateOpenTargetIsParameterDiagnostic(open, headName, head.Span ?? open.Span ?? run.ImportSite));
                        // A loading clause's provisional text: a head its written binders own stays theirs whatever the modules
                        // hold (MOD-10).
                        else if (run.FixedVerdicts is { } fixedVerdicts && fixedVerdicts.Fixes(scope, headName,
                                     FixedVerdicts.NameRead.Binding, owned: owner))
                            fixedVerdicts.Diagnostics.Add(CreateOpenTargetIsParameterDiagnostic(open, headName, head.Span ?? open.Span ?? run.ImportSite));
                        if (opens.Count > 1)
                            (rewrites ??= new(ReferenceEqualityComparer.Instance))[open] = rewritten;
                    }
                    else
                    {
                        rewritten = memoized;
                    }
                }
                else if (head is Expr.Param)
                {
                    // A parameter head the input already carries (a host-built tree) that no
                    // binding owns: restore the lexical reference (same span) and let ordinary
                    // open resolution decide.
                    if (rewrites is null || !rewrites.TryGetValue(open, out var memoized))
                    {
                        rewritten = ReplaceOpenTargetHead(open, new Expr.Resolve(headName) { Span = head.Span });
                        if (opens.Count > 1)
                            (rewrites ??= new(ReferenceEqualityComparer.Instance))[open] = rewritten;
                    }
                    else
                    {
                        rewritten = memoized;
                    }
                }
            }

            if (classified is null && !ReferenceEquals(rewritten, open))
            {
                classified = new List<Expr>(opens.Count);
                for (var j = 0; j < i; j++)
                    classified.Add(opens[j]);
            }

            classified?.Add(rewritten);
        }

        return classified ?? opens;
    }

    /// <summary>
    /// Rebuilds the argumentless dot spine of <paramref name="open"/> over a new head,
    /// keeping every stored dot-edge fact (member span, fallback identity, span) and
    /// allocating only the spine. Iterative, mirroring <see cref="AstHelpers.OpenTargetHead(Expr)"/>.
    /// </summary>
    private static Expr ReplaceOpenTargetHead(Expr open, Expr newHead)
    {
        List<Expr.DotCall>? spine = null;
        while (open is Expr.DotCall { Args: null } dotCall)
        {
            (spine ??= []).Add(dotCall);
            open = dotCall.Target;
        }

        var rebuilt = newHead;
        if (spine is not null)
        {
            for (var i = spine.Count - 1; i >= 0; i--)
                rebuilt = spine[i] with { Target = rebuilt };
        }

        return rebuilt;
    }

    private static Diagnostic CreateOpenTargetIsParameterDiagnostic(Expr open, string headName, SourceSpan? span)
        => new(
            FormatOpenTargetIsParameter(Evaluator.OpenExprName(open), headName),
            DiagnosticSeverity.Error,
            span)
        {
            Code = DiagnosticCode.OpenTargetIsParameter,
        };

    /// <summary>
    /// Wording for <see cref="DiagnosticCode.OpenTargetIsParameter"/>: both facts the user
    /// needs — the name resolves to a parameter, and a parameter is not a static open target —
    /// plus the two repairs, in KatLang terms and without implementation vocabulary.
    /// </summary>
    private static DiagnosticMessage FormatOpenTargetIsParameter(string targetName, string headName)
        => DiagnosticMessage.JoinLines(
            targetName == headName
                ? $"Cannot open '{headName}': '{headName}' refers to a parameter, and a parameter cannot be used as an open target."
                : $"Cannot open '{targetName}': its first name '{headName}' refers to a parameter, and a parameter cannot be used as an open target.",
            $"'open' is resolved statically and never looks past the parameter for another declaration named '{headName}'. Open a declared algorithm instead, or access the parameter's members directly (for example {headName}.Member).");

    private static Expr ProcessOpenExpr(
        Expr expr,
        ElaboratedPropertyScope openParentScope,
        DiagnosticBag? diagnostics,
        OpenWalkMemo memo)
    {
        // DAG-safety: a shared node reference rewrites once per open-target region;
        // the memo returns the same rewritten node for every later reach, preserving
        // the input's sharing. Childless leaves skip the memo (they cannot multiply
        // paths and re-process in O(1)).
        if (!AstTraversalDagSafety.HasTraversableExprChildren(expr))
            return ProcessOpenExprCore(expr, openParentScope, diagnostics, memo);

        if (memo.OpenRewrites.TryGetValue(expr, out var rewritten))
            return rewritten;

        memo.Observations?.RecordDetectorRewriteExpansion();
        rewritten = ProcessOpenExprCore(expr, openParentScope, diagnostics, memo);
        memo.OpenRewrites[expr] = rewritten;
        return rewritten;
    }

    private static Expr ProcessOpenExprCore(
        Expr expr,
        ElaboratedPropertyScope openParentScope,
        DiagnosticBag? diagnostics,
        OpenWalkMemo memo)
    {
        FrontEndStack.Ensure();
        return expr switch
        {
            // An open target has no parameter inference to reorder, so a
            // grace annotation is meaningless here. The parser rejects and
            // unwraps written ones; a host-built tree is unwrapped the same
            // way so no Grace can survive elaboration in any position.
            Expr.Grace(var gracedTarget, _) => ProcessOpenExpr(gracedTarget, openParentScope, diagnostics, memo),

            Expr.AlgorithmExpr block => block with
            {
                Algorithm = ProcessSharedOpenAlgorithm(block.Algorithm, ImportSite.OfBlock(block), openParentScope, diagnostics, memo),
            },

            // A capture target owns no scope: its rows are processed in the
            // open-target parent scope (the pre-split transparent wrapper
            // added only an empty lookup level here).
            Expr.Capture capture => capture with
            {
                Body = new OutputBundle(
                    capture.Body.Select(row => ProcessExpr(row, openParentScope, memo)).ToList()),
            },

            // `with` keeps the stored dot-edge facts (member span). Open
            // targets are ordinary structural paths, so the fallback
            // identity is inert here, but the detector is the
            // normalization owner: every DotCall it emits carries an
            // EXPLICIT fallback (null is only a host-construction
            // shorthand for Resolve(Name)).
            Expr.DotCall dotCall => dotCall with
            {
                Target = ProcessOpenExpr(dotCall.Target, openParentScope, diagnostics, memo),
                Args = dotCall.Args is { } dotArgs
                    ? new OutputBundle(dotArgs.Select(argExpr => ProcessExpr(argExpr, openParentScope, memo)).ToList())
                    : null,
                LexicalFallback = ProcessOpenExpr(
                    dotCall.EffectiveLexicalFallback, openParentScope, diagnostics, memo),
            },

            Expr.SequenceSpread spread => spread with { Operand = ProcessOpenExpr(spread.Operand, openParentScope, diagnostics, memo) },

            Expr.ListLiteral list => list with { Items = list.Items.Select(item => ProcessOpenExpr(item, openParentScope, diagnostics, memo)).ToList() },

            Expr.Call call => call with
            {
                Function = ProcessOpenExpr(call.Function, openParentScope, diagnostics, memo),
                Args = new OutputBundle(call.Args.Select(argExpr => ProcessExpr(argExpr, openParentScope, memo)).ToList()),
            },

            // Operator forms are never valid open targets — open-form validation
            // rejects them (BadOpenForm) — but the PARSER still produces them in
            // diagnostic recovery trees (`open -~x`, `open ~x + 1`, `open ~x < 1`,
            // `open 1 + { ~k }`, `open x[~y]`). Their operands are ordinary values,
            // exactly like a capture's rows, so they take the transparent open-region
            // walk's own arms (this node is already memoized by ProcessOpenExpr; its
            // operands go through the memoized ProcessExpr): the node kind is kept
            // (the rejection is unchanged) while every written Grace is consumed,
            // nested blocks are elaborated, and dot-call fallbacks are normalized —
            // the post-elaboration contract (DotCallElaborationInvariant) holds for
            // recovery trees too.
            Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index => ProcessExprCore(expr, openParentScope, memo),

            // Intentional leaves: name/literal leaves carry no nested algorithm
            // to process (a bare Resolve IS the ordinary open-target form).
            Expr.Resolve or Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence
                or Expr.NativeCall => expr,
        };
    }

    /// <summary>
    /// Elaborates a prelude-rooted open target once per source object and reporting mode, across open lists.
    /// A materialization that inherits the completed definition receives its detected view.
    /// </summary>
    private static Algorithm ProcessSharedOpenAlgorithm(
        Algorithm algorithm,
        SourceSpan? importSite,
        ElaboratedPropertyScope openParentScope,
        DiagnosticBag? diagnostics,
        OpenWalkMemo memo)
    {
        var run = memo.Run;
        var blocks = diagnostics is null
            ? run.ProvisionalOpenBlocks ??= new(ReferenceEqualityComparer.Instance)
            : run.OpenBlocks;
        if (blocks.TryGetValue(algorithm, out var processedAlgorithm)) return processedAlgorithm;
        if (openParentScope.StaticContext?.Operation.InheritedOpenBlock(algorithm, StaticPublicationStage.Detected) is { } inherited)
            return inherited;

        using var site = run.EnterImportSite(importSite);
        processedAlgorithm = ProcessAlgorithm(algorithm, openParentScope, ParameterOwnership.Empty, diagnostics, memo.Observations, run);
        blocks.Add(algorithm, processedAlgorithm);
        return processedAlgorithm;
    }

    /// <summary>
    /// Processes a conditional branch body under the full-input-specification rule:
    /// - Pattern binder names are rewritten to <see cref="Expr.Param"/> (resolved via valEnv at runtime).
    /// - No other free identifiers become implicit parameters.
    /// - The branch body's <see cref="Algorithm.User.ParameterPatterns"/> list is empty.
    /// - The body's own `open` list is elaborated (branch-owned opens, PV-24:
    ///   ClauseFamilyOpenOwnershipTests), and nested algorithms within the body — brace blocks,
    ///   property values, and nested clause families alike — are processed normally.
    ///
    /// This enforces the invariant that conditional branch inputs come ONLY from the
    /// branch pattern. Free identifiers in the body that are not pattern-bound must
    /// resolve through ordinary lexical / property / open / builtin lookup.
    /// Any free identifier that would be an implicit parameter (not visible in any scope)
    /// is reported as a compile-time error.
    /// </summary>
    private static Algorithm ProcessConditionalBranchBody(
        Algorithm branchBody,
        ElaboratedPropertyScope parentScope,
        IReadOnlySet<string> binderNames,
        string branchName,
        ParameterOwnership capturedParameters,
        DiagnosticBag? diagnostics,
        FrontEndTraversalObservations? observations,
        DetectionRun run,
        Pattern? branchPattern = null)
        => branchBody is Algorithm.User && branchPattern is not null && run.SharedBodies?.Holds(branchBody) == true
            ? ProcessSharedBody(branchBody, parentScope, branchPattern,
                run.RegionNames.Names.With(NameSetInterner.Empty, binderNames), diagnostics, observations, run,
                () => ProcessBranchBody(branchBody, parentScope, binderNames, branchName, capturedParameters, diagnostics, observations, run, branchPattern))
            : ProcessBranchBody(branchBody, parentScope, binderNames, branchName, capturedParameters, diagnostics, observations, run, branchPattern);

    private static Algorithm ProcessBranchBody(
        Algorithm branchBody,
        ElaboratedPropertyScope parentScope,
        IReadOnlySet<string> binderNames,
        string branchName,
        ParameterOwnership capturedParameters,
        DiagnosticBag? diagnostics,
        FrontEndTraversalObservations? observations,
        DetectionRun run,
        Pattern? branchPattern)
    {
        // Builtins own no body payload. A host-built Conditional has no user rows, but
        // DOES own opens: elaborate those under this branch's binder ownership as usual.
        if (branchBody is Algorithm.Builtin)
            return branchBody;
        run.ObserveCancellation(observations, FrontEndCancellationCheckpoint.DetectorAlgorithm);

        // M4: one elaboration per (body, semantic region). A body shared by several families
        // — or a family reached from several parents of a shared host tree — is rewritten once
        // per distinct parent scope, binder set, captured set, and reporting mode; a later
        // reach reuses the rewritten body (sharing preserved in the output) and re-issues only
        // the closed-branch diagnostics, which are the one thing that names THIS family.
        //
        // The captured dimension stays the NAME SET even though ownership decisions also read
        // the owning LEVEL of each name: a scope level is allocated once per descent step and
        // every use of that instance carries the one ownership object built beside it, so the
        // parent scope — already in the key by reference identity — determines the owner map.
        // Two contexts that agree on the parent scope instance cannot disagree on owners.
        var regionKey = new BranchBodyRegionKey(
            branchBody,
            parentScope,
            run.BranchContexts.NamesId(binderNames),
            run.CapturedNamesId(capturedParameters, observations),
            ReportsDiagnostics: diagnostics is not null);
        var regions = run.BranchBodyRegions ??= new();
        if (regions.TryGetValue(regionKey, out var completedRegion))
        {
            ReplayUndeclaredNames(completedRegion, branchName, diagnostics);
            if (parentScope.StaticContext is { } shared)
            {
                var key = shared.Operation.ContextOf(shared.Key, branchBody, branchPattern);
                shared.Operation.Publish(key, StaticPublicationStage.Detected, completedRegion.Rewritten);
                // A provisional walk: what resolution will alias here is retracted with the rest of a provisional frame.
                if (diagnostics is null && completedRegion.Context is { } processed)
                    shared.Operation.RecordProvisionalReach(key, processed);
            }
            return completedRegion.Rewritten;
        }

        observations?.RecordDetectorBranchBodyRegionExpansion();

        // A branch body owns its `open` list exactly like every other algorithm body, so its
        // targets are elaborated here — an inline open block's members get their own
        // parameter detection — and the body scope is created over the PROCESSED opens,
        // exactly as ProcessAlgorithm does for ordinary bodies.
        var newOpens = ProcessOpenExprs(branchBody.Opens, parentScope, diagnostics, observations, run);
        Algorithm bodyWithProcessedOpens = branchBody switch
        {
            Algorithm.User user => user with { Opens = newOpens },
            Algorithm.Conditional conditional => conditional with { Opens = newOpens },
            Algorithm.Alias alias => alias with { Opens = newOpens },
            Algorithm.Builtin => branchBody,
        };
        var bodyScope = CreateStructuralScope(branchBody, bodyWithProcessedOpens, parentScope, branchPattern);

        // The branch's pattern binders are owned by the branch BODY level, exactly like an
        // ordinary algorithm's parameters are owned by its own level. In invalid same-owner
        // collisions, recovery selects the binder for direct and nested references alike;
        // declaration validity is checked after signature completion.
        var bodyParameters = capturedParameters.Extend(bodyScope, binderNames, observations: observations);

        // Static-open ownership (F2): a branch body's own open heads are classified against
        // its binders and captured ancestor parameters exactly like an ordinary body's (see
        // ProcessAlgorithm); a branch body infers nothing, so this is its only pass.
        var ownedOpens = ClassifyOpenTargetHeads(
            newOpens, bodyScope, bodyParameters, diagnostics, run, reclassifyParameterHeads: true);
        if (!ReferenceEquals(ownedOpens, newOpens))
        {
            newOpens = ownedOpens;
            bodyWithProcessedOpens = bodyWithProcessedOpens switch
            {
                Algorithm.User user => user with { Opens = newOpens },
                Algorithm.Conditional conditional => conditional with { Opens = newOpens },
                Algorithm.Alias alias => alias with { Opens = newOpens },
                Algorithm.Builtin => bodyWithProcessedOpens,
            };
            bodyScope = CreateStructuralScope(branchBody, bodyWithProcessedOpens, parentScope, branchPattern);
            bodyParameters = capturedParameters.Extend(bodyScope, binderNames, observations: observations);
        }

        // A branch body's bindings, for the static structure chase (see ProcessUserAlgorithm).
        bodyScope.ParameterBindings = bodyParameters;

        // A Conditional used as the body is still a family value, not a user body.
        // Preserve its branches; only its legitimately owned opens required processing.
        if (bodyWithProcessedOpens is not Algorithm.User body)
        {
            regions[regionKey] = new BranchBodyRegion(bodyWithProcessedOpens, null);
            return bodyWithProcessedOpens;
        }

        // Every row this branch body WRITES, hoisted deconstruction right-hand sides
        // included (see WrittenRows): they obey the same full-input-specification rule.
        var writtenRows = AstHelpers.WrittenRows(body);

        // Detect free identifiers that would be implicit parameters — these are
        // forbidden in conditional branch bodies (full-input-specification rule). A check that
        // waits for implicit-argument resolution (DeferredUndeclaredNames) keeps its place here.
        List<UndeclaredName>? undeclaredNames = null;
        DeferredUndeclaredNames? deferredNames = null;
        if (diagnostics is not null)
        {
            undeclaredNames = CollectUndeclaredNames(writtenRows, bodyScope, bodyParameters, run, observations, out var provisional);
            if (provisional is not null)
            {
                deferredNames = new DeferredUndeclaredNames(writtenRows, bodyScope, bodyParameters, run, observations, provisional);
                deferredNames.AddTarget(diagnostics, branchName);
            }

            foreach (var undeclared in undeclaredNames)
                ReportUndeclaredName(diagnostics, undeclared, branchName);
        }
        else if (run.FixedVerdicts is { } fixedVerdicts)
            ReportFixedUndeclaredNames(fixedVerdicts, writtenRows, bodyScope, bodyParameters, run, observations, branchName);

        // Process nested properties normally. As in ProcessAlgorithm's property loop,
        // non-conditional values share one constant context across this branch body
        // (body scope, captured names, diagnostics sink), so a value algorithm referenced
        // by several properties must be processed once and stay shared. Conditional values
        // remain occurrence-specific because their branch diagnostics cite prop.Name.
        Dictionary<Algorithm, Algorithm>? processedSharedValues =
            body.Properties.Count > 1 ? new(ReferenceEqualityComparer.Instance) : null;
        // The allocation trim of ProcessUserAlgorithm (AstHelpers.SharesEmptyPropertyList).
        var newProperties = AstHelpers.SharesEmptyPropertyList(body) ? null : new List<Property>(body.Properties.Count);
        foreach (var prop in body.Properties)
        {
            run.ObserveCancellation(observations, FrontEndCancellationCheckpoint.DetectorRow);
            Algorithm processedProp;
            if (prop.Value is Algorithm.User { IsAssignmentDeconstructionSource: true })
            {
                // Hoisted deconstruction right-hand side: collected with the body's rows
                // above and rewritten with them below (see WrittenRows).
                newProperties!.Add(prop);
                continue;
            }

            if (prop.Value is Algorithm.Conditional nestedCondAlg)
            {
                processedProp = ProcessConditionalProperty(
                    nestedCondAlg, prop.Name, bodyScope, bodyParameters, diagnostics, observations, run);
            }
            else if (processedSharedValues is null)
            {
                using var importSite = run.EnterImportSite(ImportSite.OfProperty(prop));
                processedProp = ProcessAlgorithm(
                    prop.Value,
                    bodyScope,
                    bodyParameters,
                    diagnostics,
                    observations,
                    run);
            }
            else if (!processedSharedValues.TryGetValue(prop.Value, out processedProp!))
            {
                using var importSite = run.EnterImportSite(ImportSite.OfProperty(prop));
                processedProp = ProcessAlgorithm(
                    prop.Value,
                    bodyScope,
                    bodyParameters,
                    diagnostics,
                    observations,
                    run);
                processedSharedValues[prop.Value] = processedProp;
            }

            newProperties!.Add(prop.WithValue(processedProp));
        }

        // The shared owner walk selects both branch binders and ancestor parameters.
        // Process nested blocks/calls normally for their own parameter detection.
        // ONE reference memo spans the branch body's rows (constant rewrite context). The
        // branch's own level is CLOSED for Grace (Q-16 G-O): its head is the complete input
        // specification, so a marker in any row it writes is reported here — its binders
        // owned by THIS level (bodyScope) — while a brace block or property nested in the
        // branch is an ordinary owner judged by its own region.
        var rewriteMemo = new RewriteWalkMemo(
            run, observations, diagnostics, GraceEffectPolicy.ClosedBranch, level: bodyScope);
        var rewrittenOutput = new List<Expr>(body.Output.Count);
        foreach (var expr in body.Output)
        {
            run.ObserveCancellation(observations, FrontEndCancellationCheckpoint.DetectorRow);
            rewrittenOutput.Add(RewriteParams(expr, bodyScope, bodyParameters, rewriteMemo));
        }
        if (newProperties is not null)
        {
            AstHelpers.RewriteDeconstructionSourceRows(
                body, newProperties, expr => RewriteParams(expr, bodyScope, bodyParameters, rewriteMemo),
                (source, view) => bodyScope.StaticContext!.Operation.Publish(
                    bodyScope.StaticContext.Operation.ContextOf(bodyScope.StaticContext.Key, source), StaticPublicationStage.Detected, view),
                identify: run.Identify);
        }

        var rewritten = run.Identify(branchBody, body with
        {
            ParameterPatterns = [],  // No implicit params — bindings come from pattern matching
            Properties = (IReadOnlyList<Property>?)newProperties ?? Array.Empty<Property>(),
            Output = rewrittenOutput,
        });
        if (bodyScope.StaticContext is { } context)
            context.Operation.Publish(context.Key, StaticPublicationStage.Detected, rewritten);
        // Admitted only after the whole body completed (the structural preflight guarantees
        // acyclic inputs, so the body can never be reached again while in flight).
        regions[regionKey] = new BranchBodyRegion(rewritten, undeclaredNames) { DeferredNames = deferredNames, Context = bodyScope.StaticContext?.Key };
        return rewritten;
    }

    /// <summary>
    /// Re-issues a completed region's closed-branch diagnostics for a further family that
    /// shares the body: same identifiers, same spans, worded with THIS family's name — so
    /// diagnostic multiplicity per family is exactly what elaborating the body again would
    /// produce, without re-walking it, and independent of which family was reached first. A
    /// check that waits for implicit-argument resolution keeps a place here for this family too.
    /// </summary>
    private static void ReplayUndeclaredNames(BranchBodyRegion region, string branchName, DiagnosticBag? diagnostics)
    {
        if (diagnostics is null || region.UndeclaredNames is null)
            return;

        region.DeferredNames?.AddTarget(diagnostics, branchName);
        foreach (var undeclared in region.UndeclaredNames)
            ReportUndeclaredName(diagnostics, undeclared, branchName);
    }

    /// <summary>
    /// One free name of a CLOSED body — a closed explicit parameter list or a clause-branch body —
    /// in first-occurrence order: its first written occurrence (null inside imported content, which
    /// is reported at the import site) and, when that occurrence is the member token of a dot edge
    /// whose MUST-selected fallback name the check charged (Q-75 F-A), the edge — so the report
    /// reads as the call the edge IS — with the near-member suggestion context of a statically
    /// known receiver that declares members (captured only; evaluated when the report is stored).
    /// </summary>
    private sealed record UndeclaredName(
        string Name,
        SourceSpan? Span,
        Expr.DotCall? MemberOf,
        SuggestionQuery? MemberSuggestion);

    /// <summary>
    /// The free names a closed body uses (DeclaredNameCheck: every written name nothing binds, and
    /// every MUST-selected dot fallback name — Q-75 F-A), each with its first occurrence found in
    /// ONE walk; an occurrence inside imported content has none and is reported at the import site.
    /// A body with a fallback the runtime receiver decides (MAY) whose name the check could charge is
    /// checked only once implicit-argument resolution decided that miss: <paramref name="deferred"/> is
    /// then set, with no names (<see cref="DeferredUndeclaredNames"/>), unless
    /// <paramref name="certainMisses"/> gives the decided verdicts — the check made again with them.
    /// With <paramref name="fixedVerdicts"/> (a loading clause's provisional text, <see cref="ReportFixedUndeclaredNames"/>)
    /// only the uses no module of the clause can change count, and only the names no module can bind: every other use and
    /// name is left out before anything is ordered, positioned, worded or given a suggestion.
    /// </summary>
    private static List<UndeclaredName> CollectUndeclaredNames(
        IReadOnlyList<Expr> rows,
        ElaboratedPropertyScope scope,
        ParameterOwnership boundParameters,
        DetectionRun run,
        FrontEndTraversalObservations? observations,
        out List<Expr.DotCall>? deferred,
        IReadOnlySet<Expr.DotCall>? certainMisses = null,
        FixedVerdicts? fixedVerdicts = null)
    {
        deferred = null;
        var freeNames = new HashSet<string>();
        var freeOrder = new List<string>();
        var memo = new FreeNameWalkMemo(observations) { CertainMisses = certainMisses, FixedVerdicts = fixedVerdicts };
        CollectFreeParams(
            rows, scope, boundParameters, freeNames, freeOrder,
            FreeNameCollection.DeclaredNameCheck,
            recorder: null,
            memo);
        if (memo.ProvisionalFallbacks is { } provisional && HasCheckableFallbackName(provisional, scope, boundParameters, observations))
        {
            deferred = provisional;
            return [];
        }

        if (fixedVerdicts is not null)
            freeOrder.RemoveAll(name => !fixedVerdicts.Fixes(scope, name, FixedVerdicts.NameRead.Unbound));

        var undeclared = new List<UndeclaredName>(freeOrder.Count);
        if (freeOrder.Count == 0)
            return undeclared;

        var firstOccurrences = FindFirstResolveSpans(rows, freeOrder, observations, memo.CheckedFallbacks);
        var suggestionAttempts = 0;
        foreach (var freeName in freeOrder)
        {
            if (!firstOccurrences.TryGetValue(freeName, out var occurrence))
            {
                undeclared.Add(new UndeclaredName(freeName, run.ImportSite, MemberOf: null, MemberSuggestion: null));
                continue;
            }

            SuggestionQuery? memberSuggestion = null;
            if (occurrence.MemberOf is { } edge
                && memo.CheckedFallbacks![edge].Receiver is { Kind: StaticStructuralMemberProviderKind.KnownAlgorithm, Algorithm: { Properties.Count: > 0 } receiver }
                && suggestionAttempts++ < MaxClosedBodySuggestionAttempts)
            {
                // A receiver that declares members makes the edge an apparent member access: the
                // correction is searched among its own members only (NameSuggestions). Only the
                // candidate context is captured; the suggestion is evaluated when the report is stored.
                var receiverExpr = edge.Target.UnwrapGraceOperand();
                memberSuggestion = run.SuggestionContexts(observations).Capture(
                    freeName,
                    scope,
                    boundParameters,
                    DotMemberSuggestionReceiver(receiver, receiverExpr, ExprNameRenderer.RenderDotReceiver(receiverExpr)));
            }

            undeclared.Add(new UndeclaredName(freeName, occurrence.Span, occurrence.MemberOf, memberSuggestion));
        }

        return undeclared;
    }

    /// <summary>
    /// The suggestion work bound of one closed-body check, as the inferred-parameter recorder's: a
    /// body with more undeclared member names than this offers no further suggestion.
    /// </summary>
    private const int MaxClosedBodySuggestionAttempts = NameSuggestions.MaxSuggestionsPerBody;

    /// <summary>
    /// Whether one of the fallbacks a closed body's check left to the runtime receiver (MAY) names something the check
    /// would charge were its miss certain — a fallback name nothing binds here: the body's check must then wait for
    /// implicit-argument resolution to decide those misses (<see cref="DeferredUndeclaredNames"/>), because where and in
    /// which order its names are reported depends on which of them it finds certain.
    /// </summary>
    private static bool HasCheckableFallbackName(
        List<Expr.DotCall> edges,
        ElaboratedPropertyScope scope,
        ParameterOwnership boundParameters,
        FrontEndTraversalObservations? observations)
    {
        foreach (var edge in edges)
        {
            if (edge.EffectiveLexicalFallback.UnwrapGraceOperand() is not Expr.Resolve)
                continue;
            var probeOrder = new List<string>();
            CollectFreeParams(
                edge.EffectiveLexicalFallback, scope, boundParameters, new HashSet<string>(), probeOrder,
                FreeNameCollection.DeclaredNameCheck, recorder: null, new FreeNameWalkMemo(observations));
            if (probeOrder.Count > 0)
                return true;
        }

        return false;
    }

    /// <summary>
    /// The closed-body check (Q-75 F-A) of a body whose names depend on misses only implicit-argument resolution decides
    /// (M4★: a fallback on a receiver whose structure the parameters inference and lifting leave it decide —
    /// <see cref="ProvisionalMiss"/>). The whole check waits: once resolution has processed every body, it is made again
    /// — the very <see cref="CollectUndeclaredNames"/> walk, with each such miss checked as a MUST-selected one when the
    /// processed receiver certainly lacks the member, and not at all otherwise — and reported where detection would have
    /// reported it (one place per family that shares a clause-branch body, <see cref="AddTarget"/>), so its names, their
    /// order, positions and wording are what a certain miss gives whatever order resolution processed the bodies in.
    /// </summary>
    private sealed class DeferredUndeclaredNames
    {
        private readonly IReadOnlyList<Expr> _rows;
        private readonly ElaboratedPropertyScope _scope;
        private readonly ParameterOwnership _boundParameters;
        private readonly DetectionRun _run;
        private readonly FrontEndTraversalObservations? _observations;
        private readonly SourceSpan? _importSite;
        private readonly List<Expr.DotCall> _provisional;
        private readonly List<(DiagnosticBag Diagnostics, DiagnosticAnchor Anchor, string? BranchName)> _targets = [];

        public DeferredUndeclaredNames(
            IReadOnlyList<Expr> rows,
            ElaboratedPropertyScope scope,
            ParameterOwnership boundParameters,
            DetectionRun run,
            FrontEndTraversalObservations? observations,
            List<Expr.DotCall> provisional)
        {
            _rows = rows;
            _scope = scope;
            _boundParameters = boundParameters;
            _run = run;
            _observations = observations;
            _importSite = run.ImportSite;
            _provisional = provisional;
            Check = new DeferredFallbackCheck(Commit);
            foreach (var edge in provisional)
                run.ProvisionalMissOf(edge, scope).Depend(Check);
        }

        public DeferredFallbackCheck Check { get; }

        /// <summary>Reports the check at the place reserved now in <paramref name="diagnostics"/>, worded for the family named <paramref name="branchName"/> (null for an explicit list).</summary>
        public void AddTarget(DiagnosticBag diagnostics, string? branchName) => _targets.Add((diagnostics, diagnostics.ReserveAnchor(), branchName));

        private void Commit()
        {
            var certain = new HashSet<Expr.DotCall>(ReferenceEqualityComparer.Instance);
            foreach (var edge in _provisional)
            {
                if (_run.ProvisionalMissOf(edge, _scope).IsCertain)
                    certain.Add(edge);
            }

            var saved = _run.ImportSite;
            _run.ImportSite = _importSite;
            List<UndeclaredName> names;
            try
            {
                names = CollectUndeclaredNames(_rows, _scope, _boundParameters, _run, _observations, out _, certain);
            }
            finally
            {
                _run.ImportSite = saved;
            }

            foreach (var (diagnostics, anchor, branchName) in _targets)
            {
                using var place = diagnostics.InsertingAt(anchor);
                foreach (var undeclared in names)
                    ReportUndeclaredName(diagnostics, undeclared, branchName);
            }
        }
    }

    /// <summary>
    /// Reports one undeclared name of a closed explicit list (<paramref name="branchName"/> null) or
    /// of a clause branch, with the ONE public code <see cref="DiagnosticCode.UndeclaredIdentifier"/>;
    /// the message is formatted only when the diagnostic is stored.
    /// </summary>
    private static void ReportUndeclaredName(DiagnosticBag diagnostics, UndeclaredName undeclared, string? branchName)
        => diagnostics.Report(
            DiagnosticCode.UndeclaredIdentifier,
            undeclared.Span,
            (undeclared, branchName),
            static state => FormatUndeclaredName(state.undeclared, state.branchName));

    // The family's name is echoed once per undeclared reference in its branches, so it is
    // bounded like every name a diagnostic repeats (ExprNameRenderer.BoundName).
    private static DiagnosticMessage FormatUndeclaredName(UndeclaredName undeclared, string? branchName)
    {
        var name = ExprNameRenderer.BoundName(undeclared.Name);
        var remedy = branchName is null
            ? "Explicit parameter lists are closed. Declare the parameter explicitly or define a visible property/opened name."
            : "If you want to use a parameter, declare it in the pattern, for example: `A(y) = y`.";
        if (undeclared.MemberOf is not { } edge)
        {
            return DiagnosticMessage.JoinLines(
                branchName is null
                    ? $"Identifier '{undeclared.Name}' is used in an explicitly parameterized algorithm, but it is not declared in the parameter list."
                    : $"Identifier '{name}' is used in conditional branch '{ExprNameRenderer.BoundName(branchName)}', but it is not declared in the branch pattern.",
                remedy);
        }

        // Q-75 F-A: a MUST-selected fallback is the written call `F(R, args)`, so the report
        // explains the edge as that call (G-24's receiver-aware clause) and names the binding the
        // call's callee lacks. The receiver is rendered as the call's first argument; written
        // arguments are elided like every rendered call interior (`(...)`).
        var receiver = edge.Target.UnwrapGraceOperand();
        var edgeText = ExprNameRenderer.Render(new Expr.DotCall(receiver, edge.Name, edge.Args), ExprNameMode.Open);
        var callText = $"{name}({ExprNameRenderer.Render(receiver, ExprNameMode.DiagnosticName)}{(edge.Args is { Count: > 0 } ? ", ..." : string.Empty)})";
        var missing = branchName is null
            ? $"'{name}' is not declared in the explicit parameter list or otherwise visible here."
            : $"'{name}' is not declared in the pattern of conditional branch '{ExprNameRenderer.BoundName(branchName)}' or otherwise visible here.";
        var lines = new List<string>(3)
        {
            $"{KatLangError.FormatDotMemberNotFound(name, ExprNameRenderer.RenderDotReceiver(receiver))}, so `{edgeText}` is the call `{callText}`; {missing}",
            remedy,
        };
        if (undeclared.MemberSuggestion?.Evaluate()?.EligibleName is { } suggestion)
            lines.Add($"Did you mean '{suggestion}'?");
        return DiagnosticMessage.JoinLines(lines);
    }

    private static void ReportUndeclaredExplicitParameterNames(
        IReadOnlyList<Expr> output,
        ElaboratedPropertyScope scope,
        ParameterOwnership boundParameters,
        DiagnosticBag? diagnostics,
        DetectionRun run,
        FrontEndTraversalObservations? observations = null)
    {
        if (diagnostics is null)
        {
            if (run.FixedVerdicts is { } fixedVerdicts)
                ReportFixedUndeclaredNames(fixedVerdicts, output, scope, boundParameters, run, observations, branchName: null);
            return;
        }

        // An occurrence the document wrote is reported at its span (every name's first one found
        // in one walk); one inside imported content at the import site. A check that waits for
        // implicit-argument resolution (DeferredUndeclaredNames) keeps its place here.
        var undeclaredNames = CollectUndeclaredNames(output, scope, boundParameters, run, observations, out var provisional);
        if (provisional is not null)
            new DeferredUndeclaredNames(output, scope, boundParameters, run, observations, provisional).AddTarget(diagnostics, branchName: null);
        foreach (var undeclared in undeclaredNames)
            ReportUndeclaredName(diagnostics, undeclared, branchName: null);
    }

    /// <summary>
    /// The closed-body check of a loading clause's provisional text (MOD-10, <see cref="FixedVerdicts"/>): a free name is
    /// reported before the clause is selected, once, at its first use that is certain whatever the clause's modules hold
    /// (owner decision of 2026-12-28). A use is certain when it needs a lexical lookup and the lookup finds nothing under
    /// every module: no level it consults holds an <c>open</c> that may be a module's, and no list inferred around the body
    /// can gain the name. A bare use always needs the lookup. A dot edge needs it when no module can change its miss
    /// (<see cref="FixedVerdicts.FixesMiss"/>). An edge whose miss only implicit-argument resolution decides
    /// (<see cref="DeferredUndeclaredNames"/>) is never certain here: that resolution is provisional for this text, and its
    /// decision would be read after the provisional resolution ended, where an undecided fact is a defect.
    /// <para>The walk leaves the uncertain uses out before it orders the names. So such an edge gives a name no place,
    /// position, wording or suggestion, and holds back no later certain use, in imported content as in the document's own.
    /// A name with no certain use waits for the clause's selection, whose check starts again from the loaded text.</para>
    /// </summary>
    private static void ReportFixedUndeclaredNames(FixedVerdicts fixedVerdicts, IReadOnlyList<Expr> rows,
        ElaboratedPropertyScope scope, ParameterOwnership boundParameters, DetectionRun run,
        FrontEndTraversalObservations? observations, string? branchName)
    {
        foreach (var undeclared in CollectUndeclaredNames(rows, scope, boundParameters, run, observations, out _, fixedVerdicts: fixedVerdicts))
            ReportUndeclaredName(fixedVerdicts.Diagnostics, undeclared, branchName);
    }

    /// <summary>
    /// The purpose a free-name collection serves — the two purposes act on
    /// DIFFERENT dependency strengths for a dot edge's lexical fallback
    /// (<see cref="CollectsFallbackName"/>):
    /// <list type="bullet">
    /// <item><see cref="ImplicitSignature"/> constructs an implicit
    /// parameter list, a MAY-selection question: whenever the fallback CAN be
    /// selected at runtime, its callable identity must be representable in
    /// the signature, so the fallback name participates (see
    /// <see cref="LexicalFallbackSelection"/>).</item>
    /// <item><see cref="DeclaredNameCheck"/> REJECTS programs (the closed
    /// explicit-parameter-list rule and the conditional-branch
    /// full-input-specification rule), so it charges only the names the body
    /// DEFINITELY uses (Q-75 F-A): a MUST-selected fallback is the written call
    /// `F(R, args)` (DOT-03) and its name is checked exactly like that call's
    /// callee name (`Get(obj) = 5.size` is `UndeclaredIdentifier` like
    /// `Get(obj) = size(5)`), while a MAY-selected fallback name is not a definite
    /// dependency — the program stays runtime-valid through the structural arm
    /// (`Get(obj) = obj.size` with a member-bearing runtime receiver never
    /// selects the fallback) — so charging it would reject working programs.</item>
    /// </list>
    /// </summary>
    private enum FreeNameCollection
    {
        ImplicitSignature,
        DeclaredNameCheck,
    }

    /// <summary>
    /// Whether a dot edge's fallback NAME is collected under <paramref name="mode"/>, given the
    /// edge's lexical-fallback selection: an inferred signature represents every fallback that
    /// MAY be selected (<see cref="LexicalFallbackSelection.Conditional"/> or
    /// <see cref="LexicalFallbackSelection.Always"/>); a closed explicit list or a clause-branch
    /// body checks the name exactly when the fallback MUST be selected
    /// (<see cref="LexicalFallbackSelection.Always"/>; Q-75 F-A). A NEVER-selected edge has no
    /// fallback name in either mode.
    /// </summary>
    private static bool CollectsFallbackName(FreeNameCollection mode, LexicalFallbackSelection selection)
        => mode == FreeNameCollection.ImplicitSignature
            ? selection != LexicalFallbackSelection.Never
            : selection == LexicalFallbackSelection.Always;

    /// <summary>
    /// Whether a closed body's check charges the fallback name <paramref name="edge"/> certainly selects, recording the edge as
    /// the name's occurrence when it does. In a loading clause's provisional text it charges the name only when no module of the
    /// clause can change that miss (MOD-10, <see cref="ReportFixedUndeclaredNames"/>). The question is put for a name nothing
    /// binds, since no other name is ever reported, so an ordinary extension call costs nothing.
    /// </summary>
    private static bool ChecksFallback(
        Expr.DotCall edge,
        StaticStructuralMemberProvider receiver,
        bool isCallee,
        ElaboratedPropertyScope scope,
        FreeNameWalkMemo memo)
    {
        if (memo.FixedVerdicts is { } fixedVerdicts)
        {
            if (edge.EffectiveLexicalFallback.UnwrapGraceOperand() is Expr.Resolve(var name) && IsBoundName(name, scope))
                return false;
            var receivers = memo.FixedMissReceivers ??= new(ReferenceEqualityComparer.Instance);
            if (!receivers.TryGetValue(edge.Target, out var fixedMiss))
                receivers.Add(edge.Target, fixedMiss = fixedVerdicts.FixesMiss(scope, edge.Target));
            if (!fixedMiss) return false;
        }

        memo.RecordCheckedFallback(edge, receiver, isCallee);
        return true;
    }

    /// <summary>Reads the operation's Q7 signature, retaining occurrence provenance in written order.</summary>
    private static ImplicitParameterOccurrenceRecorder CollectOwnInputs(
        IReadOnlyList<Expr> writtenRows, ElaboratedPropertyScope scope, ParameterOwnership boundParameters,
        IReadOnlyList<string> writtenParameters, HashSet<string> paramNames, List<string> paramOrder,
        DetectionRun run, FrontEndTraversalObservations? observations, DiagnosticBag? diagnosticSink)
        => CollectStructuralInputs(writtenRows, scope, boundParameters, writtenParameters, paramNames, paramOrder,
            run, observations, scope.StaticContext
                ?? throw new InvalidOperationException("Inference requires the shared structural operation."), diagnosticSink);

    /// <summary>One collection pass of an inferring body's own inputs (<see cref="CollectOwnInputs"/>).</summary>
    private static ImplicitParameterOccurrenceRecorder CollectInputPass(
        IReadOnlyList<Expr> writtenRows,
        ElaboratedPropertyScope scope,
        ParameterOwnership boundParameters,
        HashSet<string> paramNames,
        List<string> paramOrder,
        DetectionRun run,
        FrontEndTraversalObservations? observations)
    {
        var recorder = new ImplicitParameterOccurrenceRecorder(scope, boundParameters, run.SuggestionContexts(observations));
        CollectFreeParams(
            writtenRows, scope, boundParameters, paramNames, paramOrder,
            FreeNameCollection.ImplicitSignature,
            recorder,
            new FreeNameWalkMemo(observations));
        return recorder;
    }

    /// <summary>
    /// Collects identifiers that are free (not defined as properties in any visible scope).
    /// Preserves order of first appearance.
    /// </summary>
    private static void CollectFreeParams(
        IReadOnlyList<Expr> exprs,
        ElaboratedPropertyScope scope,
        ParameterOwnership boundParameters,
        HashSet<string> paramNames,
        List<string> paramOrder,
        FreeNameCollection mode,
        ImplicitParameterOccurrenceRecorder? recorder,
        FreeNameWalkMemo memo)
    {
        foreach (var expr in exprs)
            CollectFreeParams(expr, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
    }

    private static void CollectFreeParams(
        Expr expr,
        ElaboratedPropertyScope scope,
        ParameterOwnership boundParameters,
        HashSet<string> paramNames,
        List<string> paramOrder,
        FreeNameCollection mode,
        ImplicitParameterOccurrenceRecorder? recorder,
        FreeNameWalkMemo memo)
    {
        // DAG-safety: a shared node reference is expanded once per collection walk. Every
        // contribution of a completed subtree is idempotent (name sets, first-occurrence order
        // and provenance all dedup by name), so a later reach adds nothing — exactly what walking
        // the equivalent duplicated tree would add (Grace weight is Q7's, FreeNameWalkMemo).
        // Childless leaves skip the memo (O(1) each).
        if (!AstTraversalDagSafety.HasTraversableExprChildren(expr))
        {
            CollectFreeParamsCore(expr, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
            return;
        }

        if (memo.Completed.Contains(expr))
            return;

        memo.Observations?.RecordDetectorCollectExpansion();
        CollectFreeParamsCore(expr, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
        memo.Completed.Add(expr);
    }

    private static void CollectFreeParamsCore(
        Expr expr,
        ElaboratedPropertyScope scope,
        ParameterOwnership boundParameters,
        HashSet<string> paramNames,
        List<string> paramOrder,
        FreeNameCollection mode,
        ImplicitParameterOccurrenceRecorder? recorder,
        FreeNameWalkMemo memo)
    {
        FrontEndStack.Ensure();
        switch (expr)
        {
            case Expr.Grace(var graceOperand, _):
            {
                // Grace decorates exactly ONE bare name occurrence; stacked wrappers
                // (`a~~.t` is ordinary postfix Grace with weight +2) decorate the same
                // one. The occurrence is collected like the bare name it marks: its
                // weight is summed and applied by Q7 (StaticStructureQueries.Inputs),
                // never here. Grace never distributes a weight through a compound
                // expression: source validation rejects complex operands, and a
                // host-built one is collected for its names, with no weight in Q7.
                var gracedCore = graceOperand.UnwrapGraceOperand();

                if (gracedCore is Expr.Resolve(var gracedName))
                {
                    if (CollectsStructuralName(gracedName, scope, mode) && gracedName.Length > 0)
                    {
                        if (paramNames.Add(gracedName))
                        {
                            paramOrder.Add(gracedName);
                            recorder?.RecordFirstOccurrence(gracedName, gracedCore);
                        }
                    }
                }
                else
                {
                    CollectFreeParams(gracedCore, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                }

                break;
            }

            case Expr.Resolve(var name):
                if (CollectsStructuralName(name, scope, mode) && name.Length > 0)
                {
                    if (paramNames.Add(name))
                    {
                        paramOrder.Add(name);
                        recorder?.RecordFirstOccurrence(name, expr);
                    }
                }
                break;

            case Expr.Binary(_, var left, var right):
                CollectFreeParams(left, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                CollectFreeParams(right, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            case Expr.Comparison(var first, var links):
                CollectFreeParams(first, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                foreach (var link in links)
                    CollectFreeParams(link.Operand, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            case Expr.Unary(_, var operand):
                CollectFreeParams(operand, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            case Expr.Index(var target, var selectors):
                // Occurrence order: the receiver, then each selector slot as written.
                CollectFreeParams(target, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                foreach (var selector in selectors)
                    CollectFreeParams(selector, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            case Expr.SequenceSpread(var operand):
                CollectFreeParams(operand, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            case Expr.ListLiteral(var items):
                // List-literal elements are transparent to the enclosing
                // parameter scope, like spread operands.
                foreach (var item in items)
                    CollectFreeParams(item, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            case Expr.DotCall dotCall:
                // Occurrence order is the language's ordinary semantic source
                // order: receiver, member, then written arguments. The member
                // spelling contributes a free-name occurrence through the
                // stored lexical-fallback identity only when that fallback MAY
                // be selected at runtime. This participation question is
                // independent of runtime fallback invocation, which later calls
                // `t(receiver, args...)`; executable argument assembly does not
                // reorder the enclosing algorithm's signature. Thus `a.t(b)`
                // contributes `a, t, b`, while the direct call `t(a)` keeps its
                // own source order `t, a`.
                //
                // A MARKED EXTENSION EDGE (declaration-level output spreading, D1) is no dot edge
                // here: `A(x, y).F(3)` with `A` marked IS the call `F(A(x, y)*, 3)`, exactly what the
                // parser builds for the written `A(x, y)*.F(3)`, so it contributes the call's order:
                // the callee `F`, then the receiver, then the written arguments. Both purposes read that
                // order: an inferred signature lists the names in it, and a closed body reports them in it.
                if (LoweredReceiverMarker(dotCall, scope) is not null)
                {
                    // Its miss is certain, so a closed body checks the callee like every certain fallback:
                    // reported at the member token and worded as the edge it is written as.
                    if (mode != FreeNameCollection.DeclaredNameCheck
                        || ChecksFallback(dotCall, ResolveDotCallReceiverProvider(dotCall, scope), isCallee: true, scope, memo))
                        CollectFreeParams(dotCall.EffectiveLexicalFallback, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                    CollectFreeParams(dotCall.Target, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                    if (dotCall.Args is { } loweredArgs)
                        CollectFreeParams(loweredArgs, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                    break;
                }

                CollectFreeParams(dotCall.Target, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);

                // A statically impossible fallback — a guaranteed structural
                // member (any visibility: accessibility is checked after
                // selection), a conditional-branch member (a local-only ERROR at
                // runtime, never a fallback), a statically failing receiver, or a
                // `.string` edge (a declared member or the intrinsic) — contributes
                // no member occurrence. An inferred signature represents every
                // fallback that MAY be selected; a closed explicit list or a
                // clause-branch body (DeclaredNameCheck) checks the fallback name
                // exactly when the fallback MUST be selected, because the edge then
                // IS the written call `F(R, args)` (DOT-03) whose callee name is a
                // checked name (Q-75 F-A). A MAY-selected fallback is not a definite
                // use: the runtime receiver may supply the member (see
                // FreeNameCollection).
                {
                    var receiverProvider = ResolveDotCallReceiverProvider(dotCall, scope);
                    var fallbackSelection = dotCall.LexicalFallbackSelectionOf(
                        scope.StaticContext!.Operation.Miss(scope.StaticContext.Key, dotCall));
                    if (mode == FreeNameCollection.DeclaredNameCheck && fallbackSelection == LexicalFallbackSelection.Conditional
                        && memo.FixedVerdicts is null)
                    {
                        // A MAY fallback is checked once resolution decided its miss (DeferredUndeclaredNames): as a MUST
                        // one when the processed receiver certainly lacks the member, otherwise not at all.
                        if (memo.CertainMisses is not { } certainMisses)
                            (memo.ProvisionalFallbacks ??= []).Add(dotCall);
                        else if (certainMisses.Contains(dotCall))
                            fallbackSelection = LexicalFallbackSelection.Always;
                    }
                    // A checked fallback occurrence is reported at its member token and worded receiver-aware
                    // (CollectUndeclaredNames).
                    if (CollectsFallbackName(mode, fallbackSelection)
                        && (mode != FreeNameCollection.DeclaredNameCheck || ChecksFallback(dotCall, receiverProvider, isCallee: false, scope, memo)))
                    {
                        // While collecting the member/fallback occurrence, the
                        // recorder knows the receiver's statically known
                        // algorithm — a KnownAlgorithm receiver reaching this
                        // branch provably LACKS the member, so the fallback is
                        // its selected resolution; a MAY receiver (M4★: a body
                        // whose structure only implicit-argument resolution
                        // decides) is claimed as WRITTEN, and the post-exposure
                        // finalizer keeps the claim exactly when the elaborated
                        // receiver certainly lacks the member
                        // (DotMemberProvenanceFinalizer) — so a provenance note
                        // recorded here can name the receiver and rank its
                        // structural members as suggestion candidates.
                        // Diagnostic-only: the collection itself is unchanged.
                        var claimedReceiver = receiverProvider.Kind == StaticStructuralMemberProviderKind.KnownAlgorithm
                            ? receiverProvider
                            : fallbackSelection == LexicalFallbackSelection.Conditional && recorder is not null
                                ? WrittenReceiverProvider(dotCall, scope, boundParameters)
                                : receiverProvider;
                        var previousReceiver = recorder?.EnterDotMemberContext(
                            claimedReceiver.Kind == StaticStructuralMemberProviderKind.KnownAlgorithm
                                ? new KnownReceiverMember(
                                    claimedReceiver.Algorithm!,
                                    dotCall.Target.UnwrapGraceOperand(),
                                    dotCall.Name,
                                    dotCall)
                                : null);
                        CollectFreeParams(dotCall.EffectiveLexicalFallback, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                        recorder?.ExitDotMemberContext(previousReceiver);
                    }
                }
                if (dotCall.Args is { } dotArgs)
                    CollectFreeParams(dotArgs, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            case Expr.Capture(var captureBody):
                // Captures are transparent: free identifiers bubble up to the
                // enclosing param scope.
                CollectFreeParams(captureBody, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            case Expr.AlgorithmExpr:
                // Scope-owning algorithm expressions own their names — don't collect.
                break;

            case Expr.Call(var func, var args):
                CollectFreeParams(func, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                // Argument bundles are transparent: free identifiers inside
                // argument slots belong to the enclosing algorithm. (A brace
                // block argument is an AlgorithmExpr slot and owns its names.)
                CollectFreeParams(args, scope, boundParameters, paramNames, paramOrder, mode, recorder, memo);
                break;

            // Intentional leaves with no free-name occurrences: literals, the
            // empty sequence, already-elaborated parameter references, and
            // native-call bodies (whose argument names are parameter
            // references by construction).
            case Expr.Num:
            case Expr.Param:
            case Expr.StringLiteral:
            case Expr.BoolLiteral:
            case Expr.EmptySequence:
            case Expr.NativeCall:
                break;

            // Runtime exhaustiveness guard (statement-form collector, which the
            // closed Expr hierarchy cannot make compiler-exhaustive — see
            // AstWalker.VisitExpr): a new Expr variant must be classified above
            // rather than silently contributing no free names (which would
            // silently change the inferred implicit-parameter signature).
            default:
                throw new InvalidOperationException(
                    $"Unhandled Expr variant in {nameof(ParameterDetector)}.{nameof(CollectFreeParams)}: {expr.GetType().Name}. " +
                    "Classify the new variant explicitly as a collected case or an intentional leaf.");
        }
    }

    /// <summary>
    /// The receiver provider of one dot edge at free-name collection time: the admitted
    /// operation's receiver selection (<see cref="StaticStructureOperation.Receiver"/>) of the
    /// written receiver in the scope's own context. A bare-name receiver is classified by the
    /// SAME binding fact that decides the receiver occurrence's own elaboration
    /// (<see cref="ShouldRewriteAsParam"/>, <see cref="IsBoundName"/>), so receiver
    /// classification cannot drift from parameter classification: a name bound as a parameter —
    /// or one nothing binds, which is therefore about to be inferred as a parameter — is a
    /// runtime value, and a name bound to a declaration (owned or opened) is the structure the
    /// operation selects for it. A chained receiver (<c>Lib.Sub</c> in <c>Lib.Sub.Q</c>) is
    /// navigated through the selected structures' members. The edge's fallback selection is the
    /// operation's miss verdict (<see cref="StaticStructureOperation.Miss"/>); the caller uses
    /// this provider to word checked fallbacks and provenance claims.
    /// </summary>
    private static StaticStructuralMemberProvider ResolveDotCallReceiverProvider(
        Expr.DotCall dotCall,
        ElaboratedPropertyScope scope)
        => (scope.StaticContext ?? throw new InvalidOperationException("Receiver selection requires the admitted operation."))
            .Operation.Receiver(scope.StaticContext.Key, dotCall.Target);

    /// <summary>
    /// DECLARATION-LEVEL OUTPUT SPREADING, the receiver arm (owner decision D1): the marker of the declaration the receiver
    /// call of <paramref name="dotCall"/> invokes when the edge is a MARKED EXTENSION EDGE — its lexical fallback is
    /// certainly selected and its receiver is a written call that resolves statically, through transparent references, to
    /// a marked declaration — and null for every other edge. Such an edge IS the call <c>F(R*, args)</c> from here on,
    /// the order of inferred names included, as the parser's lowering of the written <c>R*.F(args)</c> is. ONE decision
    /// (<see cref="StaticStructureOperation.LoweredReceiverMarker"/>, the reading Q7 orders the names by), made on the
    /// written edge in its own context: the collection walk and the rewrite read it, and implicit-argument resolution
    /// receives the call and decides nothing. Only a program whose admission met a marker asks.
    /// </summary>
    private static OutputSpreadMarker? LoweredReceiverMarker(Expr.DotCall dotCall, ElaboratedPropertyScope scope)
        => scope.StaticContext is { Operation.AdmittedWithOutputSpreadMarkers: true } context
            ? context.Operation.LoweredReceiverMarker(context.Key, dotCall)
            : null;

    /// <summary>
    /// The rewrite of a marked extension edge (<see cref="LoweredReceiverMarker"/>): the call the parser builds for the
    /// written <c>R*.F(args)</c> — the edge's own lexical fallback as the callee (its member token keeps its span, so it
    /// keeps its editor site), the receiver in a spread as the leading argument, then the written arguments, spanning
    /// the edge. The spread is the front end's (<see cref="Expr.SequenceSpread.InsertedFor"/>): it takes the receiver's
    /// span, has no marker span and creates no site. Slots rewrite in the order a written call's do: arguments, then
    /// the callee (a Grace marker on the member is the callee occurrence's own, judged like any callee's).
    /// </summary>
    private static Expr RewriteLoweredReceiver(
        Expr.DotCall dotCall,
        OutputSpreadMarker marker,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        var receiver = RewriteParams(dotCall.Target, scope, parameters, memo);
        var slots = new List<Expr>(1 + (dotCall.Args?.Count ?? 0))
        {
            new Expr.SequenceSpread(receiver) { Span = receiver.Span, InsertedFor = marker },
        };
        if (dotCall.Args is { } written)
        {
            foreach (var slot in written)
                slots.Add(RewriteParams(slot, scope, parameters, memo));
        }

        var callee = RewriteParams(dotCall.EffectiveLexicalFallback, scope, parameters, memo);
        return new Expr.Call(callee, new OutputBundle(slots)) { Span = dotCall.Span };
    }

    /// <summary>
    /// A dot edge's receiver read as WRITTEN — every property its written body, a path through its written members, no
    /// reference followed: the receiver a provenance claim names for an edge whose miss only implicit-argument resolution
    /// decides (M4★), whose elaborated receiver the post-exposure finalizer then judges (<see cref="DotMemberProvenanceFinalizer"/>).
    /// </summary>
    private static StaticStructuralMemberProvider WrittenReceiverProvider(
        Expr.DotCall dotCall,
        ElaboratedPropertyScope scope,
        ParameterOwnership boundParameters)
        => dotCall.Target.UnwrapGraceOperand().ResolveStaticStructuralMemberProvider(name =>
        {
            var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(scope, name, boundParameters);
            if (owned.TryGetParameter(out _))
                return new(StaticStructuralMemberProviderKind.RuntimeParameter);
            if (owned.TryGetProperty(out _, out var hit))
                return new(StaticStructuralMemberProviderKind.KnownAlgorithm, hit.Property.Value);
            return ElaboratedScopeLookup.LookupSingleOpenMember(scope, name) is { } opened
                ? new(StaticStructuralMemberProviderKind.KnownAlgorithm, opened.Hit.Property.Value)
                : new(StaticStructuralMemberProviderKind.LexicalReference);
        });


    // ── F10 / Q-16 G-O: a Grace marker with no own inferred parameter to weight ──

    /// <summary>
    /// Reports a written Grace marker that is not ELIGIBLE (see <see cref="GraceEffectPolicy"/>):
    /// its bare-name occurrence is not one of this owner's OWN inferred parameters, so there is
    /// no inferred parameter for its weight to attach to. Eligibility never asks whether the
    /// weight moves the name — a saturated marker on an own inferred parameter is valid
    /// (Q-16(1) E) — and each owner judges only the rows it writes, so a brace block or property
    /// nested in a closed owner (an explicit list or a clause branch) is judged by its own region
    /// (Q-16(2) O). Consulted from the rewrite pass — once per occurrence per region through the
    /// rewrite memo, on every detection run — for a standalone occurrence
    /// (<paramref name="memberEdge"/> null) and for a dot member's prefix Grace, whose edge
    /// verdict decides whether the fallback occurrence could participate at all. The reason
    /// names what fixed the binding, derived from the SAME owner walk that classifies the
    /// occurrence (<see cref="ElaboratedScopeLookup.SelectOwnedDeclaration"/>), so the report and
    /// the editor's resolution cannot disagree. A provisional walk (no diagnostics sink) reports
    /// nothing. A host-built compound operand is not a name occurrence and is left to the
    /// collection's defensive handling.
    /// </summary>
    private static void ReportIneffectiveGrace(
        Expr graceNode,
        Expr gracedCore,
        (Expr.DotCall Edge, LexicalFallbackSelection MissSelection)? memberEdge,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        if (gracedCore is not Expr.Resolve(var name))
            return;
        // A loading clause's provisional text reports a marker whose verdict no module of the clause can change, into the
        // pass's bag at this place (MOD-10, FixedVerdicts); a reach whose verdict a module can change waits, and keeps the
        // marker from being reported by a later reach, as the first reach does when the clause is selected.
        var fixedVerdicts = memo.Diagnostics is null ? memo.Run.FixedVerdicts : null;
        if (memo.Diagnostics is null && fixedVerdicts is null)
            return;
        // A parameter stays a runtime receiver after resolution. For a fixed binding even the
        // conditional wording of an intrinsic edge is therefore already known (M4★).
        var fixedParameter = fixedVerdicts is not null && memberEdge is { } member
            && member.Edge.Target.UnwrapGraceOperand() is Expr.Resolve(var receiver)
            && fixedVerdicts.Fixes(scope, receiver, FixedVerdicts.NameRead.Binding,
                owned: ElaboratedScopeLookup.SelectOwnedDeclaration(scope, receiver, parameters));
        var isFixed = fixedVerdicts is null || fixedParameter || memberEdge is not { } reached
            || fixedVerdicts.FixesReceiver(scope, reached.Edge.Target);

        string reason;
        var guidance = GraceOnlyReordersOwnInferredParameters;
        if (memberEdge is { } edge
            && edge.Edge.LexicalFallbackSelectionOf(edge.MissSelection) == LexicalFallbackSelection.Never)
        {
            // An intrinsic edge (`.string`, `.Invoke`, `.Arguments`, `.Algorithm`) never selects a lexical callable: its member
            // is a declared member of that name like any member, and on a structural miss the
            // intrinsic (Q-17 S-C; CallReference S1/S2; META-S3-1).
            var intrinsic = edge.Edge.Name;
            var certainReason = $"'.{intrinsic}' is the dot-only intrinsic on this receiver, so this occurrence never joins the implicit parameters";
            var conditionalReason = $"'.{intrinsic}' is the dot-only intrinsic unless its receiver declares a member named '{intrinsic}', and never a lexical callable, so this occurrence never joins the implicit parameters";
            if (!fixedParameter && edge.Edge.UsesDotMissIntrinsic() && edge.MissSelection == LexicalFallbackSelection.Conditional)
            {
                // A receiver whose structure only implicit-argument resolution decides (M4★): which reason holds waits for
                // that decision (ProvisionalMiss), and the report keeps its place here. In a loading clause's provisional
                // text that resolution is provisional, so the marker waits for the clause's selection.
                if (!memo.ReportedGrace.Add(graceNode) || memo.Diagnostics is not { } diagnostics)
                    return;
                var anchor = diagnostics.ReserveAnchor();
                var miss = memo.Run.ProvisionalMissOf(edge.Edge, scope);
                var span = graceNode.Span ?? gracedCore.Span ?? memo.Run.ImportSite;
                miss.Depend(new DeferredFallbackCheck(() =>
                {
                    using var place = diagnostics.InsertingAt(anchor);
                    diagnostics.Add(new Diagnostic(
                        FormatIneffectiveGrace(name, miss.IsCertain ? certainReason : conditionalReason, guidance),
                        DiagnosticSeverity.Error,
                        span)
                    {
                        Code = DiagnosticCode.InvalidGraceMarker,
                    });
                }));
                return;
            }

            reason = !edge.Edge.UsesDotMissIntrinsic() || edge.MissSelection == LexicalFallbackSelection.Never
                ? $"the member '{name}' always resolves structurally on its receiver, so this occurrence never joins the implicit parameters"
                : edge.MissSelection == LexicalFallbackSelection.Always ? certainReason : conditionalReason;
        }
        else if (memo.GracePolicy == GraceEffectPolicy.ImplicitSignature
            && memo.OwnParameterNames?.Contains(name) == true)
        {
            // Eligible: the occurrence was inferred into this owner's own signature, and its
            // weight was applied there as far as the ordering allows (saturation included).
            return;
        }
        else
        {
            (reason, guidance) = DescribeFixedGraceBinding(name, scope, parameters, memo, fixedVerdicts, ref isFixed);
        }

        // A shared marker can be reached as a bare occurrence and through several
        // dot edges. Observe each edge's selection even after a rewrite memo hit,
        // but report the same source node at most once in this region.
        if (!memo.ReportedGrace.Add(graceNode) || !isFixed)
            return;

        (memo.Diagnostics ?? fixedVerdicts!.Diagnostics).Add(new Diagnostic(
            FormatIneffectiveGrace(name, reason, guidance),
            DiagnosticSeverity.Error,
            graceNode.Span ?? gracedCore.Span ?? memo.Run.ImportSite)
        {
            Code = DiagnosticCode.InvalidGraceMarker,
        });
    }

    private const string GraceOnlyReordersOwnInferredParameters =
        "Grace `~` only reorders the parameters an algorithm infers from its own free names";

    private const string NestedAlgorithmsInABranchMayUseGrace =
        "An algorithm nested inside the branch may use Grace on the parameters it infers itself";

    /// <summary>
    /// Why an occurrence has no own inferred parameter of this owner, in KatLang terms, from
    /// the owner walk and the open providers: the binding that already fixed it, or — for a
    /// name nothing binds — the closed level that infers nothing. The reasons never name the
    /// family, so a branch body shared by several families (a host DAG) reports one accurate
    /// diagnostic per marker without a per-family replay.
    /// <para>In a loading clause's provisional text (<paramref name="fixedVerdicts"/> set) the reason is given only when
    /// what it reads is fixed (MOD-10, <see cref="FixedVerdicts"/>): a parameter binding a module cannot take away (written,
    /// or of a list no module can reach), a declaration on the owner walk (no <c>open</c> shadows one), an opened name when
    /// one of its supplies lasts whatever the modules hold and no list inferred farther out can gain the name, and a free name
    /// on a closed level when no level its lookup consults holds a module's <c>open</c> and no list inferred around it can gain
    /// the name; <paramref name="isFixed"/> is cleared otherwise. The reason on an opened name reads no provider, so a module that
    /// can only put another one before or beside it changes nothing. The marker can still wait although every module refuses it:
    /// once an enclosing algorithm infers the name, its parameter is found before any <c>open</c>, however near (RES-02), and is
    /// the reason to report.</para>
    /// </summary>
    private static (string Reason, string Guidance) DescribeFixedGraceBinding(
        string name,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo,
        FixedVerdicts? fixedVerdicts,
        ref bool isFixed)
    {
        var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(scope, name, parameters);
        if (owned.TryGetParameter(out var parameterOwner))
        {
            isFixed &= fixedVerdicts is null || fixedVerdicts.Fixes(scope, name, FixedVerdicts.NameRead.Binding, owned: owned);
            if (!ReferenceEquals(parameterOwner, memo.Level))
                return ("it already resolves to a parameter of an enclosing algorithm", GraceOnlyReordersOwnInferredParameters);

            return memo.GracePolicy == GraceEffectPolicy.ClosedBranch
                ? ("it is a binder of this clause's head, which is the complete input specification of the branch",
                    GraceOnlyReordersOwnInferredParameters)
                : ("it already resolves to an explicit parameter", GraceOnlyReordersOwnInferredParameters);
        }

        if (owned.TryGetProperty(out var propertyOwner, out _))
        {
            // The prelude is the outermost property level of the owner walk.
            return (propertyOwner.Parent is null
                ? $"it already resolves to the builtin '{name}'"
                : "it already resolves to a property", GraceOnlyReordersOwnInferredParameters);
        }

        // One lookup says both that an open supplies the name and which level decides it (RES-03). The reason reads the first
        // alone. Whether the name is ambiguous there is ReportAmbiguousOpenUse's question.
        var deciding = ElaboratedScopeLookup.SelectFirstOpenLevel(scope, name);
        if (deciding.Level is not null)
        {
            isFixed &= fixedVerdicts is null || fixedVerdicts.Fixes(scope, name, FixedVerdicts.NameRead.Supplied, deciding: deciding);
            return ("it already resolves to an opened property", GraceOnlyReordersOwnInferredParameters);
        }

        // A name nothing binds: what makes it ineligible is the closed level it stands on.
        isFixed &= fixedVerdicts is null
            || memo.GracePolicy is GraceEffectPolicy.ClosedBranch or GraceEffectPolicy.ClosedExplicitList
                && fixedVerdicts.Fixes(scope, name, FixedVerdicts.NameRead.Unbound);
        return memo.GracePolicy switch
        {
            GraceEffectPolicy.ClosedBranch => (
                "it stands on a clause branch's own level, where nothing is inferred: the clause head is the complete input specification of the branch",
                NestedAlgorithmsInABranchMayUseGrace),
            GraceEffectPolicy.ClosedExplicitList => (
                "this algorithm's explicit parameter list fixes its parameters, so nothing is inferred at this level",
                GraceOnlyReordersOwnInferredParameters),
            // Defensive (ImplicitSignature): an inferring owner promotes every name nothing binds,
            // so a marker on an unbound name of an inferring owner is always eligible.
            _ => (
                "it is not one of the parameters this algorithm infers",
                GraceOnlyReordersOwnInferredParameters),
        };
    }

    /// <summary>
    /// The ONE wording of an ineligible Grace marker (Q-16 G-O): what keeps the name from being
    /// an own inferred parameter, then how to fix it. Never "has no effect": a valid saturated
    /// marker may also leave the order unchanged.
    /// </summary>
    internal static string FormatIneffectiveGrace(string name, string reason, string guidance)
        => $"Grace cannot reorder '{name}' because {reason}. {guidance}; remove the marker.";

    /// <summary>
    /// THE parameter-classification decision: whether this bare-name occurrence
    /// elaborates to <see cref="Expr.Param"/> (a runtime parameter read) rather
    /// than staying an <see cref="Expr.Resolve"/> lexical property reference.
    ///
    /// <para>It is the admitted operation's binding fact in the scope's own context
    /// (<see cref="StaticStructureOperation.Binding"/>) reading
    /// <see cref="StaticFactKind.Parameter"/> — the static owner walk: the first owning
    /// scope that binds the name decides; invalid same-owner ties select the parameter for
    /// recovery. A parameter of the algorithm being rewritten decides at once (it
    /// owns the walk's first level), a captured ancestor parameter beats a
    /// property owned by any FARTHER scope — the root, the prelude, or any level
    /// beyond the capturing one — and a nearer property still wins in invalid recovery source.
    /// <c>open</c> never selects a parameter: a name the walk leaves undecided is
    /// handed to the ordinary open/prelude fallback by staying a Resolve.</para>
    /// </summary>
    private static bool ShouldRewriteAsParam(
        string name,
        ElaboratedPropertyScope scope)
        => scope.StaticContext!.Operation.Binding(scope.StaticContext.Key, name).Kind == StaticFactKind.Parameter;

    /// <summary>
    /// Rewrites owned parameter references in ordinary and conditional bodies using the
    /// same owner walk. Signature inference and closed-branch diagnostics precede this step.
    /// Also recursively processes nested algorithms.
    /// </summary>
    private static Expr RewriteParams(
        Expr expr,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        FrontEndStack.Ensure();
        // A shared name may first be visited as a directive callee or an unused dot fallback.
        // Observe its value-use obligation before the rewrite memo: suppression is per edge,
        // while the rewrite and diagnostic multiplicity are per node within this region.
        if (expr is Expr.Resolve reference)
            ReportUnboundLoadReference(reference, scope, memo);

        // Resolve leaves can rewrite to newly allocated Params and therefore must be memoized
        // to preserve leaf sharing. Other childless leaves return themselves unchanged.
        var hasTraversableChildren = AstTraversalDagSafety.HasTraversableExprChildren(expr);
        if (!hasTraversableChildren && expr is not Expr.Resolve)
            return RewriteParamsCore(expr, scope, parameters, memo);

        if (memo.Rewrites.TryGetValue(expr, out var rewritten))
        {
            // A first Grace visit reports the marker before rewriting its name. On a memo hit
            // the stripped name still needs to observe this edge's value-use obligation.
            if (expr is Expr.Grace grace && grace.UnwrapGraceOperand() is Expr.Resolve gracedReference)
                ReportUnboundLoadReference(gracedReference, scope, memo);
            return rewritten;
        }

        if (hasTraversableChildren)
            memo.Observations?.RecordDetectorRewriteExpansion();
        rewritten = RewriteParamsCore(expr, scope, parameters, memo);
        memo.Rewrites[expr] = rewritten;
        if (scope.StaticContext is { } context) context.Operation.RegisterExpression(context.Key, expr, rewritten);
        return rewritten;
    }

    private static Expr RewriteParamsCore(
        Expr expr,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        return expr switch
        {
            Expr.Grace grace => RewriteGrace(grace, scope, parameters, memo),

            Expr.Resolve(var name) when ShouldRewriteAsParam(name, scope)
                => RewriteResolveAsParam(name, expr.Span, memo),

            Expr.Resolve resolve => ReportAmbiguousOpenUse(resolve, scope, memo),

            Expr.Binary binary => binary with
            {
                Left = RewriteParams(binary.Left, scope, parameters, memo),
                Right = RewriteParams(binary.Right, scope, parameters, memo),
            },

            Expr.Comparison comparison => comparison with
            {
                First = RewriteParams(comparison.First, scope, parameters, memo),
                Links = AstHelpers.RewriteComparisonLinks(comparison.Links, operand => RewriteParams(operand, scope, parameters, memo)),
            },

            Expr.Unary unary => unary with { Operand = RewriteParams(unary.Operand, scope, parameters, memo) },

            // Receiver first, then the selectors left to right: the rewrite order is the
            // diagnostic order (AmbiguousOpen, Grace).
            Expr.Index index => index with
            {
                Target = RewriteParams(index.Target, scope, parameters, memo),
                Selectors = RewriteParams(index.Selectors, scope, parameters, memo),
            },

            Expr.SequenceSpread spread => spread with { Operand = RewriteParams(spread.Operand, scope, parameters, memo) },

            Expr.ListLiteral list => list with { Items = RewriteParams(list.Items, scope, parameters, memo) },

            Expr.DotCall dotCall => RewriteDotCall(dotCall, scope, parameters, memo),

            Expr.AlgorithmExpr block => block with
            {
                Algorithm = RewriteSharedAlgorithm(block.Algorithm, ImportSite.OfBlock(block), scope, parameters, memo),
            },

            // Captures are transparent: rewrite rows in the enclosing param scope.
            Expr.Capture capture => capture with { Body = RewriteParams(capture.Body, scope, parameters, memo) },

            // Argument bundles own no scope: slots rewrite in the enclosing
            // param context. (A brace block argument is an AlgorithmExpr
            // slot and processes as an independent algorithm.)
            Expr.Call call => RewriteCall(call, scope, parameters, memo),

            // Intentional leaves: they contain no parameter references to rewrite.
            Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral
                or Expr.EmptySequence or Expr.NativeCall => expr,
        };
    }

    /// <summary>
    /// Q-29 A-U (decided 2026-10-06): a WRITTEN name — this walk rewrites exactly the rows a body
    /// writes, every body and branch alike — whose lexical resolution reaches an open level with
    /// two or more DIFFERENT providers of it denotes no declaration, so it is the front-end error
    /// <see cref="DiagnosticCode.AmbiguousOpen"/> at the occurrence, whether or not evaluation
    /// would ever demand it (demand governs computations, never what a written name means). The
    /// overlap itself is valid: a name nobody writes is never checked. Parameters were excluded by
    /// the owner walk before this arm, an owned property or a nearer open level that provides the
    /// name once decides first (<see cref="ElaboratedScopeLookup.FindAmbiguousOpenProviders"/>), and
    /// providers are counted by identity (Q-19 D-I). A dot edge's fallback name is a written use only
    /// when the edge certainly selects it (<see cref="RewriteDotCall"/>). Once per occurrence per
    /// region: written leaves are memoized by <see cref="RewriteParams(Expr, ElaboratedPropertyScope, ParameterOwnership, RewriteWalkMemo)"/>.
    /// A provisional walk (a deferred region's eager elaboration) reports only an ambiguity no module of the clause can
    /// change: written providers at the deciding level, no open of a module at or before it, and no list inferred farther out
    /// that can gain the name, whose parameter the owner walk would find first (MOD-10, FixedVerdicts).
    /// </summary>
    private static Expr.Resolve ReportAmbiguousOpenUse(Expr.Resolve resolve, ElaboratedPropertyScope scope, RewriteWalkMemo memo)
    {
        if ((memo.Diagnostics ?? memo.Run.FixedVerdicts?.Diagnostics) is not { } diagnostics
            || memo.AmbiguousOpenUseSuppressed
            || ElaboratedScopeLookup.FindAmbiguousOpenProviders(scope, resolve.Name) is not { } providers)
            return resolve;

        // A loading clause's provisional text: the ambiguity is fixed when every open its lookup reads, up to the level that
        // decides it, is one the written text fixes, and no list inferred farther out can gain the name (MOD-10).
        if (memo.Diagnostics is null && !memo.Run.FixedVerdicts!.Fixes(scope, resolve.Name, FixedVerdicts.NameRead.Opened,
                deciding: ElaboratedScopeLookup.SelectFirstOpenLevel(scope, resolve.Name), path: memo.FallbackReceiver))
            return resolve;

        diagnostics.Add(new Diagnostic(
            FormatAmbiguousOpenUse(resolve.Name, providers),
            DiagnosticSeverity.Error,
            resolve.Span ?? memo.Run.ImportSite)
        {
            Code = DiagnosticCode.AmbiguousOpen,
        });
        return resolve;
    }

    /// <summary>
    /// X-36 / Q-62 (2026-10-31): a WRITTEN bare reference to <c>load</c> whose binding is the
    /// semantic prelude's signature-only directive placeholder denotes nothing at run time — the
    /// runtime prelude has no <c>load</c> — so it is the front-end error
    /// <see cref="DiagnosticCode.UnboundLoadReference"/> at the occurrence, whether or not evaluation
    /// would ever demand it, never a run-time <c>UnknownName</c>. Only that registry declaration is
    /// excluded, by provenance (<see cref="IsLoadDirectivePlaceholder"/>): a parameter, a property or
    /// an opened public member named <c>load</c> binds the reference and is never reported. Source
    /// cannot declare one (Q-62, <see cref="DiagnosticCode.ReservedLoadBinding"/>, reported by the
    /// parser at the declaration, which recovery keeps — so its uses add no second diagnostic here);
    /// a host-built tree can. Q1's
    /// owner walk reaches the prelude placeholder before any open, so the opened binding (Q1's
    /// <see cref="StaticQueryProjection.OpenedBinding"/>, the provider the runtime selects because its
    /// prelude has no <c>load</c>) decides: a provider, an ambiguity or a pending match keeps its
    /// existing resolution, and only a confirmed miss is reported. The callee of a written directive
    /// <c>load(...)</c> is module syntax, not a value reference (<see cref="RewriteCall"/> suppresses
    /// it), and a dot edge's fallback name is a written use only when the edge certainly selects it,
    /// exactly as for <see cref="ReportAmbiguousOpenUse"/>. Once per occurrence per region (written
    /// leaves are deduplicated even on a rewrite memo hit); a provisional walk reports it too, since no module declares
    /// the reserved name (MOD-10, <see cref="FixedVerdicts"/>).
    /// </summary>
    private static void ReportUnboundLoadReference(Expr.Resolve resolve, ElaboratedPropertyScope scope, RewriteWalkMemo memo)
    {
        if ((memo.Diagnostics ?? memo.Run.FixedVerdicts?.Diagnostics) is not { } diagnostics
            || memo.AmbiguousOpenUseSuppressed
            || memo.DirectiveCalleeSuppressed
            || !HasNoRuntimeLoadBinding(resolve, scope))
            return;

        // A loading clause's provisional text: no module declares the reserved name, so only the receiver of an edge that
        // certainly falls back to it is read (MOD-10).
        if (memo.Diagnostics is null && !memo.Run.FixedVerdicts!.Fixes(scope, resolve.Name, FixedVerdicts.NameRead.Reserved,
                path: memo.FallbackReceiver))
            return;

        if (!(memo.ReportedUnboundLoads ??= new(ReferenceEqualityComparer.Instance)).Add(resolve))
            return;

        diagnostics.Report(DiagnosticCode.UnboundLoadReference, UnboundLoadReferenceMessage, resolve.Span ?? memo.Run.ImportSite);
    }

    private static bool HasNoRuntimeLoadBinding(Expr.Resolve resolve, ElaboratedPropertyScope scope)
        => resolve.Name == LoadDirectiveName
            && scope.StaticContext is { } context
            && IsLoadDirectivePlaceholder(context.Operation, context.Operation.Binding(context.Key, resolve.Name))
            && context.Operation.Binding(context.Key, resolve.Name, StaticQueryProjection.OpenedBinding).Kind == StaticFactKind.Missing;

    private const string LoadDirectiveName = AstHelpers.LoadDirectiveName;

    /// <summary>The wording of <see cref="DiagnosticCode.UnboundLoadReference"/>.</summary>
    internal const string UnboundLoadReferenceMessage =
        "'load' has no value: the name is reserved for module imports and cannot be declared. "
        + "A module is imported with the static directive load('url'), written as a call with one literal URL.";

    /// <summary>
    /// Whether Q1 selected the semantic prelude's own <c>load</c> declaration — the registry's
    /// signature-only directive placeholder, which the runtime prelude does not hold — rather than a
    /// source binding of that spelling. A host operation can never declare <c>load</c>
    /// (<see cref="HostOperations.ReservedPreludeNames"/>), so the prelude level's declaration of it is
    /// that placeholder.
    /// </summary>
    private static bool IsLoadDirectivePlaceholder(StaticStructureOperation operation, StaticFact binding)
        => binding is { Kind: StaticFactKind.Declaration, Property.Name: LoadDirectiveName }
            && ReferenceEquals(binding.Scope, operation.Queries.Keys.Root);

    /// <summary>The wording of <see cref="DiagnosticCode.AmbiguousOpen"/>: the name, the providers as written, and the two repairs.</summary>
    internal static string FormatAmbiguousOpenUse(string name, IReadOnlyList<ResolvedOpenProvider> providers)
    {
        var shown = ExprNameRenderer.BoundName(name);
        var written = ExprNameRenderer.BoundedJoin(
            providers.Select(static provider => provider.Written is { } target ? Evaluator.OpenExprName(target) : "an opened algorithm"),
            ", ");
        return $"'{shown}' is ambiguous: {providers.Count} different opened algorithms provide it at the same open level ({written}), " +
            "so it names no single declaration. Qualify it with the algorithm you mean, or open only one of them.";
    }

    private static Expr RewriteCall(
        Expr.Call call,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        // Keep the established argument-before-callee rewrite order: both sides can
        // report diagnostics and update the region's shared-node metadata.
        var rewrittenArgs = RewriteParams(call.Args, scope, parameters, memo);

        // The callee of a written directive `load(...)` is module syntax recognized by spelling
        // (MOD-07), never a value reference (ReportUnboundLoadReference); its arguments are ordinary.
        var suppressed = memo.DirectiveCalleeSuppressed;
        memo.DirectiveCalleeSuppressed = call.TryGetUnresolvedLoadArguments(out _);
        try
        {
            return new Expr.Call(
                RewriteParams(call.Function, scope, parameters, memo), rewrittenArgs) { Span = call.Span };
        }
        finally
        {
            memo.DirectiveCalleeSuppressed = suppressed;
        }
    }

    /// <summary>Rewrites every slot of a scope-less bundle (capture rows, list elements, argument slots) in the enclosing param context.</summary>
    private static OutputBundle RewriteParams(
        OutputBundle bundle,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        var rewrittenSlots = new List<Expr>(bundle.Count);
        foreach (var slot in bundle)
            rewrittenSlots.Add(RewriteParams(slot, scope, parameters, memo));
        return new OutputBundle(rewrittenSlots);
    }

    private static Expr RewriteResolveAsParam(string name, SourceSpan? span, RewriteWalkMemo memo)
        => new Expr.Param(name) { Span = span };

    /// <summary>
    /// The Grace arm of <see cref="RewriteParamsCore"/>. Ordinary collection consumed the
    /// weight of an ELIGIBLE marker — one on a bare name this owner inferred as its own
    /// parameter, whether or not the weight moved it. A marker with no own inferred parameter
    /// to weight is reported here (F10, Q-16 G-O, <see cref="ReportIneffectiveGrace"/>) — on
    /// every closed level too: a clause branch's own rows are rewritten under
    /// <see cref="GraceEffectPolicy.ClosedBranch"/>, the ONE place a branch-level marker is
    /// judged. The wrapper is stripped either way; stacked wrappers on the one occurrence are
    /// unwrapped together so the occurrence is examined — and reported — exactly once.
    /// </summary>
    private static Expr RewriteGrace(
        Expr.Grace grace,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        var gracedCore = grace.UnwrapGraceOperand();
        ReportIneffectiveGrace(grace, gracedCore, memberEdge: null, scope, parameters, memo);
        return RewriteParams(gracedCore, scope, parameters, memo);
    }

    /// <summary>
    /// The DotCall arm of <see cref="RewriteParamsCore"/>. Argument bundles own no scope:
    /// slots rewrite in the enclosing param context. The stored lexical-fallback identity
    /// rewrites by the SAME rule as a bare callee name (Resolve → Param when the member is
    /// a known local or captured parameter) — including a fallback name the collection
    /// itself just inferred because the fallback may be selected at runtime.
    /// </summary>
    private static Expr RewriteDotCall(
        Expr.DotCall dotCall,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        // A marked extension edge is the call `F(R*, args)` (declaration-level output spreading, D1).
        if (LoweredReceiverMarker(dotCall, scope) is { } marker)
            return RewriteLoweredReceiver(dotCall, marker, scope, parameters, memo);

        var rewrittenArgs = dotCall.Args is { } dotArgs
            ? RewriteParams(dotArgs, scope, parameters, memo)
            : null;

        // The scope-aware structural-miss verdict this walk already derives for
        // free-name collection (CollectFreeParams), stamped on the edge so every
        // later pass reads the edge's ROUTE from it: the scope-free exposure walk
        // charges a parameter-naming fallback exactly when the runtime may take it
        // (AstHelpers.LexicalFallbackMayBeSelected), and the formula-lifting roles
        // classify a `.string` edge as the declared member or the intrinsic by its
        // receiver (FormulaLiftingRoles.EdgeKind).
        var missSelection = scope.StaticContext!.Operation.Miss(scope.StaticContext.Key, dotCall);

        // Prefix member Grace (`recv.~t`) decorates the fallback occurrence. It
        // is eligible only when that occurrence joined this level's inferred
        // signature — which a member that always resolves structurally (or a
        // `.string` edge, never a lexical callable) never does — so it is examined
        // here with the edge's own verdict (F10) and stripped like every other
        // marker. A graced receiver (`a~.t`) is an ordinary bare-name occurrence
        // and takes the Grace arm through the Target rewrite below.
        var fallback = dotCall.EffectiveLexicalFallback;
        if (fallback is Expr.Grace memberGrace)
        {
            var memberCore = memberGrace.UnwrapGraceOperand();
            ReportIneffectiveGrace(memberGrace, memberCore, (dotCall, missSelection), scope, parameters, memo);
        }

        var rewrittenTarget = RewriteParams(dotCall.Target, scope, parameters, memo);

        // Q-29 A-U × Q-75: the fallback NAME is a written use of what it resolves to only when the
        // edge certainly selects it (LexicalFallbackSelection.Always — `5.X` is `X(5)`); a
        // structural hit is no lookup of the name at all, and a fallback the runtime receiver
        // decides stays a run-time question (its ambiguity is the evaluator's AmbiguousOpen).
        var fallbackSelection = dotCall.LexicalFallbackSelectionOf(missSelection);
        var (suppressed, receiver) = (memo.AmbiguousOpenUseSuppressed, memo.FallbackReceiver);
        memo.AmbiguousOpenUseSuppressed = fallbackSelection != LexicalFallbackSelection.Always;
        memo.FallbackReceiver = dotCall.Target;
        Expr rewrittenFallback;
        try
        {
            rewrittenFallback = RewriteParams(fallback, scope, parameters, memo);
        }
        finally
        {
            (memo.AmbiguousOpenUseSuppressed, memo.FallbackReceiver) = (suppressed, receiver);
        }

        // A fallback the runtime receiver decides (MAY) may be certain after all once implicit-argument resolution knows
        // the receiver (M4★): Q-29's ambiguity of its name, which only a certain one is a written use of, waits for that
        // decision (ProvisionalMiss) and keeps its place here — as do the closed-body check (CollectUndeclaredNames) and
        // a Grace marker on an intrinsic member (ReportIneffectiveGrace) that wait on the edge.
        if (fallbackSelection == LexicalFallbackSelection.Conditional
            && memo.Diagnostics is { } diagnostics
            && rewrittenFallback.UnwrapGraceOperand() is Expr.Resolve fallbackName
            && ElaboratedScopeLookup.FindAmbiguousOpenProviders(scope, fallbackName.Name) is { } providers)
        {
            var span = fallbackName.Span ?? memo.Run.ImportSite;
            var anchor = diagnostics.ReserveAnchor();
            var miss = memo.Run.ProvisionalMissOf(dotCall, scope);
            miss.Depend(new DeferredFallbackCheck(() =>
            {
                if (!miss.IsCertain)
                    return;
                using var place = diagnostics.InsertingAt(anchor);
                diagnostics.Add(new Diagnostic(FormatAmbiguousOpenUse(fallbackName.Name, providers), DiagnosticSeverity.Error, span)
                {
                    Code = DiagnosticCode.AmbiguousOpen,
                });
            }));
        }

        // The same MAY -> MUST transition can establish that `load` is a written value use.
        // Read binding availability now from Q1; the delayed check retains no operation and uses
        // the established receiver verdict, anchor and per-region diagnostic deduplication.
        if (fallbackSelection == LexicalFallbackSelection.Conditional
            && memo.Diagnostics is { } loadDiagnostics
            && rewrittenFallback.UnwrapGraceOperand() is Expr.Resolve loadName
            && HasNoRuntimeLoadBinding(loadName, scope))
        {
            var span = loadName.Span ?? memo.Run.ImportSite;
            var reported = memo.ReportedUnboundLoads ??= new(ReferenceEqualityComparer.Instance);
            var anchor = loadDiagnostics.ReserveAnchor();
            var miss = memo.Run.ProvisionalMissOf(dotCall, scope);
            miss.Depend(new DeferredFallbackCheck(() =>
            {
                if (!miss.IsCertain || !reported.Add(loadName))
                    return;
                using var place = loadDiagnostics.InsertingAt(anchor);
                loadDiagnostics.Report(DiagnosticCode.UnboundLoadReference, UnboundLoadReferenceMessage, span);
            }));
        }

        // The promotion note this collection recorded for the edge's fallback
        // occurrence travels on the rewritten edge, so the post-exposure
        // finalizer can re-examine the edge against the completed tree. An edge
        // this collection recorded nothing for keeps the note it already carries.
        return dotCall with
        {
            Target = rewrittenTarget,
            Args = rewrittenArgs,
            LexicalFallback = rewrittenFallback,
            ElaboratedMissSelection = missSelection,
            InferredFallbackProvenance = memo.DotMembers is { } dotMembers && dotMembers.TryGetValue(dotCall, out var provenance)
                ? provenance
                : dotCall.InferredFallbackProvenance,
            ProvisionalMiss = memo.Run.ExistingProvisionalMissOf(dotCall, scope) ?? dotCall.ProvisionalMiss,
        };
    }

    /// <summary>
    /// Region-memoized nested-algorithm processing for the rewrite walk: two distinct
    /// <see cref="Expr.AlgorithmExpr"/> wrappers over ONE shared algorithm elaborate it once.
    /// </summary>
    private static Algorithm RewriteSharedAlgorithm(
        Algorithm alg,
        SourceSpan? importSite,
        ElaboratedPropertyScope scope,
        ParameterOwnership parameters,
        RewriteWalkMemo memo)
    {
        memo.Algorithms ??= new(ReferenceEqualityComparer.Instance);
        if (!memo.Algorithms.TryGetValue(alg, out var processedAlg))
        {
            using var site = memo.Run.EnterImportSite(importSite);
            processedAlg = ProcessAlgorithm(
                alg, scope, parameters, memo.Diagnostics, memo.Observations, memo.Run);
            memo.Algorithms[alg] = processedAlg;
        }

        return processedAlg;
    }

    /// <summary>
    /// Processes transparent expressions inside an open target (capture rows, list elements,
    /// argument slots). Open-target regions always start with empty parameter ownership;
    /// only their nested algorithms introduce parameters.
    /// </summary>
    private static Expr ProcessExpr(
        Expr expr,
        ElaboratedPropertyScope scope,
        OpenWalkMemo memo)
    {
        FrontEndStack.Ensure();
        // DAG-safety: one rewrite per shared node reference per open-target region. The
        // transparent walk keeps its own map — the same node can also be reached by
        // ProcessOpenExpr, whose open-form rewriting legitimately differs.
        if (!AstTraversalDagSafety.HasTraversableExprChildren(expr))
            return ProcessExprCore(expr, scope, memo);

        memo.TransparentRewrites ??= new(ReferenceEqualityComparer.Instance);
        if (memo.TransparentRewrites.TryGetValue(expr, out var rewritten))
            return rewritten;

        memo.Observations?.RecordDetectorRewriteExpansion();
        rewritten = ProcessExprCore(expr, scope, memo);
        memo.TransparentRewrites[expr] = rewritten;
        return rewritten;
    }

    private static Expr ProcessExprCore(
        Expr expr,
        ElaboratedPropertyScope scope,
        OpenWalkMemo memo)
    {
        return expr switch
        {
            Expr.Grace(var inner, _) => ProcessExpr(inner, scope, memo),
            Expr.AlgorithmExpr block => block with
            {
                Algorithm = ProcessSharedTransparentAlgorithm(block.Algorithm, ImportSite.OfBlock(block), scope, memo),
            },
            Expr.Capture capture => capture with
            {
                Body = new OutputBundle(
                    capture.Body.Select(row => ProcessExpr(row, scope, memo)).ToList()),
            },
            Expr.Call call => call with
            {
                Function = ProcessExpr(call.Function, scope, memo),
                Args = new OutputBundle(call.Args.Select(argExpr => ProcessExpr(argExpr, scope, memo)).ToList()),
            },
            Expr.Binary binary => binary with
            {
                Left = ProcessExpr(binary.Left, scope, memo),
                Right = ProcessExpr(binary.Right, scope, memo),
            },
            Expr.Comparison comparison => comparison with
            {
                First = ProcessExpr(comparison.First, scope, memo),
                Links = AstHelpers.RewriteComparisonLinks(comparison.Links, operand => ProcessExpr(operand, scope, memo)),
            },
            Expr.Unary unary => unary with { Operand = ProcessExpr(unary.Operand, scope, memo) },
            Expr.Index index => index with
            {
                Target = ProcessExpr(index.Target, scope, memo),
                Selectors = index.Selectors.Select(selector => ProcessExpr(selector, scope, memo)).ToList(),
            },
            Expr.SequenceSpread spread => spread with { Operand = ProcessExpr(spread.Operand, scope, memo) },
            Expr.ListLiteral list => list with { Items = list.Items.Select(item => ProcessExpr(item, scope, memo)).ToList() },
            // The detector is the normalization owner: every DotCall it emits
            // carries an EXPLICIT fallback identity (null is only a
            // host-construction shorthand for Resolve(Name)).
            Expr.DotCall dotCall => dotCall with
            {
                Target = ProcessExpr(dotCall.Target, scope, memo),
                Args = dotCall.Args is { } da
                    ? new OutputBundle(da.Select(argExpr => ProcessExpr(argExpr, scope, memo)).ToList())
                    : null,
                LexicalFallback = ProcessExpr(
                    dotCall.EffectiveLexicalFallback, scope, memo),
            },
            // Intentional leaves: bare references and literals rewrite nothing
            // in a transparent context (parameter classification happened in
            // the owning algorithm's collection walk).
            Expr.Resolve or Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral
                or Expr.EmptySequence or Expr.NativeCall => expr,
        };
    }

    /// <summary>
    /// Region-memoized nested-algorithm processing for the transparent open-region walk:
    /// two distinct <see cref="Expr.AlgorithmExpr"/> wrappers over ONE shared algorithm
    /// elaborate it once (constant region context — same scope, same captured-name content,
    /// no diagnostics sink on this path, exactly as before).
    /// </summary>
    private static Algorithm ProcessSharedTransparentAlgorithm(
        Algorithm alg,
        SourceSpan? importSite,
        ElaboratedPropertyScope scope,
        OpenWalkMemo memo)
    {
        memo.TransparentAlgorithms ??= new(ReferenceEqualityComparer.Instance);
        if (!memo.TransparentAlgorithms.TryGetValue(alg, out var processed))
        {
            using var site = memo.Run.EnterImportSite(importSite);
            processed = ProcessAlgorithm(alg, scope, ParameterOwnership.Empty, diagnostics: null, memo.Observations, memo.Run);
            memo.TransparentAlgorithms[alg] = processed;
        }

        return processed;
    }

    /// <summary>
    /// Whether the name is already bound and therefore must NOT be promoted to a
    /// new implicit parameter: a parameter binding is in scope, or lexical lookup
    /// finds a property (direct or open-provided). This is the PROMOTION question
    /// and is deliberately independent of the ownership question — which of the
    /// two bindings a bound name selects is <see cref="ShouldRewriteAsParam"/>.
    /// </summary>
    private static bool IsBoundName(
        string name,
        ElaboratedPropertyScope scope)
        => scope.StaticContext!.Operation.Binding(scope.StaticContext.Key, name).Kind != StaticFactKind.Missing;

    /// <summary>
    /// The first written occurrence of an undeclared name: its span, and — when that occurrence is
    /// the member token of a dot edge whose MUST-selected fallback name the check charged (Q-75
    /// F-A) — the edge, so the report is worded as that edge's call.
    /// </summary>
    private readonly record struct FirstOccurrence(SourceSpan Span, Expr.DotCall? MemberOf);

    /// <summary>
    /// One dot edge whose MUST-selected fallback name a closed body's check charged: its receiver's provider, and whether
    /// the name is the CALLEE of the call a marked extension edge is (declaration-level output spreading, D1), so that it
    /// occurs before the receiver and not after it (DOT-05). The collection walk decides it once
    /// (<see cref="LoweredReceiverMarker"/>); the span search reads it here and decides nothing.
    /// </summary>
    private readonly record struct CheckedFallback(StaticStructuralMemberProvider Receiver, bool IsCallee);

    /// <summary>
    /// The FIRST written occurrence of each of <paramref name="names"/> in <paramref name="exprs"/>
    /// — left to right, depth first, in the collection's own occurrence order (a dot edge's
    /// receiver, then its member token when <paramref name="checkedFallbacks"/> charged its
    /// fallback name, then its written arguments; the member token first where it is the callee of a
    /// marked extension edge, <see cref="CheckedFallback.IsCallee"/>) — found in ONE walk. Reporting the undeclared
    /// names of one body used to search the whole body once per name, so a body of K undeclared
    /// names cost K full walks: time quadratic in the body (a 200 KB list of distinct names took
    /// 11 s). An occurrence without a span (imported content) is skipped, exactly as the per-name
    /// search skipped it; a name found nowhere is simply absent, and its diagnostic is positioned
    /// at the import site. A member token of an edge the check did not charge (a structural member,
    /// a MAY-selected fallback) is no occurrence of its name.
    /// <para>DAG-safe: a shared subtree is expanded once — a later reach can only find an
    /// occurrence the first reach already recorded — and the walk stops once every name is
    /// found. Iterative, so it adds no recursion to the calibrated detector frames.</para>
    /// </summary>
    private static Dictionary<string, FirstOccurrence> FindFirstResolveSpans(
        IReadOnlyList<Expr> exprs,
        IReadOnlyCollection<string> names,
        FrontEndTraversalObservations? observations,
        IReadOnlyDictionary<Expr.DotCall, CheckedFallback>? checkedFallbacks)
    {
        var found = new Dictionary<string, FirstOccurrence>(StringComparer.Ordinal);
        var wanted = new HashSet<string>(names, StringComparer.Ordinal);
        if (wanted.Count == 0)
            return found;

        var expanded = new HashSet<Expr>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<(Expr Expr, Expr.DotCall? MemberOf)>();
        for (var index = exprs.Count - 1; index >= 0; index--)
            pending.Push((exprs[index], null));

        while (found.Count < wanted.Count && pending.TryPop(out var entry))
        {
            var expr = entry.Expr;
            if (expr is Expr.Resolve resolve)
            {
                if (resolve.Span is { } span && wanted.Contains(resolve.Name))
                    found.TryAdd(resolve.Name, new FirstOccurrence(span, entry.MemberOf));
                continue;
            }

            if (!AstTraversalDagSafety.HasTraversableExprChildren(expr) || !expanded.Add(expr))
                continue;

            observations?.RecordDetectorSpanSearchExpansion();
            var children = SpanSearchChildren(expr);
            for (var index = children.Count - 1; index >= 1; index--)
                pending.Push((children[index], null));

            // A checked member token sits after the receiver (a dot edge's child 0) and before its
            // written arguments — the collection's own occurrence order (DOT-05) — and before the
            // receiver where it is the callee of a marked extension edge (D1).
            if (expr is Expr.DotCall checkedEdge && checkedFallbacks is not null
                && checkedFallbacks.TryGetValue(checkedEdge, out var checkedFallback))
            {
                (Expr, Expr.DotCall?) member = (checkedEdge.EffectiveLexicalFallback.UnwrapGraceOperand(), checkedEdge);
                (Expr, Expr.DotCall?) receiver = (children[0], null);
                pending.Push(checkedFallback.IsCallee ? receiver : member);
                pending.Push(checkedFallback.IsCallee ? member : receiver);
            }
            else if (children.Count > 0)
            {
                pending.Push((children[0], null));
            }
        }

        return found;
    }

    /// <summary>
    /// The children <see cref="FindFirstResolveSpans"/> searches, in written order. Compiler-
    /// exhaustive over the closed <see cref="Expr"/> hierarchy. (A dot edge's member token is not
    /// a child: it is an occurrence only for an edge whose fallback name the check charged, which
    /// <see cref="FindFirstResolveSpans"/> inserts beside the receiver.)
    /// </summary>
    private static IReadOnlyList<Expr> SpanSearchChildren(Expr expr) => expr switch
    {
        Expr.Grace grace => [grace.Inner],
        Expr.Binary binary => [binary.Left, binary.Right],
        Expr.Comparison comparison => [comparison.First, .. comparison.Links.Select(static link => link.Operand)],
        Expr.Unary unary => [unary.Operand],
        Expr.Index index => [index.Target, .. index.Selectors],
        Expr.SequenceSpread spread => [spread.Operand],
        Expr.ListLiteral list => list.Items,
        Expr.DotCall dotCall => dotCall.Args is { } args ? [dotCall.Target, .. args] : [dotCall.Target],
        // A scope-owning block owns its names (CollectFreeParams never enters it): an
        // occurrence inside it is bound there — by its own property, parameter, or open —
        // or reported by its own elaboration, never the free occurrence of THIS level.
        // Descending here positioned `F(n) = { X = 1  X } + X` at the block's bound `X`.
        Expr.AlgorithmExpr => [],
        Expr.Capture capture => capture.Body,
        Expr.Call call => [call.Function, .. call.Args],
        // Leaves: a Resolve is decided by the walk itself; the others hold no written name.
        Expr.Resolve or Expr.Param or Expr.Num or Expr.StringLiteral or Expr.BoolLiteral
            or Expr.EmptySequence or Expr.NativeCall => [],
    };
}

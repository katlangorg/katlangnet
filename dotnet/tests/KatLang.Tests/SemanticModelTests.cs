using KatLang.Semantics;

namespace KatLang.Tests;

public class SemanticModelTests
{
    [Fact]
    public void RuntimeReferenceInNestedDeconstructionSources_RetainsItsLexicalFallback()
    {
        const string source = """
            Pair(v) = (v, v + 1)
            F(y) = {
              a, b = {
                c, d = { public L = y }.L.Pair
                c, d
              }
              a, b
            }
            F(1)
            """;
        var model = SemanticModelBuilder.Build(SourceProvenance.ParseValid(source).Parsed);
        var member = Assert.Single(model.IdentifierResolutions,
            resolution => resolution.Occurrence is { Kind: OccurrenceKind.DotMemberReference, Name: "Pair" });
        Assert.Equal(IdentifierClassification.PropertyReference, member.Classification);
        Assert.Same(Assert.Single(model.FindDeclarations("Pair")), member.ResolvedDeclaration);
    }

    /// <summary>
    /// Final audit (September 2026): the parser's recovery placeholder for a malformed
    /// binding pattern (`F(*) = …` binds a spanless synthetic parameter so the clause keeps
    /// its shape) is not source-backed, so the semantic model declares no symbol for it —
    /// it used to surface in completion inside the clause body. The recovery itself is
    /// unchanged: the diagnostic is reported and the clause's real content is analyzed.
    /// </summary>
    [Fact]
    public void RecoveryPlaceholderParameter_NeverSurfacesAsAVisibleSymbol()
    {
        const string source = "F(*) = 5\nF(1)";
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        Assert.Contains(parsed.Diagnostics, d => d.Code == DiagnosticCode.InvalidCollectMarker);
        var clause = Assert.Single(parsed.Root.Properties, p => p.Name == "F");
        var written = Assert.IsType<Algorithm.User>(clause.Value);
        Assert.True(written.HasExplicitParameterList);
        var placeholderName = Assert.Single(written.Parameters, p => p.Span is null).Name;

        var model = SemanticModelBuilder.Build(parsed.Parsed);
        Assert.DoesNotContain(model.GetVisibleSymbolsAt(new SourcePosition(1, 8)), s => s.Name == placeholderName);
        Assert.DoesNotContain(model.GetVisibleSymbolsAt(new SourcePosition(2, 1)), s => s.Name == placeholderName);
        Assert.DoesNotContain(model.ScopeVisibilities.SelectMany(v => v.Symbols), s => s.Name == placeholderName);
        Assert.DoesNotContain(model.Declarations, d => d.Name == placeholderName);
        Assert.DoesNotContain(model.IdentifierResolutions, r => r.Occurrence.Name == placeholderName);
        Assert.DoesNotContain(placeholderName, SingleProperty(model, "F").DisplaySignature);
        Assert.Equal("F(?)", SingleProperty(model, "F").DisplaySignature);
    }

    [Fact]
    public void RecoveryPlaceholderSignatures_KeepSlotsButNeverExposeSyntheticNames()
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics("F((x, @)) = x\nG(0, @) = 1\nG(x, y) = x");
        var model = SemanticModelBuilder.Build(parsed.Parsed);
        Assert.Equal("F((x, ?))", SingleProperty(model, "F").DisplaySignature);
        var branches = SingleProperty(model, "G").ConditionalBranches;
        Assert.Equal("G(0, ?)", branches[0].HeadText);
        Assert.Empty(branches[0].BinderNames);
        Assert.Equal(new[] { "x", "y" }, branches[1].BinderNames);
    }

    [Theory]
    [InlineData("F(x @ y) = x\nF(a) = a", "F(a)")]
    [InlineData("F(x +) = x\nF(a, b) = a", "F(a, b)")]
    [InlineData("F(x +) = x\nF(y +) = y", "F")]
    public void RecoveredClause_DoesNotDetermineFamilySignature(string source, string signature)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var model = SemanticModelBuilder.Build(parsed.Parsed);
        Assert.Equal(signature, SingleProperty(model, "F").DisplaySignature);
    }

    [Fact]
    public void WrittenEmptyParameterList_IsKeptInSignatureInformation_AndDeclaresNoParameter()
    {
        // Q-46: `UnitPrice() = …` has a written, empty parameter list; `Plain = …` has none.
        var model = BuildModel("BasePrice = 100\nUnitPrice() = BasePrice + 5\nPlain = BasePrice + 5\nUnitPrice, UnitPrice(), Plain");

        // The declaration: one plain signature with no parameter, shown with its written parentheses.
        var declared = PropertyAt(model, 2, 1);
        AssertPropertySignature(declared, "UnitPrice()");
        var signature = Assert.Single(declared.Signatures);
        Assert.Equal(PropertyCallStyle.Plain, signature.CallStyle);
        Assert.Equal("UnitPrice()", signature.DisplayText);
        Assert.Empty(signature.Parameters);
        Assert.False(declared.SupportsLexicalDotCall);

        // The read and the call resolve to that one declaration and show the same head.
        foreach (var column in new[] { 1, 12 })
        {
            var reference = ResolutionAt(model, 4, column);
            Assert.Equal(IdentifierClassification.PropertyReference, reference.Classification);
            AssertSpan(reference.ResolvedDeclaration!.Span, 2, 1, 2, 10);
            Assert.Equal("UnitPrice()", reference.ResolvedProperty!.DisplaySignature);
        }

        // The closed empty list declares no parameter: its body's name is the root property, and no
        // parameter is visible inside it.
        Assert.Equal(IdentifierClassification.PropertyReference, ResolutionAt(model, 2, 15).Classification);
        Assert.DoesNotContain(
            model.GetVisibleSymbolsAt(new SourcePosition(2, 15)),
            static symbol => symbol.Classification is IdentifierClassification.ExplicitParameterReference
                or IdentifierClassification.ExplicitParameterDefinition
                or IdentifierClassification.ImplicitParameterReference);

        // A declaration without a list has no signature and shows its bare name.
        var plain = SingleProperty(model, "Plain");
        AssertPropertySignature(plain, "Plain");
        Assert.Empty(plain.Signatures);
    }

    [Fact]
    public async Task RecoveredClause_DeferredModulePreparationPreservesTheCleanSignature()
    {
        var downloads = 0;
        var parsed = await Parser.ParseAsync(
            "F(x +) = { open 'https://katlang.org/module.kat'\nx }\nF(a, b) = a",
            new RunOptions
            {
                DownloadCode = (_, _) =>
                {
                    downloads++;
                    return ValueTask.FromResult("public Value = 1");
                },
            });
        Assert.True(parsed.HasErrors);
        var model = SemanticModelBuilder.Build(parsed);
        Assert.Equal("F(a, b)", SingleProperty(model, "F").DisplaySignature);
        Assert.Equal(0, downloads);
    }

    [Fact]
    public void SameOwnerCollision_RecoveryRetainsParameterAndPropertyDeclarationIdentity()
    {
        const string source = "Outer(v) = {\n    v = 5\n    Inner = v + 1\n    Inner + v\n}\nOuter(7)";
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        Assert.Equal(DiagnosticCode.ParameterPropertyCollision, Assert.Single(parsed.Diagnostics).Code);
        for (var analysis = 0; analysis < 2; analysis++)
        {
            var model = SemanticModelBuilder.Build(parsed.Parsed);
            foreach (var line in new[] { 3, 4 })
            {
                var resolution = model.FindResolutionAt(new SourcePosition(line, 13));
                Assert.Equal(IdentifierClassification.ExplicitParameterReference, resolution!.Classification);
                Assert.Equal(new SourceSpan(1, 7, 1, 8), resolution.ResolvedDeclaration!.Span);
                Assert.Null(model.FindPropertyAt(new SourcePosition(line, 13)));
                var visible = Assert.Single(model.GetVisibleSymbolsAt(new SourcePosition(line, 13)), s => s.Name == "v");
                Assert.Equal(resolution.ResolvedDeclaration, visible.Declaration);
            }
            Assert.Equal(new SourceSpan(2, 5, 2, 6), model.FindPropertyAt(new SourcePosition(2, 5))!.Declaration!.Span);
        }
    }

    private static Func<string, CancellationToken, ValueTask<string>> MockDownloader(
        Dictionary<string, string> files)
    {
        return (url, _) =>
        {
            if (files.TryGetValue(url, out var content))
                return ValueTask.FromResult(content);

            var trimmed = url.TrimEnd('/');
            if (files.TryGetValue(trimmed, out content))
                return ValueTask.FromResult(content);

            throw new Exception($"404: {url}");
        };
    }

    private static SemanticModel BuildModel(string source, Dictionary<string, string>? remoteFiles = null)
    {
        // The in-memory downloader completes synchronously, so the async parse does
        // too; GetResult extracts the completed task's result without blocking.
        var parseResult = remoteFiles is null
            ? Parser.Parse(source)
            : Parser.ParseAsync(source, new RunOptions { DownloadCode = MockDownloader(remoteFiles) })
                .GetAwaiter().GetResult();
        Assert.False(
            parseResult.HasErrors,
            string.Join(Environment.NewLine, parseResult.Diagnostics.Select(d => d.Message)));
        return SemanticModelBuilder.Build(parseResult);
    }

    /// <summary>
    /// <see cref="BuildModel"/> for a source whose only errors are never-passing reads: the front end refuses it before
    /// it runs (owner decision of 2026-12-09, Option B), and the editor still publishes its model — the selection and
    /// classification these tests pin, which the refusal does not change.
    /// </summary>
    private static SemanticModel BuildModelAllowingNeverPassingReads(string source)
        => SemanticModelBuilder.Build(SourceProvenance.ParseAllowingNeverPassingReads(source).Parsed);

    /// <summary>The public run refuses <paramref name="source"/> before it runs, with never-passing reads only.</summary>
    private static void AssertRefusedBeforeRunning(string source)
    {
        var failure = Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run(source));
        Assert.All(failure.Errors, static error =>
        {
            Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
            Assert.EndsWith("can be active where this read is written.", error.Message, StringComparison.Ordinal);
        });
    }

    private static IdentifierResolution ResolutionAt(SemanticModel model, int line, int column)
        => Assert.IsType<IdentifierResolution>(model.FindResolutionAt(new SourcePosition(line, column)));

    private static PropertyInfo PropertyAt(SemanticModel model, int line, int column)
        => Assert.IsType<PropertyInfo>(model.FindPropertyAt(new SourcePosition(line, column)));

    private static PropertyInfo SingleProperty(SemanticModel model, string name)
        => Assert.Single(model.FindProperties(name));

    private static void AssertPropertySignature(PropertyInfo property, string expectedDisplaySignature, params string[] expectedParameters)
    {
        Assert.Equal(expectedDisplaySignature, property.DisplaySignature);
        Assert.Equal(expectedParameters, property.Parameters.Select(parameter => parameter.DisplayName).ToList());
    }

    // Half-open coordinates: endColumn is the column just past the identifier.
    private static void AssertSpan(SourceSpan span, int startLine, int startColumn, int endLine, int endColumn)
        => Assert.Equal(new SourceSpan(startLine, startColumn, endLine, endColumn), span);

    private static SourceSpan StringLiteralSpan(string source)
    {
        var (tokens, _) = Lexer.Tokenize(source);
        return Assert.Single(tokens, token => token.Kind == TokenKind.StringLiteral).Span;
    }

    // Half-open spans overlap when each starts before the other ends; a shared boundary is not an overlap.
    private static bool SpansOverlap(SourceSpan left, SourceSpan right)
        => left.Start < right.End && right.Start < left.End;

    private static void AssertNoIdentifierSemanticSiteOverlaps(SemanticModel model, SourceSpan span)
    {
        Assert.DoesNotContain(
            model.IdentifierOccurrences,
            occurrence => SpansOverlap(occurrence.Span, span));
        Assert.DoesNotContain(
            model.IdentifierResolutions,
            resolution => SpansOverlap(resolution.Occurrence.Span, span));
    }

    [Fact]
    public void Build_IdentifiersInsideListLiterals_ProduceResolutions()
    {
        var model = BuildModel("Alpha = 1\nBeta = 2\n[Alpha, Beta, 3]");

        var alphaDeclaration = Assert.Single(model.FindDeclarations("Alpha"));
        var alphaReference = Assert.Single(
            model.IdentifierResolutions,
            resolution => resolution.Occurrence.Name == "Alpha"
                && resolution.Occurrence.Kind == OccurrenceKind.ResolveReference);
        Assert.Equal(IdentifierClassification.PropertyReference, alphaReference.Classification);
        Assert.Equal(alphaDeclaration, alphaReference.ResolvedDeclaration);
        AssertSpan(alphaReference.Occurrence.Span, 3, 2, 3, 7);

        var betaReference = Assert.Single(
            model.IdentifierResolutions,
            resolution => resolution.Occurrence.Name == "Beta"
                && resolution.Occurrence.Kind == OccurrenceKind.ResolveReference);
        AssertSpan(betaReference.Occurrence.Span, 3, 9, 3, 13);
    }

    [Fact]
    public void Build_SourceCoordinates_AreOneBasedAndEndInclusive()
    {
        var model = BuildModel("Alpha = 123\nAlpha");

        var alphaDeclaration = Assert.Single(model.FindDeclarations("Alpha"));
        Assert.Equal(OccurrenceKind.PropertyDefinition, alphaDeclaration.Kind);
        AssertSpan(alphaDeclaration.Span, 1, 1, 1, 6);

        var alphaReference = Assert.Single(
            model.IdentifierResolutions,
            resolution => resolution.Occurrence.Name == "Alpha"
                && resolution.Occurrence.Kind == OccurrenceKind.ResolveReference);
        Assert.Equal(IdentifierClassification.PropertyReference, alphaReference.Classification);
        Assert.Equal(alphaDeclaration, alphaReference.ResolvedDeclaration);
        AssertSpan(alphaReference.Occurrence.Span, 2, 1, 2, 6);

        Assert.Equal(alphaReference, model.FindResolutionAt(new SourcePosition(2, 1)));
        Assert.Equal(alphaReference, model.FindResolutionAt(new SourcePosition(2, 3)));
        Assert.Equal(alphaReference, model.FindResolutionAt(new SourcePosition(2, 5)));
        Assert.Null(model.FindResolutionAt(new SourcePosition(2, 6)));
    }

    [Fact]
    public void Build_PropertyOnlyProgram_RemainsValidPropertyDefinition()
    {
        var parseResult = Parser.Parse("T = 4");
        Assert.False(
            parseResult.HasErrors,
            string.Join(Environment.NewLine, parseResult.Diagnostics.Select(d => d.Message)));

        var model = SemanticModelBuilder.Build(parseResult);

        var declaration = Assert.Single(model.FindDeclarations("T"));
        Assert.Equal(OccurrenceKind.PropertyDefinition, declaration.Kind);
        AssertSpan(declaration.Span, 1, 1, 1, 2);

        var resolution = ResolutionAt(model, 1, 1);
        Assert.Equal(IdentifierClassification.PropertyDefinition, resolution.Classification);
        Assert.Equal(declaration, resolution.ResolvedDeclaration);
        Assert.NotNull(resolution.ResolvedProperty);
    }

    [Fact]
    public void Build_OrdinaryAlgorithm_TracksExactDeclarationsAndReferences()
    {
        var model = BuildModel(
            """
            apply(x) = x
            apply(5)
            """);

        var applyDeclaration = Assert.Single(model.FindDeclarations("apply"));
        Assert.Equal(OccurrenceKind.PropertyDefinition, applyDeclaration.Kind);
        AssertSpan(applyDeclaration.Span, 1, 1, 1, 6);

        var xDeclaration = Assert.Single(model.FindDeclarations("x"));
        Assert.Equal(OccurrenceKind.ExplicitParameterDefinition, xDeclaration.Kind);
        AssertSpan(xDeclaration.Span, 1, 7, 1, 8);

        var xReference = ResolutionAt(model, 1, 12);
        Assert.Equal(OccurrenceKind.ParameterReference, xReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, xReference.Classification);
        Assert.Equal(xDeclaration, xReference.ResolvedDeclaration);

        var applyReference = ResolutionAt(model, 2, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, applyReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, applyReference.Classification);
        Assert.Equal(applyDeclaration, applyReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_CollectingBindingAndSpreadMarker_KeepSourceBackedNameSitesOnly()
    {
        const string source =
            """
            Pack(*items) = items
            Values = (1, 2)
            Pack(Values*)
            """;

        var parseResult = Parser.Parse(source);
        Assert.False(
            parseResult.HasErrors,
            string.Join(Environment.NewLine, parseResult.Diagnostics.Select(d => d.Message)));
        var model = SemanticModelBuilder.Build(parseResult);

        var itemsDeclaration = Assert.Single(model.FindDeclarations("items"));
        Assert.Equal(OccurrenceKind.ExplicitParameterDefinition, itemsDeclaration.Kind);
        AssertSpan(itemsDeclaration.Span, 1, 7, 1, 12);
        Assert.Equal(itemsDeclaration, ResolutionAt(model, 1, 16).ResolvedDeclaration);

        var pack = SingleProperty(model, "Pack");
        AssertPropertySignature(pack, "Pack(*items)", "*items");

        var valuesDeclaration = Assert.Single(model.FindDeclarations("Values"));
        var spreadOperand = ResolutionAt(model, 3, 6);
        Assert.Equal(IdentifierClassification.PropertyReference, spreadOperand.Classification);
        Assert.Equal(valuesDeclaration, spreadOperand.ResolvedDeclaration);

        // The prefix `*` collect marker is punctuation before the binding
        // name: the name is the declaration site and the marker produces no
        // identifier semantic site of its own.
        var packAlgorithm = Assert.Single(
            parseResult.Root.Properties,
            static property => property.Name == "Pack").Value;
        var parameter = Assert.Single(packAlgorithm.Parameters);
        Assert.Equal(ParameterKind.Collecting, parameter.Kind);
        AssertSpan(Assert.NotNull(parameter.CollectMarkerSpan), 1, 6, 1, 7);
        AssertNoIdentifierSemanticSiteOverlaps(model, Assert.NotNull(parameter.CollectMarkerSpan));

        var call = Assert.IsType<Expr.Call>(Assert.Single(parseResult.Root.Output));
        var spread = Assert.IsType<Expr.SequenceSpread>(Assert.Single(call.Args));
        Assert.IsType<Expr.Resolve>(spread.Operand);

        // The postfix `*` spread marker is punctuation too: no identifier
        // occurrence, symbol, or classification is created for it.
        var spreadMarkerSpan = Assert.IsType<SourceSpan>(spread.SpreadMarkerSpan);
        AssertSpan(spreadMarkerSpan, 3, 12, 3, 13);
        AssertNoIdentifierSemanticSiteOverlaps(model, spreadMarkerSpan);
    }

    [Fact]
    public void Build_SpreadMarker_CreatesNoIdentifierSemanticSites()
    {
        const string source =
            """
            A = (1, 2)
            A*, 997
            """;

        var parseResult = Parser.Parse(source);
        Assert.False(
            parseResult.HasErrors,
            string.Join(Environment.NewLine, parseResult.Diagnostics.Select(d => d.Message)));
        var model = SemanticModelBuilder.Build(parseResult);

        // The postfix `*` spread marker is punctuation, not an identifier: the
        // model creates no occurrence, no symbol, and no builtin classification
        // for it — only the operand keeps its identifier semantics.
        var spread = Assert.IsType<Expr.SequenceSpread>(parseResult.Root.Output[0]);
        var markerSpan = Assert.IsType<SourceSpan>(spread.SpreadMarkerSpan);
        AssertSpan(markerSpan, 2, 2, 2, 3);
        AssertNoIdentifierSemanticSiteOverlaps(model, markerSpan);
        Assert.Null(model.FindResolutionAt(new SourcePosition(2, 2)));

        var aDeclaration = Assert.Single(model.FindDeclarations("A"));
        var operandReference = ResolutionAt(model, 2, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, operandReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, operandReference.Classification);
        Assert.Equal(aDeclaration, operandReference.ResolvedDeclaration);
        AssertSpan(operandReference.Occurrence.Span, 2, 1, 2, 2);
    }

    [Fact]
    public void Build_FluentSpreadTargetAndExplicitCalleeShareImplicitParameterSemantics()
    {
        var model = BuildModel(
            """
            A = (1, 2)
            Explicit = Target(A*)
            Fluent = A*.Target
            """);

        var explicitProperty = SingleProperty(model, "Explicit");
        var fluentProperty = SingleProperty(model, "Fluent");
        Assert.Equal(
            explicitProperty.Parameters.Select(static parameter => (parameter.Name, parameter.Kind)),
            fluentProperty.Parameters.Select(static parameter => (parameter.Name, parameter.Kind)));
        Assert.Equal(
            [("Target", PropertyParameterKind.Implicit)],
            explicitProperty.Parameters.Select(static parameter => (parameter.Name, parameter.Kind)));

        var targetReferences = model.FindResolutions("Target").ToList();
        Assert.Equal(2, targetReferences.Count);
        Assert.All(
            targetReferences,
            static reference =>
            {
                Assert.Equal(OccurrenceKind.ParameterReference, reference.Occurrence.Kind);
                Assert.Equal(IdentifierClassification.ImplicitParameterReference, reference.Classification);
                Assert.Null(reference.ResolvedDeclaration);
                Assert.Null(reference.ResolvedProperty);
            });
    }

    [Fact]
    public void Build_UserDefinedSpreadName_ResolvesAsOrdinaryProperty()
    {
        var model = BuildModel(
            """
            spread = 5
            spread
            """);

        // `spread` is no longer a reserved intrinsic name: a user-defined
        // property named `spread` declares and resolves ordinarily.
        var spreadDeclaration = Assert.Single(model.FindDeclarations("spread"));
        Assert.Equal(OccurrenceKind.PropertyDefinition, spreadDeclaration.Kind);
        AssertSpan(spreadDeclaration.Span, 1, 1, 1, 7);

        var spreadReference = Assert.Single(
            model.IdentifierResolutions,
            resolution => resolution.Occurrence.Name == "spread"
                && resolution.Occurrence.Kind == OccurrenceKind.ResolveReference);
        Assert.Equal(IdentifierClassification.PropertyReference, spreadReference.Classification);
        Assert.Equal(spreadDeclaration, spreadReference.ResolvedDeclaration);
        AssertSpan(spreadReference.Occurrence.Span, 2, 1, 2, 7);
        Assert.Equal("spread", Assert.IsType<PropertyInfo>(spreadReference.ResolvedProperty).Name);
    }

    [Fact]
    public void Build_DeconstructionAssignment_TracksSourceBackedTargetDeclarations()
    {
        var model = BuildModel(
            """
            A = 1, 2, 3, 4, 5
            x, *y, z = A
            x + y.sum + z
            """);

        var xDeclaration = Assert.Single(model.FindDeclarations("x"));
        Assert.Equal(OccurrenceKind.PropertyDefinition, xDeclaration.Kind);
        AssertSpan(xDeclaration.Span, 2, 1, 2, 2);

        var yDeclaration = Assert.Single(model.FindDeclarations("y"));
        Assert.Equal(OccurrenceKind.PropertyDefinition, yDeclaration.Kind);
        AssertSpan(yDeclaration.Span, 2, 5, 2, 6);

        var zDeclaration = Assert.Single(model.FindDeclarations("z"));
        Assert.Equal(OccurrenceKind.PropertyDefinition, zDeclaration.Kind);
        AssertSpan(zDeclaration.Span, 2, 8, 2, 9);

        // The synthetic shared-source property and the helper constructs that bind
        // the right-hand side carry no source spans, so no synthetic property ever
        // surfaces as a declaration or as property metadata, while the real
        // deconstructed variables remain visible.
        Assert.DoesNotContain(model.PropertyInfos, propertyInfo => propertyInfo.Name.StartsWith('$'));
        Assert.Single(model.FindProperties("x"));
        Assert.Single(model.FindProperties("y"));
        Assert.Single(model.FindProperties("z"));

        // The right-hand side resolves to the source property exactly once.
        var aDeclaration = Assert.Single(model.FindDeclarations("A"));
        var aReference = ResolutionAt(model, 2, 12);
        Assert.Equal(IdentifierClassification.PropertyReference, aReference.Classification);
        Assert.Equal(aDeclaration, aReference.ResolvedDeclaration);

        // Later uses resolve to the deconstructed property declarations.
        Assert.Equal(xDeclaration, ResolutionAt(model, 3, 1).ResolvedDeclaration);
    }

    [Fact]
    public void Build_DeconstructionRhsImplicitName_HasOnlyWrittenProvenance()
    {
        var model = BuildModel("F = {\n a, b = x, 10\n a + b\n}\nF(1)");
        var reference = Assert.Single(model.FindResolutions("x"));
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, reference.Classification);
        AssertSpan(reference.Occurrence.Span, 2, 9, 2, 10);
        Assert.Empty(model.FindDeclarations("x"));
        Assert.DoesNotContain(model.PropertyInfos, property => property.Name.StartsWith('$'));
        Assert.DoesNotContain(model.IdentifierResolutions, resolution => resolution.Occurrence.Name.StartsWith('$'));
    }

    [Fact]
    public void Build_RepeatedOrdinaryBinder_ReferencesFirstDeclaration()
    {
        var model = BuildModel("F(x, x) = x");

        var declaration = Assert.Single(model.FindDeclarations("x"));
        AssertSpan(declaration.Span, 1, 3, 1, 4);

        var repeatedBinder = ResolutionAt(model, 1, 6);
        Assert.Equal(OccurrenceKind.ParameterReference, repeatedBinder.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, repeatedBinder.Classification);
        Assert.Equal(declaration, repeatedBinder.ResolvedDeclaration);

        var bodyReference = ResolutionAt(model, 1, 11);
        Assert.Equal(declaration, bodyReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_NestedScope_PrefersInnerPropertyOverOuterProperty()
    {
        var model = BuildModel(
            """
            x = 1
            inner = {
            x = 2
            result = x
            }
            inner
            """);

        var xDeclarations = model.FindDeclarations("x").ToList();
        Assert.Equal(2, xDeclarations.Count);
        var innerXDeclaration = xDeclarations.Single(d => d.Span.Start.Line == 3);
        AssertSpan(innerXDeclaration.Span, 3, 1, 3, 2);

        var innerXReference = ResolutionAt(model, 4, 10);
        Assert.Equal(IdentifierClassification.PropertyReference, innerXReference.Classification);
        Assert.Equal(innerXDeclaration, innerXReference.ResolvedDeclaration);

        var innerDeclaration = Assert.Single(model.FindDeclarations("inner"));
        var innerReference = ResolutionAt(model, 6, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, innerReference.Classification);
        Assert.Equal(innerDeclaration, innerReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_ConditionalAlgorithm_ClassifiesBinderDefinitionsAndReferences()
    {
        var model = BuildModel(
            """
            f(0) = 0
            f(x) = x
            f(1)
            """);

        var fDeclarations = model.FindDeclarations("f").ToList();
        Assert.Equal(2, fDeclarations.Count);
        Assert.Contains(fDeclarations, declaration => declaration.Span.Start.Line == 1);
        Assert.Contains(fDeclarations, declaration => declaration.Span.Start.Line == 2);

        var xDeclaration = Assert.Single(model.FindDeclarations("x"));
        Assert.Equal(OccurrenceKind.ConditionalBinderDefinition, xDeclaration.Kind);
        AssertSpan(xDeclaration.Span, 2, 3, 2, 4);

        var xReference = ResolutionAt(model, 2, 8);
        Assert.Equal(OccurrenceKind.ParameterReference, xReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ConditionalBinderReference, xReference.Classification);
        Assert.Equal(xDeclaration, xReference.ResolvedDeclaration);

        var fReference = ResolutionAt(model, 3, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, fReference.Classification);
        Assert.Equal(fDeclarations[0], fReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_RepeatedConditionalBinder_ReferencesFirstBranchDeclaration()
    {
        var model = BuildModel(
            """
            Equal(x, x) = 1
            Equal(x, y) = 0
            """);

        var firstBranchDeclaration = model.FindDeclarations("x")
            .Single(declaration => declaration.Span.Start.Line == 1);
        AssertSpan(firstBranchDeclaration.Span, 1, 7, 1, 8);

        var repeatedBinder = ResolutionAt(model, 1, 10);
        Assert.Equal(OccurrenceKind.ParameterReference, repeatedBinder.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ConditionalBinderReference, repeatedBinder.Classification);
        Assert.Equal(firstBranchDeclaration, repeatedBinder.ResolvedDeclaration);
    }

    [Fact]
    public void Build_OpenLookup_AllowsPrivateHeadButRequiresPublicIntermediateAndMember()
    {
        var model = BuildModel(
            """
            open outer.inner
            outer = {
            public inner = {
            public val = 1
            }
            }
            val
            """);

        var outerDeclaration = Assert.Single(model.FindDeclarations("outer"));
        AssertSpan(outerDeclaration.Span, 2, 1, 2, 6);

        var innerDeclaration = Assert.Single(model.FindDeclarations("inner"));
        AssertSpan(innerDeclaration.Span, 3, 8, 3, 13);

        var valDeclaration = Assert.Single(model.FindDeclarations("val"));
        AssertSpan(valDeclaration.Span, 4, 8, 4, 11);

        var outerOpenReference = ResolutionAt(model, 1, 6);
        Assert.Equal(OccurrenceKind.OpenTargetReference, outerOpenReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.OpenTarget, outerOpenReference.Classification);
        Assert.Equal(outerDeclaration, outerOpenReference.ResolvedDeclaration);

        var innerOpenReference = ResolutionAt(model, 1, 12);
        Assert.Equal(OccurrenceKind.OpenTargetMemberReference, innerOpenReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.OpenTarget, innerOpenReference.Classification);
        Assert.Equal(innerDeclaration, innerOpenReference.ResolvedDeclaration);

        var valReference = ResolutionAt(model, 7, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, valReference.Classification);
        Assert.Equal(valDeclaration, valReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_OpenStringLiteralSugar_DoesNotEmitIdentifierSemanticsOnUrlSpan()
    {
        var source = """
            open 'https://katlang.org/algorithm.kat'
            1
            """;
        var remoteFiles = new Dictionary<string, string>
        {
            ["https://katlang.org/algorithm.kat"] = "\n\npublic Remote = 1"
        };

        var model = BuildModel(source, remoteFiles);
        var urlSpan = StringLiteralSpan(source);

        Assert.Null(model.FindResolutionAt(new SourcePosition(urlSpan.Start.Line, urlSpan.Start.Column)));
        AssertNoIdentifierSemanticSiteOverlaps(model, urlSpan);
    }

    [Fact]
    public void Build_OpenMath_StillResolvesRealIdentifierTarget()
    {
        var model = BuildModel(
            """
            open Math
            Pi
            """);

        var mathReference = ResolutionAt(model, 1, 6);
        Assert.Equal(OccurrenceKind.OpenTargetReference, mathReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.OpenTarget, mathReference.Classification);
        Assert.Equal("Math", mathReference.Occurrence.Name);

        var piReference = ResolutionAt(model, 2, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, piReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, piReference.Classification);
    }

    [Fact]
    public void Build_OpenLibSub_StillResolvesRealIdentifierTargets()
    {
        var model = BuildModel(
            """
            open Lib.Sub
            Lib = {
            public Sub = {
            public Value = 1
            }
            }
            Value
            """);

        var libDeclaration = Assert.Single(model.FindDeclarations("Lib"));
        var subDeclaration = Assert.Single(model.FindDeclarations("Sub"));
        var valueDeclaration = Assert.Single(model.FindDeclarations("Value"));

        var libOpenReference = ResolutionAt(model, 1, 6);
        Assert.Equal(OccurrenceKind.OpenTargetReference, libOpenReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.OpenTarget, libOpenReference.Classification);
        Assert.Equal(libDeclaration, libOpenReference.ResolvedDeclaration);

        var subOpenReference = ResolutionAt(model, 1, 10);
        Assert.Equal(OccurrenceKind.OpenTargetMemberReference, subOpenReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.OpenTarget, subOpenReference.Classification);
        Assert.Equal(subDeclaration, subOpenReference.ResolvedDeclaration);

        var valueReference = ResolutionAt(model, 7, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, valueReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, valueReference.Classification);
        Assert.Equal(valueDeclaration, valueReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_DotCall_UsesStructuralLookupExactFallbackAndBuiltinClassification()
    {
        var model = BuildModel(
            """
            public prop = 1
            public lib = {
            public val = 1
            }
            use(x) = x.prop
            lib.val
            1.prop
            Math.Pi
            """);

        var propDeclaration = Assert.Single(model.FindDeclarations("prop"));
        AssertSpan(propDeclaration.Span, 1, 8, 1, 12);

        var valDeclaration = Assert.Single(model.FindDeclarations("val"));
        AssertSpan(valDeclaration.Span, 3, 8, 3, 11);

        var parameterFallbackMember = ResolutionAt(model, 5, 12);
        Assert.Equal(OccurrenceKind.DotMemberReference, parameterFallbackMember.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, parameterFallbackMember.Classification);
        Assert.Equal(propDeclaration, parameterFallbackMember.ResolvedDeclaration);

        var structuralMember = ResolutionAt(model, 6, 5);
        Assert.Equal(IdentifierClassification.PropertyReference, structuralMember.Classification);
        Assert.Equal(valDeclaration, structuralMember.ResolvedDeclaration);

        var fallbackMember = ResolutionAt(model, 7, 3);
        Assert.Equal(IdentifierClassification.PropertyReference, fallbackMember.Classification);
        Assert.Equal(propDeclaration, fallbackMember.ResolvedDeclaration);

        var builtinMember = ResolutionAt(model, 8, 6);
        Assert.Equal(IdentifierClassification.Builtin, builtinMember.Classification);
        Assert.Null(builtinMember.ResolvedDeclaration);
    }

    [Fact]
    public void Build_DotCall_ImplicitParameterReceiverUsesLexicalPropertyFallback()
    {
        var model = BuildModel(
            """
            public _x = 0
            public _y = 1
            X = v[_x]
            Y = v[_y]
            public Vector = x, y
            public Neg = Vector(-v[_x], -v[_y])
            public Scale = Vector(q~*v[_x], q*v[_y])
            public Add(*vectors) = Vector(vectors.map(X).sum, vectors.map(Y).sum)
            public Subtract = a.Add(b.Neg)
            """);

        var addDeclaration = Assert.Single(model.FindDeclarations("Add"));
        var negDeclaration = Assert.Single(model.FindDeclarations("Neg"));

        var addReference = ResolutionAt(model, 9, 21);
        Assert.Equal(OccurrenceKind.DotMemberReference, addReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, addReference.Classification);
        Assert.Equal(addDeclaration, addReference.ResolvedDeclaration);
        Assert.Equal("Add", addReference.ResolvedProperty?.Name);

        var negReference = ResolutionAt(model, 9, 27);
        Assert.Equal(OccurrenceKind.DotMemberReference, negReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, negReference.Classification);
        Assert.Equal(negDeclaration, negReference.ResolvedDeclaration);
        Assert.Equal("Neg", negReference.ResolvedProperty?.Name);
    }

    [Fact]
    public void Build_DotCall_UnknownMemberOnImplicitParameterReceiver_IsTheInferredFallbackParameter()
    {
        // The opaque receiver means the lexical fallback MAY be selected, so
        // the member's callable identity was inferred as an implicit
        // parameter. The editor consumes that stored identity: the occurrence
        // is still a dot member, classified as the parameter it binds.
        var model = BuildModel("public Test = a.Unknown");

        var parameterReference = ResolutionAt(model, 1, 15);
        Assert.Equal(OccurrenceKind.ParameterReference, parameterReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, parameterReference.Classification);

        var unknownReference = ResolutionAt(model, 1, 17);
        Assert.Equal(OccurrenceKind.DotMemberReference, unknownReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, unknownReference.Classification);
        // An implicit parameter has no source declaration to navigate to.
        Assert.Null(unknownReference.ResolvedDeclaration);
        Assert.Null(unknownReference.ResolvedProperty);
    }

    [Fact]
    public void Build_DotCall_MemberResolvesCallingContextParameter()
    {
        // The dot member `t` mirrors the evaluator's parameter channel: with
        // no lexical declaration in sight it resolves to the enclosing
        // explicit parameter, exactly like the plain callee `t(a)` would.
        var model = BuildModel(
            """
            K(a, t) = a.t
            K(7, {a+1})
            """);

        var tDeclaration = Assert.Single(model.FindDeclarations("t"));
        Assert.Equal(OccurrenceKind.ExplicitParameterDefinition, tDeclaration.Kind);
        AssertSpan(tDeclaration.Span, 1, 6, 1, 7);

        var memberReference = ResolutionAt(model, 1, 13);
        Assert.Equal(OccurrenceKind.DotMemberReference, memberReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, memberReference.Classification);
        Assert.Equal(tDeclaration, memberReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_DotCall_MemberPrefersLocalParameterOverSameNameProperty()
    {
        var model = BuildModel(
            """
            t = 5
            K(a, t) = a.t
            K(7, {a+1})
            """);

        var declarations = model.FindDeclarations("t");
        var parameterDeclaration = Assert.Single(
            declarations,
            declaration => declaration.Kind == OccurrenceKind.ExplicitParameterDefinition);

        var memberReference = ResolutionAt(model, 2, 13);
        Assert.Equal(OccurrenceKind.DotMemberReference, memberReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, memberReference.Classification);
        Assert.Equal(parameterDeclaration, memberReference.ResolvedDeclaration);
    }

    // A member selected from a receiver only the runtime supplies is RuntimeMemberReference:
    // indeterminate, never Unresolved, and never given a declaration borrowed from a same-named
    // member of an algorithm the document happens to pass.

    private static Result EvaluateValid(string source)
    {
        var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
        return result.Value;
    }

    private static void AssertRuntimeMember(SemanticModel model, int line, int column, string name)
    {
        var member = ResolutionAt(model, line, column);
        Assert.Equal(OccurrenceKind.DotMemberReference, member.Occurrence.Kind);
        Assert.Equal(name, member.Occurrence.Name);
        AssertSpan(member.Occurrence.Span, line, column, line, column + name.Length);
        Assert.Equal(IdentifierClassification.RuntimeMemberReference, member.Classification);
        Assert.Null(member.ResolvedDeclaration);
        Assert.Null(member.ResolvedProperty);
        Assert.Null(model.FindPropertyAt(new SourcePosition(line, column)));
    }

    [Fact]
    public void Build_DotCall_MemberOfHigherOrderParameter_IsRuntimeDependent()
    {
        const string source = """
            B = {
                public F(x) = x * x
                public Q = 99
                F
            }

            GetQ(f) = f.Q

            B.Q
            GetQ(B)
            """;
        Assert.True(Result.ValueComparer.Equals(
            new Result.SequenceValue([new Result.Atom(99m), new Result.Atom(99m)]),
            EvaluateValid(source)));

        var model = BuildModel(source);
        AssertRuntimeMember(model, 7, 13, "Q");

        var receiver = ResolutionAt(model, 7, 11);
        Assert.Equal(OccurrenceKind.ParameterReference, receiver.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, receiver.Classification);
        Assert.Same(Assert.Single(model.FindDeclarations("f")), receiver.ResolvedDeclaration);

        // The statically known `B.Q` keeps its real declaration link, and is the only reference to it.
        var qDeclaration = Assert.Single(model.FindDeclarations("Q"));
        AssertSpan(qDeclaration.Span, 3, 12, 3, 13);
        var staticMember = ResolutionAt(model, 9, 3);
        Assert.Equal(OccurrenceKind.DotMemberReference, staticMember.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, staticMember.Classification);
        Assert.Same(qDeclaration, staticMember.ResolvedDeclaration);
        Assert.Equal("Q", staticMember.ResolvedProperty?.Name);
        Assert.Same(
            staticMember,
            Assert.Single(model.IdentifierResolutions, resolution => ReferenceEquals(resolution.ResolvedDeclaration, qDeclaration)
                && resolution.Occurrence.Kind != OccurrenceKind.PropertyDefinition));
    }

    [Fact]
    public void Build_DotCall_MemberOfHigherOrderParameter_WithoutCallSite_IsRuntimeDependent()
    {
        // BuildModel asserts the parse has no diagnostics: the getter alone is valid.
        var model = BuildModel("GetQ(f) = f.Q");
        AssertRuntimeMember(model, 1, 13, "Q");
    }

    [Fact]
    public void Build_DotCall_RuntimeMemberSites_ReadEachSuppliedAlgorithm_WithoutSharedIdentity()
    {
        const string source = """
            A = {
                public Q = 1
            }
            C = {
                public Q = 2
            }
            GetQ(f) = f.Q
            Other(g) = g.Q
            GetQ(A)
            GetQ(C)
            Other(C)
            """;
        Assert.True(Result.ValueComparer.Equals(
            new Result.SequenceValue([new Result.Atom(1m), new Result.Atom(2m), new Result.Atom(2m)]),
            EvaluateValid(source)));

        var model = BuildModel(source);
        AssertRuntimeMember(model, 7, 13, "Q");
        AssertRuntimeMember(model, 8, 14, "Q");

        // Each declared `Q` is referenced by its own definition only; the runtime sites link to neither.
        Assert.Equal(2, model.FindDeclarations("Q").Count);
        foreach (var declaration in model.FindDeclarations("Q"))
        {
            Assert.All(
                model.IdentifierResolutions.Where(resolution => ReferenceEquals(resolution.ResolvedDeclaration, declaration)),
                resolution => Assert.Equal(OccurrenceKind.PropertyDefinition, resolution.Occurrence.Kind));
        }
    }

    [Fact]
    public void Build_DotCall_RuntimeMember_FollowsReceiverFactsThroughAliasesAndForwarding()
    {
        // A property that transparently refers to the parameter is a valid runtime receiver.
        const string alias = """
            B = {
                public Q = 99
            }
            GetQ(p) = {
                r = p
                r.Q
            }
            GetQ(B)
            """;
        Assert.True(Result.ValueComparer.Equals(new Result.Atom(99m), EvaluateValid(alias)));
        var aliasModel = BuildModel(alias);
        AssertRuntimeMember(aliasModel, 6, 7, "Q");
        Assert.Equal(IdentifierClassification.PropertyReference, ResolutionAt(aliasModel, 6, 5).Classification);

        // Parameter forwarding through another algorithm and a direct alias at the call site
        // leave the generic site as it is.
        const string forwarding = """
            B = {
                public Q = 99
            }
            GetQ(p) = p.Q
            Fwd(h) = GetQ(h)
            A = B
            Fwd(A)
            """;
        Assert.True(Result.ValueComparer.Equals(new Result.Atom(99m), EvaluateValid(forwarding)));
        AssertRuntimeMember(BuildModel(forwarding), 4, 13, "Q");

        // A runtime-target member alias, and a member chain over an aliased runtime receiver.
        const string memberAlias = """
            B = {
                public Q = 99
            }
            GetQ(p) = {
                M = p.Q
                M
            }
            Deep(p) = {
                r = p
                r.X.Q
            }
            GetQ(B)
            """;
        Assert.True(Result.ValueComparer.Equals(new Result.Atom(99m), EvaluateValid(memberAlias)));
        var memberAliasModel = BuildModel(memberAlias);
        AssertRuntimeMember(memberAliasModel, 5, 11, "Q");
        AssertRuntimeMember(memberAliasModel, 10, 7, "X");
        AssertRuntimeMember(memberAliasModel, 10, 9, "Q");
    }

    [Fact]
    public void Build_DotCall_RuntimeReceiver_KeepsResolvableLexicalFallbacks()
    {
        // A resolvable MAY-selected fallback keeps its classification and navigation.
        var propertyFallback = BuildModel(
            """
            Q = 5
            GetQ(p) = p.Q
            """);
        var propertyMember = ResolutionAt(propertyFallback, 2, 13);
        Assert.Equal(IdentifierClassification.PropertyReference, propertyMember.Classification);
        Assert.Same(Assert.Single(propertyFallback.FindDeclarations("Q")), propertyMember.ResolvedDeclaration);

        var aliasFallback = BuildModel(
            """
            Ext(x) = x + 1
            Get(p) = {
                r = p
                r.Ext
            }
            """);
        var aliasMember = ResolutionAt(aliasFallback, 4, 7);
        Assert.Equal(IdentifierClassification.PropertyReference, aliasMember.Classification);
        Assert.Same(Assert.Single(aliasFallback.FindDeclarations("Ext")), aliasMember.ResolvedDeclaration);

        var builtinFallback = BuildModel("Size(p) = p.count");
        var builtinMember = ResolutionAt(builtinFallback, 1, 13);
        Assert.Equal(IdentifierClassification.Builtin, builtinMember.Classification);
        Assert.Null(builtinMember.ResolvedDeclaration);

        var parameterFallback = BuildModel("K(a, t) = a.t");
        var parameterMember = ResolutionAt(parameterFallback, 1, 13);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, parameterMember.Classification);
        Assert.Same(Assert.Single(parameterFallback.FindDeclarations("t")), parameterMember.ResolvedDeclaration);
    }

    [Fact]
    public void Build_DotCall_DefiniteFailures_StayUnresolved()
    {
        // An undeclared receiver in a closed body carries the error; its member is not made
        // runtime-dependent.
        var undeclared = SemanticModelBuilder.Build(Parser.Parse("G(f) = zz.Q"));
        Assert.Equal(IdentifierClassification.Unresolved, ResolutionAt(undeclared, 1, 8).Classification);
        Assert.Equal(IdentifierClassification.Unresolved, ResolutionAt(undeclared, 1, 11).Classification);

        var undeclaredBare = SemanticModelBuilder.Build(Parser.Parse("G(f) = zz"));
        Assert.Equal(IdentifierClassification.Unresolved, ResolutionAt(undeclaredBare, 1, 8).Classification);

        // A statically known receiver that certainly lacks the member, with no fallback.
        var missing = SemanticModelBuilder.Build(Parser.Parse("A = {\n    public P = 1\n}\nG(f) = A.Missing"));
        var missingMember = ResolutionAt(missing, 4, 10);
        Assert.Equal(IdentifierClassification.Unresolved, missingMember.Classification);
        Assert.Null(missingMember.ResolvedDeclaration);

        // A failed structural receiver (a branch-only member) never reaches the outer member. The read can never pass, so
        // the program is refused before it runs (owner decision of 2026-12-11, question 1 (a)); the editor's resolution is
        // unchanged.
        var failed = BuildModelAllowingNeverPassingReads("F(0) = {\n    Sub = 1\n    0\n}\nF(n) = n\nF.Sub.Q");
        Assert.Equal(IdentifierClassification.Unresolved, ResolutionAt(failed, 6, 3).Classification);
        Assert.Equal(IdentifierClassification.Unresolved, ResolutionAt(failed, 6, 7).Classification);
    }

    [Theory]
    [InlineData("Box.Sub", "t")]
    [InlineData("Box.Sub", "x")]
    public void Build_DotCall_RuntimeMember_InaccessibleStructuralReceiverStaysUnresolved(string receiver, string parameter)
    {
        var source = $$"""
            Box(x) = {
                Sub = x
                x
            }
            Alias = Box.Sub
            Get({{parameter}}) = {{receiver}}.Q
            Get(0)
            """;
        // `Box.Sub` is written outside `Box` (in `Alias` and in `Get`): the program is refused before it runs (Option B,
        // 2026-12-09). Its tree, as a host hands it to the evaluator, still fails at run time, and the editor's
        // resolution is unchanged.
        AssertRefusedBeforeRunning(source);
        var model = BuildModelAllowingNeverPassingReads(source);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseAllowingNeverPassingReads(source).Root));
        Assert.True(result.IsError);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, result.Error.Code);
        Assert.Equal(IdentifierClassification.PropertyReference, ResolutionAt(model, 5, 13).Classification);
        var member = ResolutionAt(model, 6, 11 + receiver.Length);
        Assert.Equal(IdentifierClassification.Unresolved, member.Classification);
        Assert.Null(member.ResolvedDeclaration);
        Assert.Null(member.ResolvedProperty);
    }

    /// <summary>
    /// The same read through the reference <c>Alias = Box.Sub</c>, written outside <c>Box</c>. The reference's own
    /// target walk selects <c>Sub</c> where no activation of <c>Box</c> can exist: that check can never pass, so it
    /// charges nothing (owner decision Q1, 2026-11-14) and <c>Alias</c> is exported, where it formerly carried the
    /// fail-closed entry that made it an inaccessible receiver. Its row is a runtime one, so the member is the
    /// runtime member of a valid receiver. Since Option B (2026-12-09) the reference's row is a never-passing read, so
    /// the program is refused before it runs; its tree, run as a host would, still fails with
    /// <c>LocalOnlyProperty</c>, at <c>Sub</c> itself.
    /// </summary>
    [Fact]
    public void Build_DotCall_RuntimeMember_ThroughAReferenceWhoseTargetWalkCanNeverPass_IsARuntimeMember()
    {
        const string source = """
            Box(x) = {
                Sub = x
                x
            }
            Alias = Box.Sub
            Get(t) = Alias.Q
            Get(0)
            """;
        AssertRefusedBeforeRunning(source);
        var model = BuildModelAllowingNeverPassingReads(source);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseAllowingNeverPassingReads(source).Root));
        Assert.True(result.IsError);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, result.Error.Code);
        var refused = result.Error;
        while (refused is EvalError.WithContext context) refused = context.Inner;
        Assert.Equal("Sub", Assert.IsType<EvalError.LocalOnlyProperty>(refused).PropertyName);
        Assert.Equal(PropertyExposure.Exported, SingleProperty(model, "Alias").Exposure);
        var member = ResolutionAt(model, 6, 16);
        Assert.Equal(IdentifierClassification.RuntimeMemberReference, member.Classification);
        Assert.Null(member.ResolvedDeclaration);
        Assert.Null(member.ResolvedProperty);
    }

    /// <summary>
    /// A name read through <c>open L</c> resolves to the member the block of a block-headed reference declares,
    /// exactly as through its named twin (owner decision Q3, 2026-11-14): the block head of a reference's row, read in
    /// open mode, is keyed under the reference, where the value reading of the same row keys it.
    /// </summary>
    [Theory]
    [InlineData("L = { public Sub = { public Q = 1 } }.Sub")]
    [InlineData("Lib = { public Sub = { public Q = 1 } }\nL = Lib.Sub")]
    public void Build_OpenReference_BlockHeadedOrNamed_ResolvesTheProvidedNameToTheDeclaredMember(string declarations)
    {
        var source = "open L\n" + declarations + "\nQ + 0";
        var model = BuildModel(source);
        var qDeclaration = Assert.Single(model.FindDeclarations("Q"));
        var qReference = ResolutionAt(model, source.Count(c => c == '\n') + 1, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, qReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, qReference.Classification);
        Assert.Equal(qDeclaration, qReference.ResolvedDeclaration);
        var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root));
        Assert.False(result.IsError, result.IsError ? result.Error.ToString() : null);
    }

    [Fact]
    public void Build_DotCall_RuntimeMember_CapturedStructuralReceiverInsideItsOwnerRemainsValid()
    {
        const string source = """
            Box(x) = {
                Sub = x
                Get(t) = Box.Sub.Q
                Get(0)
            }
            B = {
                public Q = 99
            }
            Box(B)
            """;
        var model = BuildModel(source);
        AssertRuntimeMember(model, 3, 22, "Q");
        Assert.True(Result.ValueComparer.Equals(new Result.Atom(99m), EvaluateValid(source)));
    }

    [Fact]
    public void Build_DotCall_RuntimeMember_IncompatibleArgumentStillFailsAtRuntime()
    {
        const string source = """
            GetQ(f) = f.Q
            GetQ(5)
            """;
        AssertRuntimeMember(BuildModel(source), 1, 13, "Q");

        var result = Evaluator.Run(new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root));
        Assert.True(result.IsError);
        Assert.Equal(KatLangErrorCode.UnknownName, result.Error.Code);
    }

    [Fact]
    public void IdentifierClassification_NumericValuesAreStable()
    {
        Assert.Equal(10, (int)IdentifierClassification.Unresolved);
        Assert.Equal(11, (int)IdentifierClassification.DeferredModuleReference);
        Assert.Equal(12, (int)IdentifierClassification.RuntimeMemberReference);
    }

    [Fact]
    public void Build_GracedDot_MemberClassifiesLikeTheOrdinaryDotMember()
    {
        // `K = a~.t` IS the ordinary dot edge `a.t`, so its member identifier
        // is a dot-member occurrence classified through the stored fallback —
        // here the inferred implicit parameter `t`. The graced and ungraced
        // spellings classify identically. Grace still belongs only to
        // signature ordering: postfix Grace moves `a` after `t`.
        var graced = BuildModel(
            """
            K = a~.t
            K({a+1}, 7)
            """);
        var gracedMember = ResolutionAt(graced, 1, 8);
        Assert.Equal(OccurrenceKind.DotMemberReference, gracedMember.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, gracedMember.Classification);
        Assert.Equal(
            ["t", "a"],
            SingleProperty(graced, "K").Parameters.Select(parameter => parameter.Name).ToList());

        var prefixMemberGraced = BuildModel(
            """
            K = a.~t
            K({a+1}, 7)
            """);
        var prefixMember = ResolutionAt(prefixMemberGraced, 1, 8);
        Assert.Equal(OccurrenceKind.DotMemberReference, prefixMember.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, prefixMember.Classification);
        Assert.Equal(
            ["t", "a"],
            SingleProperty(prefixMemberGraced, "K").Parameters.Select(parameter => parameter.Name).ToList());

        var ungraced = BuildModel(
            """
            K = a.t
            K(7, {a+1})
            """);
        var ungracedMember = ResolutionAt(ungraced, 1, 7);
        Assert.Equal(gracedMember.Occurrence.Kind, ungracedMember.Occurrence.Kind);
        Assert.Equal(gracedMember.Classification, ungracedMember.Classification);
        Assert.Equal(
            ["a", "t"],
            SingleProperty(ungraced, "K").Parameters.Select(parameter => parameter.Name).ToList());
    }

    [Fact]
    public void Build_RejectedComplexPostfixGraceReceiver_YieldsNoGraceOrdering()
    {
        // Ineligible Grace on a compound receiver is a parse error; the recovery
        // tree is the ordinary GRACELESS dot edge, so the editor stays
        // tolerant (spans, ordinary classification) without ever inferring a
        // multi-name Grace ordering from invalid source.
        var parseResult = Parser.Parse("K = (x + y)~.t\nK(3, 4, {a})");
        Assert.True(parseResult.HasErrors);
        Assert.Contains(
            parseResult.Diagnostics,
            d => d.Message.Contains("Grace `~` can only be applied to a parameter or name occurrence.", StringComparison.Ordinal));

        var model = SemanticModelBuilder.Build(parseResult);
        Assert.NotNull(model);
        var k = Assert.IsType<Algorithm.User>(parseResult.Root.Properties[0].Value);
        // No grace was assigned, so the recovery tree keeps ordinary semantic
        // occurrence order: receiver names first, then member/fallback.
        Assert.Equal(["x", "y", "t"], k.Params);
    }

    [Fact]
    public void Build_GracedDot_MemberNavigatesToTheStructuralMember()
    {
        // `Obj~.V` IS the ordinary dot edge `Obj.V`, so the member navigates
        // to Obj's STRUCTURAL V (line 3) — the same target the marker-free
        // spelling gives, and the same one the evaluator selects (42). The
        // marker never redirects navigation to the lexical V(x) = 99. The
        // program itself is rejected — Grace on the bound `Obj` has no inferred
        // parameter to weight (F10) — but the editor model is built on the recovery tree,
        // which is exactly the ordinary edge.
        var parseResult = Parser.Parse(
            """
            V(x) = 99
            Obj = {
                public V = 42
                0
            }
            Obj~.V
            """);
        var diagnostic = Assert.Single(parseResult.Diagnostics);
        Assert.Equal(DiagnosticCode.InvalidGraceMarker, diagnostic.Code);
        Assert.StartsWith("Grace cannot reorder 'Obj'", diagnostic.Message, StringComparison.Ordinal);
        var model = SemanticModelBuilder.Build(parseResult);

        var structuralDeclaration = Assert.Single(
            model.FindDeclarations("V"),
            declaration => declaration.Span is { } span && span.Start.Line == 3);

        var memberReference = ResolutionAt(model, 6, 6);
        Assert.Equal(OccurrenceKind.DotMemberReference, memberReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, memberReference.Classification);
        Assert.Equal(structuralDeclaration, memberReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_OrdinaryDot_StructuralMemberStaysMemberBesideSameNameLexical()
    {
        // Ordinary `Obj.V` keeps structural classification: the member
        // navigates to Obj's own V, not the lexical V(x).
        var model = BuildModel(
            """
            V(x) = 99
            Obj = {
                public V = 42
                0
            }
            Obj.V
            """);

        var structuralDeclaration = Assert.Single(
            model.FindDeclarations("V"),
            declaration => declaration.Span is { } span && span.Start.Line == 3);

        var memberReference = ResolutionAt(model, 6, 5);
        Assert.Equal(OccurrenceKind.DotMemberReference, memberReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, memberReference.Classification);
        Assert.Equal(structuralDeclaration, memberReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_DotCall_MemberPrefersVisiblePropertyOverCapturedParameterBinding()
    {
        // Inside G, `t` is not a parameter of G; the visible property `t`
        // shadows any dynamically visible parameter binding, mirroring the
        // evaluator's captured-parameter shadow rule.
        var model = BuildModel(
            """
            t = 5
            G(x) = x.t
            K(a, t) = G(a)
            K(7, {a+1})
            """);

        var propertyDeclaration = Assert.Single(
            model.FindDeclarations("t"),
            declaration => declaration.Kind == OccurrenceKind.PropertyDefinition);

        var memberReference = ResolutionAt(model, 2, 10);
        Assert.Equal(OccurrenceKind.DotMemberReference, memberReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, memberReference.Classification);
        Assert.Equal(propertyDeclaration, memberReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_DotCall_GrandparentLexicalFallbackUsesOrdinaryScopeLookup()
    {
        var model = BuildModel(
            """
            Outer = {
                t(a) = a + 1
                Inner = {
                    K(a) = a.t
                    K(7)
                }
                Inner
            }
            Outer
            """);

        var tDeclaration = Assert.Single(
            model.FindDeclarations("t"),
            declaration => declaration.Kind == OccurrenceKind.PropertyDefinition);
        var memberReference = ResolutionAt(model, 4, 18);
        Assert.Equal(OccurrenceKind.DotMemberReference, memberReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, memberReference.Classification);
        Assert.Equal(tDeclaration, memberReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_DotCall_SequenceSpreadDoesNotMergePropertySurface()
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(
            """
            public A = {
            public X = 1
            10
            }
            public B = {
            public Y = 2
            20
            }
            C = A*, B
            C.X
            C.Y
            """);
        // The root's inferred `X`/`Y` are phantom parameters no call can bind; they
        // are not declaration conflicts with A's and B's own members.
        Assert.Empty(parsed.Diagnostics);
        var model = SemanticModelBuilder.Build(parsed.Parsed);

        Assert.Single(model.FindDeclarations("X"));
        Assert.Single(model.FindDeclarations("Y"));

        // Neither member reaches A's or B's declaration: a spread joins VALUES
        // and merges no property surface. Both are the edges' own inferred
        // fallback parameters instead.
        var xReference = ResolutionAt(model, 10, 3);
        Assert.Equal(OccurrenceKind.DotMemberReference, xReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, xReference.Classification);
        Assert.Null(xReference.ResolvedDeclaration);
        Assert.Null(xReference.ResolvedProperty);

        var yReference = ResolutionAt(model, 11, 3);
        Assert.Equal(OccurrenceKind.DotMemberReference, yReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, yReference.Classification);
        Assert.Null(yReference.ResolvedDeclaration);
        Assert.Null(yReference.ResolvedProperty);
    }

    [Fact]
    public void Build_DotCall_ArityOnImplicitParameter_IsNoIntrinsic()
    {
        // `arity` is not an intrinsic member and resolves nowhere lexically,
        // so it is just the edge's inferred fallback parameter — it must never
        // classify as a builtin or resolve to a declaration.
        var model = BuildModel(
            """
            Args = 1, 2, 5
            Algo = p.arity
            Algo(Args)
            """);

        var parameterReference = ResolutionAt(model, 2, 8);
        Assert.Equal(OccurrenceKind.ParameterReference, parameterReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, parameterReference.Classification);

        var arityReference = ResolutionAt(model, 2, 10);
        Assert.Equal(OccurrenceKind.DotMemberReference, arityReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, arityReference.Classification);
        Assert.Null(arityReference.ResolvedDeclaration);
        Assert.Null(arityReference.ResolvedProperty);
    }

    [Fact]
    public void Build_DotCall_LengthOnImplicitParameter_IsNoIntrinsic()
    {
        var model = BuildModel(
            """
            Args = 1, 2, 5
            Algo = p.length
            Algo(Args)
            """);

        var parameterReference = ResolutionAt(model, 2, 8);
        Assert.Equal(OccurrenceKind.ParameterReference, parameterReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, parameterReference.Classification);

        var lengthReference = ResolutionAt(model, 2, 10);
        Assert.Equal(OccurrenceKind.DotMemberReference, lengthReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, lengthReference.Classification);
        Assert.Null(lengthReference.ResolvedDeclaration);
        Assert.Null(lengthReference.ResolvedProperty);
    }

    [Fact]
    public void Build_DotCall_ReduceOnImplicitParameter_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            CollectColumns((left, right), (leftList, rightList)) = ((left, leftList), (right, rightList))
            SplitPairs = pairs.reduce(CollectColumns, ('end', 'end'))
            """);

        var pairsReference = ResolutionAt(model, 2, 14);
        Assert.Equal(OccurrenceKind.ParameterReference, pairsReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, pairsReference.Classification);

        var reduceReference = ResolutionAt(model, 2, 20);
        Assert.Equal(OccurrenceKind.DotMemberReference, reduceReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, reduceReference.Classification);
        Assert.Null(reduceReference.ResolvedDeclaration);
        Assert.NotNull(reduceReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, reduceReference.ResolvedProperty!.Shape);
        AssertPropertySignature(reduceReference.ResolvedProperty, "collection.reduce(reducer, initial)", "reducer", "initial");
        Assert.Equal("reduce(collection, reducer, initial)", reduceReference.ResolvedProperty.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Equal(["collection", "reducer", "initial"], reduceReference.ResolvedProperty.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_DotCall_OrderDescOnImplicitParameter_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Sorted = values.orderDesc
            """);

        var valuesReference = ResolutionAt(model, 1, 10);
        Assert.Equal(OccurrenceKind.ParameterReference, valuesReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, valuesReference.Classification);

        var orderReference = ResolutionAt(model, 1, 17);
        Assert.Equal(OccurrenceKind.DotMemberReference, orderReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, orderReference.Classification);
        Assert.Null(orderReference.ResolvedDeclaration);
        Assert.NotNull(orderReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, orderReference.ResolvedProperty!.Shape);
        Assert.Empty(orderReference.ResolvedProperty.Parameters);
    }

    [Fact]
    public void Build_DotCall_OrderOnInlineBlockReceiver_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Sorted = {1, 2, 3}.order
            """);

        var orderReference = ResolutionAt(model, 1, 20);
        Assert.Equal(OccurrenceKind.DotMemberReference, orderReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, orderReference.Classification);
        Assert.Null(orderReference.ResolvedDeclaration);
        Assert.NotNull(orderReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, orderReference.ResolvedProperty!.Shape);
        Assert.Empty(orderReference.ResolvedProperty.Parameters);
    }

    [Fact]
    public void Build_InlineOpenBlock_UsesPreludeBuiltinsWithoutOpenerShadowing()
    {
        var model = BuildModel(
            """
            open {
            public Use = {1, 2}.sum
            }
            sum = 99
            Use
            """);

        var rootSumDeclaration = Assert.Single(model.FindDeclarations("sum"));
        AssertSpan(rootSumDeclaration.Span, 4, 1, 4, 4);

        var sumReference = ResolutionAt(model, 2, 21);
        Assert.Equal(OccurrenceKind.DotMemberReference, sumReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, sumReference.Classification);
        Assert.Null(sumReference.ResolvedDeclaration);
        Assert.NotNull(sumReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, sumReference.ResolvedProperty!.Shape);
        Assert.Empty(sumReference.ResolvedProperty.Parameters);

        var useDeclaration = Assert.Single(model.FindDeclarations("Use"));
        var useReference = ResolutionAt(model, 5, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, useReference.Classification);
        Assert.Equal(useDeclaration, useReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_DotCall_CountOnSequenceValuePropertyReceiver_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Values = (1, 2, 3)
            Values.count
            """);

        var valuesDeclaration = Assert.Single(model.FindDeclarations("Values"));
        AssertSpan(valuesDeclaration.Span, 1, 1, 1, 7);

        var valuesReference = ResolutionAt(model, 2, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, valuesReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, valuesReference.Classification);
        Assert.Equal(valuesDeclaration, valuesReference.ResolvedDeclaration);

        var countReference = ResolutionAt(model, 2, 8);
        Assert.Equal(OccurrenceKind.DotMemberReference, countReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, countReference.Classification);
        Assert.Null(countReference.ResolvedDeclaration);
        Assert.NotNull(countReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, countReference.ResolvedProperty!.Shape);
        Assert.Empty(countReference.ResolvedProperty.Parameters);
    }

    [Fact]
    public void Build_EmptyParens_CreateNoIdentifierResolutionSites()
    {
        var model = BuildModel(
            """
            ()
            (())
            """);

        // The empty sequence value `()` is a structural literal, not a named
        // reference, so it produces no identifier resolution sites.
        Assert.Empty(model.FindResolutions("empty"));
    }

    [Fact]
    public void Build_DotCall_ContainsOnSequenceValuePropertyReceiver_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Values = (1, 2, 3)
            Values.contains(2)
            """);

        var valuesDeclaration = Assert.Single(model.FindDeclarations("Values"));
        AssertSpan(valuesDeclaration.Span, 1, 1, 1, 7);

        var valuesReference = ResolutionAt(model, 2, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, valuesReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, valuesReference.Classification);
        Assert.Equal(valuesDeclaration, valuesReference.ResolvedDeclaration);

        var containsReference = ResolutionAt(model, 2, 8);
        Assert.Equal(OccurrenceKind.DotMemberReference, containsReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, containsReference.Classification);
        Assert.Null(containsReference.ResolvedDeclaration);
        Assert.NotNull(containsReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, containsReference.ResolvedProperty!.Shape);
        Assert.Equal(["item"], containsReference.ResolvedProperty.Parameters.Select(parameter => parameter.Name).ToList());
    }

    [Fact]
    public void Build_DotCall_TakeOnIndexedReceiver_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Data = (1, 2, 3), (4, 5)
            (Data[0]).take(2)
            """);

        var takeReference = ResolutionAt(model, 2, 11);
        Assert.Equal(OccurrenceKind.DotMemberReference, takeReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, takeReference.Classification);
        Assert.Null(takeReference.ResolvedDeclaration);
        Assert.NotNull(takeReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, takeReference.ResolvedProperty!.Shape);
        AssertPropertySignature(takeReference.ResolvedProperty, "collection.take(count)", "count");
        Assert.Equal("take(collection, count)", takeReference.ResolvedProperty.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Equal(["collection", "count"], takeReference.ResolvedProperty.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_PlainCall_Take_UsesCollectionSurfaceSignature()
    {
        var model = BuildModel("take((1, 2, 3), 2)");

        var takeReference = ResolutionAt(model, 1, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, takeReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, takeReference.Classification);
        Assert.Null(takeReference.ResolvedDeclaration);
        Assert.NotNull(takeReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, takeReference.ResolvedProperty!.Shape);
        AssertPropertySignature(takeReference.ResolvedProperty, "take(collection, count)", "collection", "count");
        Assert.Equal("collection.take(count)", takeReference.ResolvedProperty.GetDisplaySignature(PropertyCallStyle.Dot));
        Assert.Equal(["count"], takeReference.ResolvedProperty.GetParameters(PropertyCallStyle.Dot).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_PlainCall_Skip_UsesCollectionSurfaceSignature()
    {
        var model = BuildModel("skip((1, 2, 3), 1)");

        var skipReference = ResolutionAt(model, 1, 1);
        Assert.Equal(OccurrenceKind.ResolveReference, skipReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, skipReference.Classification);
        Assert.Null(skipReference.ResolvedDeclaration);
        Assert.NotNull(skipReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, skipReference.ResolvedProperty!.Shape);
        AssertPropertySignature(skipReference.ResolvedProperty, "skip(collection, count)", "collection", "count");
        Assert.Equal("collection.skip(count)", skipReference.ResolvedProperty.GetDisplaySignature(PropertyCallStyle.Dot));
        Assert.Equal(["count"], skipReference.ResolvedProperty.GetParameters(PropertyCallStyle.Dot).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_DotCall_Take_UsesDotSurfaceSignature()
    {
        var model = BuildModel("(1, 2, 3).take(2)");

        var takeReference = ResolutionAt(model, 1, 11);
        Assert.Equal(OccurrenceKind.DotMemberReference, takeReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, takeReference.Classification);
        Assert.Null(takeReference.ResolvedDeclaration);
        Assert.NotNull(takeReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, takeReference.ResolvedProperty!.Shape);
        AssertPropertySignature(takeReference.ResolvedProperty, "collection.take(count)", "count");
        Assert.Equal("take(collection, count)", takeReference.ResolvedProperty.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Equal(["collection", "count"], takeReference.ResolvedProperty.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_DotCall_Skip_UsesDotSurfaceSignature()
    {
        var model = BuildModel("(1, 2, 3).skip(1)");

        var skipReference = ResolutionAt(model, 1, 11);
        Assert.Equal(OccurrenceKind.DotMemberReference, skipReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, skipReference.Classification);
        Assert.Null(skipReference.ResolvedDeclaration);
        Assert.NotNull(skipReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, skipReference.ResolvedProperty!.Shape);
        AssertPropertySignature(skipReference.ResolvedProperty, "collection.skip(count)", "count");
        Assert.Equal("skip(collection, count)", skipReference.ResolvedProperty.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Equal(["collection", "count"], skipReference.ResolvedProperty.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_DotCall_FirstOnImplicitParameter_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Selected = values.first
            """);

        var valuesReference = ResolutionAt(model, 1, 12);
        Assert.Equal(OccurrenceKind.ParameterReference, valuesReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, valuesReference.Classification);

        var firstReference = ResolutionAt(model, 1, 19);
        Assert.Equal(OccurrenceKind.DotMemberReference, firstReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, firstReference.Classification);
        Assert.Null(firstReference.ResolvedDeclaration);
        Assert.NotNull(firstReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, firstReference.ResolvedProperty!.Shape);
        Assert.Empty(firstReference.ResolvedProperty.Parameters);
    }

    [Fact]
    public void Build_DotCall_LastOnImplicitParameter_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Selected = values.last
            """);

        var valuesReference = ResolutionAt(model, 1, 12);
        Assert.Equal(OccurrenceKind.ParameterReference, valuesReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, valuesReference.Classification);

        var lastReference = ResolutionAt(model, 1, 19);
        Assert.Equal(OccurrenceKind.DotMemberReference, lastReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, lastReference.Classification);
        Assert.Null(lastReference.ResolvedDeclaration);
        Assert.NotNull(lastReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, lastReference.ResolvedProperty!.Shape);
        Assert.Empty(lastReference.ResolvedProperty.Parameters);
    }

    [Fact]
    public void Build_DotCall_DistinctOnImplicitParameter_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Selected = values.distinct
            """);

        var valuesReference = ResolutionAt(model, 1, 12);
        Assert.Equal(OccurrenceKind.ParameterReference, valuesReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, valuesReference.Classification);

        var distinctReference = ResolutionAt(model, 1, 19);
        Assert.Equal(OccurrenceKind.DotMemberReference, distinctReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, distinctReference.Classification);
        Assert.Null(distinctReference.ResolvedDeclaration);
        Assert.NotNull(distinctReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, distinctReference.ResolvedProperty!.Shape);
        Assert.Empty(distinctReference.ResolvedProperty.Parameters);
    }

    [Fact]
    public void Build_DotCall_TakeOnImplicitParameter_UsesBuiltinFallback()
    {
        var model = BuildModel(
            """
            Selected = values.take(2)
            """);

        var valuesReference = ResolutionAt(model, 1, 12);
        Assert.Equal(OccurrenceKind.ParameterReference, valuesReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, valuesReference.Classification);

        var takeReference = ResolutionAt(model, 1, 19);
        Assert.Equal(OccurrenceKind.DotMemberReference, takeReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.Builtin, takeReference.Classification);
        Assert.Null(takeReference.ResolvedDeclaration);
        Assert.NotNull(takeReference.ResolvedProperty);
        Assert.Equal(PropertyShape.Builtin, takeReference.ResolvedProperty!.Shape);
        AssertPropertySignature(takeReference.ResolvedProperty, "collection.take(count)", "count");
        Assert.Equal("take(collection, count)", takeReference.ResolvedProperty.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Equal(["collection", "count"], takeReference.ResolvedProperty.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_OutputNamedProperty_IsOrdinaryPropertyDefinition()
    {
        var model = BuildModel("Output = missing");

        var outputDeclaration = Assert.Single(model.FindDeclarations("Output"));
        Assert.Equal(OccurrenceKind.PropertyDefinition, outputDeclaration.Kind);
        AssertSpan(outputDeclaration.Span, 1, 1, 1, 7);

        var outputResolution = ResolutionAt(model, 1, 1);
        Assert.Equal(IdentifierClassification.PropertyDefinition, outputResolution.Classification);
        Assert.Equal(outputDeclaration, outputResolution.ResolvedDeclaration);

        var missingResolution = ResolutionAt(model, 1, 10);
        Assert.Equal(OccurrenceKind.ParameterReference, missingResolution.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, missingResolution.Classification);
        Assert.Null(missingResolution.ResolvedDeclaration);
    }

    [Fact]
    public void Build_OutputDotMember_IsOrdinaryDotMemberReference()
    {
        var source =
            """
            Algo = {
              public Output(x) = x + 1
            }
            Algo.Output(6)
            """;

        var parseResult = Parser.Parse(source);
        Assert.False(parseResult.HasErrors);

        var model = SemanticModelBuilder.Build(parseResult);
        var outputReference = ResolutionAt(model, 4, 6);
        Assert.Equal(OccurrenceKind.DotMemberReference, outputReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, outputReference.Classification);
        Assert.NotNull(outputReference.ResolvedDeclaration);
        Assert.Equal("Output", outputReference.ResolvedDeclaration!.Name);
    }

    [Fact]
    public void Build_ImplicitParametersRemainVisibleInsideBuiltinCallArguments()
    {
        var model = BuildModel(
            """
            Algo = b, ~a + b, total + if(b mod 2 == 0, b, 0), b <= 100
            Sum = Algo(1, 2, 0).while[2]
            Sum
            """);

        var bReferences = model.FindResolutions("b")
            .Where(resolution => resolution.Occurrence.Kind == OccurrenceKind.ParameterReference)
            .ToList();

        Assert.Equal(5, bReferences.Count);
        Assert.All(
            bReferences,
            reference =>
            {
                Assert.Equal(IdentifierClassification.ImplicitParameterReference, reference.Classification);
                Assert.Null(reference.ResolvedDeclaration);
            });
    }

    [Fact]
    public void Build_LoadedModuleDotMember_ResolvesExportedProperty()
    {
        var model = BuildModel(
            """
            A = load('https://katlang.org/algorithm.kat')
            A.X
            """,
            new Dictionary<string, string>
            {
                ["https://katlang.org/algorithm.kat"] = "\n\npublic X = 1"
            });

        var aDeclaration = Assert.Single(model.FindDeclarations("A"));
        var aReference = ResolutionAt(model, 2, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, aReference.Classification);
        Assert.Equal(aDeclaration, aReference.ResolvedDeclaration);

        // X is declared in the loaded module: the member resolves to it as a module-provided
        // target — no declaration site of this document, no local location.
        Assert.Empty(model.FindDeclarations("X"));
        var xReference = ResolutionAt(model, 2, 3);
        Assert.Equal(OccurrenceKind.DotMemberReference, xReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, xReference.Classification);
        Assert.Null(xReference.ResolvedDeclaration);
        var x = Assert.IsType<PropertyInfo>(xReference.ResolvedProperty);
        Assert.Equal("X", x.Name);
        Assert.Null(x.Declaration);
        Assert.True(x.IsPublic);
    }

    [Fact]
    public void Build_OrdinaryImplicitParametersRemainUnchanged()
    {
        var model = BuildModel(
            """
            Square = x * y
            Square
            """);

        var xReference = Assert.Single(model.FindResolutions("x"));
        Assert.Equal(OccurrenceKind.ParameterReference, xReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, xReference.Classification);

        var yReference = Assert.Single(model.FindResolutions("y"));
        Assert.Equal(OccurrenceKind.ParameterReference, yReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, yReference.Classification);
    }

    [Fact]
    public void Build_RuntimeStringLiteral_DoesNotEmitIdentifierSemanticsOnStringSpan()
    {
        var source = """
            Label = 'hello'
            Label
            """;

        var model = BuildModel(source);
        var stringSpan = StringLiteralSpan(source);

        Assert.Null(model.FindResolutionAt(new SourcePosition(stringSpan.Start.Line, stringSpan.Start.Column)));
        AssertNoIdentifierSemanticSiteOverlaps(model, stringSpan);

        var labelDeclaration = Assert.Single(model.FindDeclarations("Label"));
        var labelReference = ResolutionAt(model, 2, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, labelReference.Classification);
        Assert.Equal(labelDeclaration, labelReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_NonLoadUnresolvedDotMember_ResolvesToNoDeclaration()
    {
        // `A` is a plain value property, so the member has no structural
        // target: it is the edge's inferred fallback parameter and navigates
        // nowhere.
        var model = BuildModel(
            """
            A = 5
            A.X
            """);

        var xReference = ResolutionAt(model, 2, 3);
        Assert.Equal(OccurrenceKind.DotMemberReference, xReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, xReference.Classification);
        Assert.Null(xReference.ResolvedDeclaration);
    }

    [Fact]
    public async Task Build_AliasToLoadedModule_DoesNotUseLegacyLoadFallback()
    {
        var parsed = await Parser.ParseAsync(
            """
            Lib = load('https://katlang.org/algorithm.kat')
            Alias = Lib
            Alias.X
            """,
            new RunOptions { DownloadCode = MockDownloader(new Dictionary<string, string>
            {
                ["https://katlang.org/algorithm.kat"] = "\n\npublic X = 1"
            }) });
        Assert.Empty(parsed.Diagnostics);
        var model = SemanticModelBuilder.Build(parsed);

        var aliasReference = ResolutionAt(model, 3, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, aliasReference.Classification);

        // M4★ whole-algorithm transport: `Alias` is a transparent reference to the loaded module, so
        // `Alias.X` navigates into it — `X` is the module's own member (a locationless target), never an
        // inferred fallback parameter (formerly the alias was a wrapper without members). The evaluator
        // agrees: the program is 1.
        var xReference = ResolutionAt(model, 3, 7);
        Assert.Equal(OccurrenceKind.DotMemberReference, xReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, xReference.Classification);
        AssertModuleProvidedTarget(xReference, "X");
    }

    [Fact]
    public void Build_UnresolvedLoad_IsModeledAsAnUnavailableModule_NotRejected()
    {
        // An unresolved load is an analysis state, not an invariant violation: the public parse
        // without a downloader publishes a provisionally elaborated root that keeps the directive,
        // and the model treats the module as one it does not have. The full contract is pinned by
        // MissingModuleAnalysisTests.
        var parseResult = Parser.Parse(
            """
            Lib = load('https://katlang.org/algorithm.kat')
            Lib.X
            """);
        Assert.Equal(DiagnosticCode.LoadElaborationUnavailable, Assert.Single(parseResult.Diagnostics).Code);

        var model = SemanticModelBuilder.Build(parseResult);

        Assert.Equal(IdentifierClassification.PropertyReference, ResolutionAt(model, 2, 1).Classification);
        var member = ResolutionAt(model, 2, 5);
        Assert.Equal(OccurrenceKind.DotMemberReference, member.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.DeferredModuleReference, member.Classification);
        Assert.Null(member.ResolvedDeclaration);
    }

    [Fact]
    public void MissingModule_OnlyTheHolderCanSupplyMembers()
    {
        var parsed = Parser.Parse(
            """
            open Quote
            Catalog = load('https://modules.example/catalog.kat')
            Quote() = load('https://modules.example/catalog.kat')
            Currency(item) = 'fallback'
            Catalog.Currency
            Quote.Currency
            quantity
            """);
        Assert.Equal(
            [DiagnosticCode.LoadElaborationUnavailable, DiagnosticCode.LoadElaborationUnavailable],
            parsed.Diagnostics.Select(diagnostic => diagnostic.Code));
        var model = SemanticModelBuilder.Build(parsed);

        var fromHolder = ResolutionAt(model, 5, 9);
        Assert.Equal(IdentifierClassification.DeferredModuleReference, fromHolder.Classification);
        Assert.Null(fromHolder.ResolvedDeclaration);

        var fromQuote = ResolutionAt(model, 6, 7);
        Assert.Equal(IdentifierClassification.PropertyReference, fromQuote.Classification);
        Assert.Equal(new SourceSpan(4, 1, 4, 9), fromQuote.ResolvedDeclaration?.Span);

        // Opening Quote contributes its own empty namespace, even before the module is available.
        Assert.Equal(IdentifierClassification.ImplicitParameterReference, ResolutionAt(model, 7, 1).Classification);
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_ExposesExplicitParametersAndHoverResolution()
    {
        var model = BuildModel(
            """
            Add(x) = x + 1
            Add(5)
            """);

        var property = SingleProperty(model, "Add");
        Assert.Equal(PropertyShape.Ordinary, property.Shape);
        Assert.False(property.IsPublic);

        var parameter = Assert.Single(property.Parameters);
        Assert.Equal("x", parameter.Name);
        Assert.Equal(PropertyParameterKind.Explicit, parameter.Kind);
        AssertSpan(Assert.NotNull(parameter.Span), 1, 5, 1, 6);
        Assert.Empty(property.ConditionalBranches);

        var definitionProperty = PropertyAt(model, 1, 1);
        var referenceResolution = ResolutionAt(model, 2, 1);
        Assert.Same(property, definitionProperty);
        Assert.Same(property, referenceResolution.ResolvedProperty);
        Assert.Same(property, model.FindPropertyByDeclaration(property.Declaration!));
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_DisplaysCollectingExplicitParameter()
    {
        var model = BuildModel("Collect(*list) = list");

        var property = SingleProperty(model, "Collect");
        Assert.Equal("Collect(*list)", property.DisplaySignature);
        var parameter = Assert.Single(property.Parameters);
        Assert.Equal("list", parameter.Name);
        Assert.Equal("*list", parameter.DisplayName);
        Assert.Equal(PropertyParameterKind.Explicit, parameter.Kind);
        Assert.True(parameter.IsCollecting);
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_DisplaysCollectingParameterBeforeSuffix()
    {
        var model = BuildModel("Scale(*values, factor) = values.map{n * factor}");

        var property = SingleProperty(model, "Scale");
        Assert.Equal("Scale(*values, factor)", property.DisplaySignature);
        Assert.Equal(["values", "factor"], property.Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Equal(["*values", "factor"], property.Parameters.Select(parameter => parameter.DisplayName).ToList());
        Assert.Equal(["*values", "factor"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
        Assert.Equal([PropertyParameterKind.Explicit, PropertyParameterKind.Explicit], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.Kind).ToList());
        Assert.Equal([true, false], property.Parameters.Select(parameter => parameter.IsCollecting).ToList());
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_DisplaysSequenceValueParameterPatternSignature()
    {
        var model = BuildModel("Step((*history, pre2), pre1) = history.count, pre2, pre1");

        var property = SingleProperty(model, "Step");
        Assert.Equal("Step((*history, pre2), pre1)", property.DisplaySignature);
        Assert.Equal(["history", "pre2", "pre1"], property.Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Equal(["*history", "pre2", "pre1"], property.Parameters.Select(parameter => parameter.DisplayName).ToList());
        Assert.Equal(["(*history, pre2)", "pre1"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_DisplaysSequenceValueExplicitParameterPatternSignature()
    {
        var model = BuildModel("F((x, y)) = x + y");

        var property = SingleProperty(model, "F");
        Assert.Equal("F((x, y))", property.DisplaySignature);
        Assert.Equal(["x", "y"], property.Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Equal(["(x, y)"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
        Assert.NotEqual(["x", "y"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    // STRUCTURAL PATTERN DELIMITERS SELECT THE VALUE KIND THEY DESTRUCTURE (September 2026): a
    // list pattern is editor-visible syntax like a sequence pattern — its binders are
    // source-backed parameter declarations, references resolve to them, and every surface
    // keeps the written kind of every level.

    [Fact]
    public void Build_ListPatternBinders_AreExplicitParameterDeclarationsWithResolvedReferences()
    {
        var model = BuildModel(
            """
            F([a, b]) = a + b
            F([1, 2])
            """);

        var aDeclaration = Assert.Single(model.FindDeclarations("a"));
        Assert.Equal(OccurrenceKind.ExplicitParameterDefinition, aDeclaration.Kind);
        AssertSpan(aDeclaration.Span, 1, 4, 1, 5);
        var bDeclaration = Assert.Single(model.FindDeclarations("b"));
        AssertSpan(bDeclaration.Span, 1, 7, 1, 8);

        var aReference = ResolutionAt(model, 1, 13);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, aReference.Classification);
        Assert.Equal(aDeclaration, aReference.ResolvedDeclaration);
        var bReference = ResolutionAt(model, 1, 17);
        Assert.Equal(bDeclaration, bReference.ResolvedDeclaration);
    }

    [Fact]
    public void Build_ListPatternInAFamily_DeclaresConditionalBindersPerBranch()
    {
        var model = BuildModel(
            """
            Kind([]) = 0
            Kind([x]) = x
            Kind(xs) = 2
            Kind([5])
            """);

        var xDeclaration = Assert.Single(model.FindDeclarations("x"));
        Assert.Equal(OccurrenceKind.ConditionalBinderDefinition, xDeclaration.Kind);
        AssertSpan(xDeclaration.Span, 2, 7, 2, 8);
        var xReference = ResolutionAt(model, 2, 13);
        Assert.Equal(IdentifierClassification.ConditionalBinderReference, xReference.Classification);
        Assert.Equal(xDeclaration, xReference.ResolvedDeclaration);

        var property = SingleProperty(model, "Kind");
        Assert.Equal(PropertyShape.Conditional, property.Shape);
        Assert.Equal(
            ["Kind([])", "Kind([x])", "Kind(xs)"],
            property.ConditionalBranches.Select(branch => branch.HeadText).ToList());
        Assert.Equal(["x"], property.ConditionalBranches[1].BinderNames.ToList());
        Assert.Empty(property.ConditionalBranches[0].BinderNames);
    }

    [Theory]
    [InlineData("F([x, y]) = x + y", "F", "F([x, y])", "[x, y]")]
    [InlineData("F([*xs]) = xs", "F", "F([*xs])", "[*xs]")]
    [InlineData("F([]) = 0", "F", "F([])", "[]")]
    [InlineData("F(([x, y], z)) = x + y + z", "F", "F(([x, y], z))", "([x, y], z)")]
    [InlineData("G([(x, y), z]) = x + y + z", "G", "G([(x, y), z])", "[(x, y), z]")]
    public void Build_OrdinaryPropertyInfo_DisplaysListPatternSignaturesInTheirWrittenKind(
        string source, string name, string signature, string parameterDisplay)
    {
        var property = SingleProperty(BuildModel(source), name);
        Assert.Equal(signature, property.DisplaySignature);
        Assert.Equal([parameterDisplay], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_DisplaysSequenceValueCollectingExplicitParameterPatternSignature()
    {
        var model = BuildModel("CountSequenceValue((*values)) = values.count");

        var property = SingleProperty(model, "CountSequenceValue");
        Assert.Equal("CountSequenceValue((*values))", property.DisplaySignature);
        Assert.Equal(["*values"], property.Parameters.Select(parameter => parameter.DisplayName).ToList());
        Assert.Equal(["(*values)"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
        Assert.NotEqual(["*values"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_DisplaysNestedSequenceValueRecursiveExplicitParameterPatternSignature()
    {
        var model = BuildModel("G(((*history), previous)) = history.count + previous");

        var property = SingleProperty(model, "G");
        Assert.Equal("G(((*history), previous))", property.DisplaySignature);
        Assert.Equal(["*history", "previous"], property.Parameters.Select(parameter => parameter.DisplayName).ToList());
        Assert.Equal(["((*history), previous)"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
        Assert.NotEqual(["*history", "previous"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
    }

    [Fact]
    public void Build_CallableAliasOfSequenceValuePattern_ShowsTheTargetSignatureUnderItsOwnName()
    {
        // `Use = CountSequenceValue` is a callable alias: its callable IS the target, so the editor
        // shows the target's own (explicitly written) parameters under the alias's name, and names
        // the target — the structural pattern is never flattened into a capture name.
        var model = BuildModel(
            """
            CountSequenceValue((*items)) = items.count
            Use = CountSequenceValue
            """);

        var property = SingleProperty(model, "Use");
        Assert.Equal("Use((*items))", property.DisplaySignature);
        Assert.Equal(["*items"], property.Parameters.Select(parameter => parameter.DisplayName).ToList());
        Assert.Equal([PropertyParameterKind.Explicit], property.Parameters.Select(parameter => parameter.Kind).ToList());
        Assert.Equal(["(*items)"], property.GetParameters(PropertyCallStyle.Plain).Select(parameter => parameter.DisplayName).ToList());
        Assert.Equal("CountSequenceValue", property.AliasTarget!.QualifiedName);
        Assert.Equal("CountSequenceValue((*items))", property.AliasTarget.DisplaySignature);
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_ExposesImplicitParametersInCallableOrder()
    {
        var model = BuildModel(
            """
            Square = x * y
            Square
            """);

        var property = SingleProperty(model, "Square");
        Assert.Equal(PropertyShape.Ordinary, property.Shape);
        Assert.Equal(["x", "y"], property.Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Equal([PropertyParameterKind.Implicit, PropertyParameterKind.Implicit], property.Parameters.Select(parameter => parameter.Kind).ToList());
        Assert.All(property.Parameters, parameter => Assert.Null(parameter.Span));
    }

    [Fact]
    public void Build_ImplicitQuadratic_ExposesDotCallArgumentDependenciesInPropertyInfo()
    {
        var model = BuildModel(
            """
            Quadratic = {
                Discriminant = b ^ 2 - 4 * a * c
                Root1 = (-b + Math.Sqrt(Discriminant)) / (2 * a)
                Root2 = (-b - Math.Sqrt(Discriminant)) / (2 * a)

                Root1, Root2
            }
            Quadratic(1, -5, 6)
            """);

        Assert.Equal(["b", "a", "c"], SingleProperty(model, "Quadratic").Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Equal(["b", "a", "c"], SingleProperty(model, "Discriminant").Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Equal(["b", "a", "c"], SingleProperty(model, "Root1").Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Equal(["b", "a", "c"], SingleProperty(model, "Root2").Parameters.Select(parameter => parameter.Name).ToList());
    }

    [Fact]
    public void Build_OrdinaryPropertyInfo_ExplicitParameterListDoesNotExposeImplicitParameters()
    {
        var parseResult = Parser.Parse("Add(x) = x + y");
        Assert.True(parseResult.HasErrors);
        Assert.Contains(parseResult.Diagnostics, diagnostic =>
            diagnostic.Severity == DiagnosticSeverity.Error
            && diagnostic.Message.Contains("Explicit parameter lists are closed"));

        var model = SemanticModelBuilder.Build(parseResult);

        var property = SingleProperty(model, "Add");
        Assert.Equal(PropertyShape.Ordinary, property.Shape);
        Assert.Equal("Add(x)", property.DisplaySignature);
        Assert.Equal(["x"], property.Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Equal(PropertyParameterKind.Explicit, property.Parameters[0].Kind);
        Assert.NotNull(property.Parameters[0].Span);
        Assert.DoesNotContain(property.Parameters, parameter => parameter.Kind == PropertyParameterKind.Implicit);
    }

    [Fact]
    public void Build_LocalOnlyCapturedNestedProperty_IsResolvedThroughParentDotAccess()
    {
        // Structural dot access SELECTS the declared member whatever its exposure — the
        // front end selects it too and only then refuses this root-level site, before the
        // program runs (Option B, 2026-12-09: an accessibility error, not a different
        // resolution) — so the editor resolves the reference to Prop's declaration. (K1-08,
        // September 2026: local-only members are context-dependent, never universally hidden.)
        var model = BuildModelAllowingNeverPassingReads(
            """
            Algo(x) = {
            Prop = x + 1
            x
            }
            Algo.Prop
            """);

        var property = SingleProperty(model, "Prop");
        Assert.Equal(PropertyExposure.LocalOnlyCapturedAncestorParameters, property.Exposure);
        Assert.False(property.IsExported);

        var declarationProperty = PropertyAt(model, 2, 1);
        Assert.Same(property, declarationProperty);

        var dotResolution = ResolutionAt(model, 5, 6);
        Assert.Equal(IdentifierClassification.PropertyReference, dotResolution.Classification);
        Assert.Equal(new SourceSpan(2, 1, 2, 5), dotResolution.ResolvedDeclaration?.Span);
        Assert.Same(property, dotResolution.ResolvedProperty);
    }

    [Fact]
    public void Build_ExportedNestedProperty_RemainsResolvedThroughParentDotAccess()
    {
        var model = BuildModel(
            """
            Library = {
            Add1 = x + 1
            }
            Library.Add1(6)
            """);

        var property = SingleProperty(model, "Add1");
        Assert.Equal(PropertyExposure.Exported, property.Exposure);
        Assert.True(property.IsExported);

        var dotResolution = ResolutionAt(model, 4, 9);
        Assert.Equal(IdentifierClassification.PropertyReference, dotResolution.Classification);
        Assert.Same(property, dotResolution.ResolvedProperty);
    }

    /// <summary>
    /// THE CHECK-SITE RULE IN THE EDITOR MODEL (owner decision of 2026-11-29, RES-08 "a check that can never pass").
    /// Editors read the classification the front end publishes: a reader inside <c>F</c> of a member declared outside
    /// <c>F</c> whose body writes a path into <c>F</c> is exported, by a path and by an opened name alike, and a member
    /// whose own read of <c>F</c>'s member can pass stays local-only whether or not an unrelated root declaration reads
    /// it. The reference of the last row resolves to that declaration whatever its exposure. (Each source also holds a
    /// read that can never pass where it is written, so since Option B, 2026-12-09, it is refused before it runs; the
    /// editor model publishes the same classification and resolution.)
    /// </summary>
    [Theory]
    [InlineData("F(y) = {\nA = y + 1\npublic H(k) = Box.R + k\nH(1)\n}\nBox = { public R = if(false, F.A, 0) }\nF.H(1)", "H", true)]
    [InlineData("F(y) = {\nopen Box\nA = y + 1\npublic H(k) = R + k\nH(1)\n}\nBox = { public R = if(false, F.A, 0) }\nF.H(1)", "H", true)]
    [InlineData("F(x) = {\npublic G = x + 1\npublic W = F.G\npublic X = [W, 7][1]\nX\n}\nR = F.W\nF.X", "X", false)]
    [InlineData("F(x) = {\npublic G = x + 1\npublic W = F.G\npublic X = [W, 7][1]\nX\n}\nF.X", "X", false)]
    [InlineData("F(x) = {\npublic G = x + 1\npublic W = F.G\npublic X = [W, 7][1]\nX\n}\nR = F.W\nF.W", "W", false)]
    public void Build_CheckSiteClassification_IsWhatTheEditorPublishes(string source, string member, bool exported)
    {
        var parsed = SourceProvenance.ParseAllowingNeverPassingReads(source);
        var model = SemanticModelBuilder.Build(parsed.Parsed);
        var property = SingleProperty(model, member);
        Assert.Equal(exported ? PropertyExposure.Exported : PropertyExposure.LocalOnlyCapturedAncestorParameters,
            property.Exposure);
        Assert.Equal(exported, property.IsExported);
        var dotResolution = ResolutionAt(model, source.Count(c => c == '\n') + 1, 3);
        Assert.Equal(IdentifierClassification.PropertyReference, dotResolution.Classification);
        Assert.Same(property, dotResolution.ResolvedProperty);
    }

    [Theory]
    [InlineData("Lib = { public Sub = { public Q = 1\n y }\n 0 }\n L = Lib.Sub\n A = L.Q + 0", false)]
    [InlineData("A = { public Sub = { public Q = 1\n y } }.Sub.Q + 0", false)]
    [InlineData("Lib = { public Sub = { public Q = 1\n y }\n 0 }\n L = Lib.Sub\n A = { open L\n Q + 0 }", false)]
    [InlineData("open Lib.Sub\n Lib = { public Sub = { public Q = 1\n y }\n 0 }\n A = Q + 0", false)]
    [InlineData("A = { public Q = 1\n y + 0 }.Q + 0", true)]
    [InlineData("Lib = { public Q = 1\n y }\n L = Lib\n A = L.Q + 0", true)]
    public void Build_StaticAccessChecks_PublishExposureWithoutChangingMemberResolution(string declarations, bool exported)
    {
        var source = "F(y) = {\n " + declarations + "\n A\n}\nF.A";
        // A local-only A read by `F.A` at the root is refused before running (Option B, 2026-12-09); the model is the same.
        var parsed = SourceProvenance.ParseAllowingNeverPassingReads(source);
        var model = SemanticModelBuilder.Build(parsed.Parsed);
        var property = SingleProperty(model, "A");
        Assert.Equal(exported ? PropertyExposure.Exported : PropertyExposure.LocalOnlyCapturedAncestorParameters,
            property.Exposure);
        Assert.Equal(exported, property.IsExported);
        var dotResolution = ResolutionAt(model, source.Count(c => c == '\n') + 1, 3);
        Assert.Equal(IdentifierClassification.PropertyReference, dotResolution.Classification);
        Assert.Same(property, dotResolution.ResolvedProperty);
        Assert.Equal(property.Declaration?.Span, dotResolution.ResolvedDeclaration?.Span);
    }

    [Fact]
    public void Build_OuterParametersStayOnAlgorithmMetadata()
    {
        var model = BuildModel(
            """
            Algo(x) = {
            x + 1
            }
            Algo(6)
            """);

        var algo = SingleProperty(model, "Algo");
        Assert.Equal(PropertyShape.Ordinary, algo.Shape);
        var parameter = Assert.Single(algo.Parameters);
        Assert.Equal("x", parameter.Name);
        Assert.Equal(PropertyParameterKind.Explicit, parameter.Kind);
        Assert.NotNull(parameter.Span);

        // No hidden `Output` symbol exists anywhere in this model.
        Assert.Empty(model.FindProperties("Output"));
        Assert.Empty(model.FindDeclarations("Output"));

        var xReference = ResolutionAt(model, 2, 1);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, xReference.Classification);

        var callReference = ResolutionAt(model, 4, 1);
        Assert.Same(algo, callReference.ResolvedProperty);
    }

    [Fact]
    public void Build_ConditionalPropertyInfo_ExposesBranchHeadsInSourceOrder()
    {
        var model = BuildModel(
            """
            F(1) = 100
            F(x) = 0
            F(1)
            """);

        var property = SingleProperty(model, "F");
        Assert.Equal(PropertyShape.Conditional, property.Shape);
        Assert.Empty(property.Parameters);
        Assert.Equal(["F(1)", "F(x)"], property.ConditionalBranches.Select(branch => branch.HeadText).ToList());
        Assert.Empty(property.ConditionalBranches[0].BinderNames);
        Assert.Equal(["x"], property.ConditionalBranches[1].BinderNames.ToList());
        Assert.Equal([1, 2], property.ConditionalBranches.Select(branch => branch.HeadSpan?.Start.Line).ToList());

        var declarations = model.FindDeclarations("F").ToList();
        Assert.Equal(2, declarations.Count);
        Assert.Same(property, model.FindPropertyByDeclaration(declarations[0]));
        Assert.Same(property, model.FindPropertyByDeclaration(declarations[1]));

        var referenceResolution = ResolutionAt(model, 3, 1);
        Assert.Same(property, referenceResolution.ResolvedProperty);
    }

    [Fact]
    public void Build_SinglePlainBinderClause_UsesActualUserAlgorithmShape()
    {
        var model = BuildModel(
            """
            F(x) = x
            F(1)
            """);

        var property = SingleProperty(model, "F");
        Assert.Equal(PropertyShape.Ordinary, property.Shape);
        Assert.Equal(["x"], property.Parameters.Select(parameter => parameter.Name).ToList());
        Assert.Empty(property.ConditionalBranches);
    }

    [Fact]
    public void Build_SingleLiteralClause_RemainsConditional()
    {
        var model = BuildModel(
            """
            F(1) = 1
            F(1)
            """);

        var property = SingleProperty(model, "F");
        Assert.Equal(PropertyShape.Conditional, property.Shape);
        Assert.Empty(property.Parameters);
        Assert.Single(property.ConditionalBranches);
        Assert.Equal("F(1)", property.ConditionalBranches[0].HeadText);
    }

    [Fact]
    public void Build_BuiltinPropertyInfo_ExposesConservativeShape()
    {
        var model = BuildModel("Math.Sqrt");

        var property = PropertyAt(model, 1, 6);
        Assert.Equal("Sqrt", property.Name);
        Assert.Equal(PropertyShape.Builtin, property.Shape);
        Assert.Null(property.Declaration);
        Assert.Equal(["x"], property.Parameters.Select(parameter => parameter.Name).ToList());
        Assert.All(property.Parameters, parameter => Assert.Equal(PropertyParameterKind.Explicit, parameter.Kind));
        Assert.Empty(property.ConditionalBranches);
        Assert.Contains(model.PropertyInfos, candidate => ReferenceEquals(candidate, property));
    }

    [Fact]
    public void Build_PropertyDefinitionAndReferenceShareResolvedPropertyInfo()
    {
        var model = BuildModel(
            """
            Value = 1
            A = Value + 1
            """);

        var definitionResolution = ResolutionAt(model, 1, 1);
        var referenceResolution = ResolutionAt(model, 2, 5);
        var property = SingleProperty(model, "Value");

        Assert.Equal(IdentifierClassification.PropertyDefinition, definitionResolution.Classification);
        Assert.Equal(IdentifierClassification.PropertyReference, referenceResolution.Classification);
        Assert.Same(property, definitionResolution.ResolvedProperty);
        Assert.Same(property, referenceResolution.ResolvedProperty);
        Assert.Same(property, model.FindPropertyByDeclaration(definitionResolution.ResolvedDeclaration!));
    }

    [Fact]
    public void Build_ConditionalPropertyInfo_PreservesSequenceValuePatternShape()
    {
        var model = BuildModel(
            """
            Pair(1, (x, y)) = x
            Pair(1, (2, 3))
            """);

        var property = SingleProperty(model, "Pair");
        Assert.Equal(PropertyShape.Conditional, property.Shape);
        var branch = Assert.Single(property.ConditionalBranches);
        Assert.Equal("Pair(1, (x, y))", branch.HeadText);
        Assert.Equal(["x", "y"], branch.BinderNames.ToList());
    }

    [Fact]
    public void Build_ConditionalPropertyInfo_PreservesDoubleParenSequenceValuePatternShape()
    {
        var model = BuildModel(
            """
            MarkSequenceValueRange((a, b, c)) = 1
            MarkSequenceValueRange(x) = 0
            MarkSequenceValueRange(5)
            """);

        var property = SingleProperty(model, "MarkSequenceValueRange");
        Assert.Equal(PropertyShape.Conditional, property.Shape);
        Assert.Equal(2, property.ConditionalBranches.Count);
        Assert.Equal("MarkSequenceValueRange((a, b, c))", property.ConditionalBranches[0].HeadText);
        Assert.Equal(["a", "b", "c"], property.ConditionalBranches[0].BinderNames.ToList());
        Assert.Equal("MarkSequenceValueRange(x)", property.ConditionalBranches[1].HeadText);
        Assert.Equal(["x"], property.ConditionalBranches[1].BinderNames.ToList());
    }

    [Fact]
    public void Build_ConditionalBranchProperty_IsNotResolvedThroughParentDotAccess()
    {
        // `Outer.Inner` selects a member declared only inside clause branches: the read can never pass, so the program is
        // refused before it runs (owner decision of 2026-12-11, question 1 (a)). The editor's model is the same.
        var model = BuildModelAllowingNeverPassingReads(
            """
            Outer(0) = {
            Inner = 1
            0
            }
            Outer(x) = {
            Inner = x + 1
            x
            }
            Outer.Inner
            """);

        // Declarations in a branch body classify under the ONE self-containment rule: the
        // literal `Inner = 1` is Exported, the binder-capturing `Inner = x + 1` is local-only
        // because the branch binder is an input only the family's call binds. Neither is
        // reachable through the family by name — a conditional exposes no structural
        // members — so `Outer.Inner` stays unresolved regardless of that classification.
        var innerProperties = model.FindProperties("Inner").ToList();
        Assert.Equal(2, innerProperties.Count);
        var selfContained = Assert.Single(innerProperties, property => property.Exposure == PropertyExposure.Exported);
        Assert.True(selfContained.IsExported);
        var binderCapturing = Assert.Single(
            innerProperties, property => property.Exposure == PropertyExposure.LocalOnlyCapturedAncestorParameters);
        Assert.False(binderCapturing.IsExported);

        var dotResolution = ResolutionAt(model, 9, 7);
        Assert.Equal(IdentifierClassification.Unresolved, dotResolution.Classification);
        Assert.Null(dotResolution.ResolvedDeclaration);
        Assert.Null(dotResolution.ResolvedProperty);
    }

    [Fact]
    public void AstWalker_VisitsSemanticDeclarationAndIdentifierSites()
    {
        var parseResult = Parser.Parse(
            """
            public value = 1
            apply(x) = x + value
            match(0) = 0
            match(y) = y
            apply(1).string
            """);

        Assert.False(
            parseResult.HasErrors,
            string.Join(Environment.NewLine, parseResult.Diagnostics.Select(d => d.Message)));

        var walker = new CollectingWalker();
        walker.VisitAlgorithm(parseResult.Root);

        Assert.Equal(["value", "apply", "match", "match"], walker.PropertyDeclarations);
        Assert.Equal(["x"], walker.ExplicitParameters);
        Assert.Equal(["y"], walker.ConditionalBinders);
        Assert.Equal(["value", "apply"], walker.ResolveIdentifiers);
        Assert.Equal(["x", "y"], walker.ParameterIdentifiers);
        Assert.Equal(["string"], walker.DotMembers);
    }

    private sealed class CollectingWalker : AstWalker
    {
        public List<string> PropertyDeclarations { get; } = [];

        public List<string> ExplicitParameters { get; } = [];

        public List<string> ConditionalBinders { get; } = [];

        public List<string> ResolveIdentifiers { get; } = [];

        public List<string> ParameterIdentifiers { get; } = [];

        public List<string> DotMembers { get; } = [];

        protected override void VisitPropertyDeclaration(Property property, SourceSpan span)
            => PropertyDeclarations.Add(property.Name);

        protected override void VisitExplicitParameterDeclaration(Algorithm algorithm, ParameterDeclaration declaration)
            => ExplicitParameters.Add(declaration.Name);

        protected override void VisitConditionalBinderDeclaration(Pattern.Bind pattern, SourceSpan span)
            => ConditionalBinders.Add(pattern.Name);

        protected override void VisitResolveIdentifier(Expr.Resolve expr)
            => ResolveIdentifiers.Add(expr.Name);

        protected override void VisitParameterIdentifier(Expr.Param expr)
            => ParameterIdentifiers.Add(expr.Name);

        protected override void VisitDotMemberIdentifier(Expr.DotCall expr, SourceSpan span)
            => DotMembers.Add(expr.Name);
    }

    // ── Scope visibility (completion) ───────────────────────────────────────

    private static IReadOnlyList<string> SymbolNames(ScopeVisibility scope)
        => scope.Symbols.Select(static symbol => symbol.Name).ToList();

    private static VisibleSymbol SingleSymbol(ScopeVisibility scope, string name)
        => Assert.Single(scope.Symbols, symbol => symbol.Name == name);

    [Fact]
    public void ScopeVisibility_RootListsPropertiesAndImplicitParameters()
    {
        var model = BuildModel("Alpha = 1\nBeta = Alpha + missing\nBeta");

        var root = model.FindScopeAt(new SourcePosition(3, 1));
        Assert.Null(root.Span);
        Assert.Equal(["Alpha", "Beta"], SymbolNames(root));
        Assert.Equal(IdentifierClassification.PropertyReference, SingleSymbol(root, "Alpha").Classification);

        // `missing` is an implicit parameter of Beta's BODY scope, not a root name.
        var betaBody = model.FindScopeAt(new SourcePosition(2, 10));
        Assert.NotNull(betaBody.Span);
        Assert.Equal(
            IdentifierClassification.ImplicitParameterReference,
            SingleSymbol(betaBody, "missing").Classification);
    }

    [Fact]
    public void ScopeVisibility_NestedScopeAppliesOwnershipFirstShadowing()
    {
        var model = BuildModel(
            """
            X = 1
            F(a) = {
              Inner = a + 1
              X = 5
              Inner + X
            }
            F(3)
            """);

        var body = model.FindScopeAt(new SourcePosition(5, 5));
        Assert.Equal(["F", "Inner", "X", "a"], SymbolNames(body));

        // The inner X shadows the root X: exactly one entry, declared on line 4.
        var x = SingleSymbol(body, "X");
        Assert.Equal(4, x.Declaration!.Span.Start.Line);
        Assert.Equal(IdentifierClassification.ExplicitParameterReference, SingleSymbol(body, "a").Classification);

        // At root, X is the line-1 declaration and the parameter is not visible.
        var root = model.FindScopeAt(new SourcePosition(7, 1));
        Assert.Equal(1, SingleSymbol(root, "X").Declaration!.Span.Start.Line);
        Assert.DoesNotContain(root.Symbols, symbol => symbol.Name is "a" or "Inner");
    }

    [Fact]
    public void ScopeVisibility_UserPropertyShadowsBuiltinInMergedView()
    {
        var model = BuildModel("sum = 5\nsum");

        var visible = model.GetVisibleSymbolsAt(new SourcePosition(2, 1));
        var sum = Assert.Single(visible, symbol => symbol.Name == "sum");
        Assert.Equal(IdentifierClassification.PropertyReference, sum.Classification);

        // Unshadowed prelude names merge in exactly once.
        Assert.Single(visible, symbol => symbol.Name == "count");
        Assert.Single(visible, symbol => symbol.Name == "Math");
    }

    [Fact]
    public void ScopeVisibility_OpenProvidesExportedMembersOnly()
    {
        var model = BuildModel(
            """
            Lib = {
              public Tax = 0.21
              Hidden = 5
              public Rate = 1
            }
            Use = {
              open Lib
              Tax + Rate
            }
            Use
            """);

        var use = model.FindScopeAt(new SourcePosition(8, 5));
        Assert.Equal(IdentifierClassification.PropertyReference, SingleSymbol(use, "Tax").Classification);
        Assert.Single(use.Symbols, symbol => symbol.Name == "Rate");
        Assert.DoesNotContain(use.Symbols, symbol => symbol.Name == "Hidden");

        // Inside Lib itself, Hidden is an ordinary directly-visible property.
        var lib = model.FindScopeAt(new SourcePosition(3, 5));
        Assert.Single(lib.Symbols, symbol => symbol.Name == "Hidden");
    }

    [Fact]
    public void ScopeVisibility_OpenDedupAndSameLevelAmbiguityMatchLookup()
    {
        var model = BuildModel(
            """
            A = {
              public X = 1
              public Only = 2
            }
            B = {
              public X = 3
            }
            U = {
              open A, A, B
              1
            }
            U
            """);

        var u = model.FindScopeAt(new SourcePosition(10, 3));

        // `open A, A` dedups first-occurrence-wins, so A is ONE provider and
        // `Only` is offered; X has two distinct providers (A and B) at the same
        // level, is ambiguous exactly like lexical lookup, and is suppressed.
        Assert.Single(u.Symbols, symbol => symbol.Name == "Only");
        Assert.DoesNotContain(u.Symbols, symbol => symbol.Name == "X");
    }

    [Fact]
    public void ScopeVisibility_DirectPreludeBeatsOpenProvidedName()
    {
        var model = BuildModel(
            """
            Lib = {
              public sum = 42
            }
            U = {
              open Lib
              1
            }
            U
            """);

        // Direct-anywhere beats open-anywhere: the prelude `sum` wins, so the
        // scope emits no `sum` entry and the merged view shows the builtin.
        var u = model.FindScopeAt(new SourcePosition(6, 3));
        Assert.DoesNotContain(u.Symbols, symbol => symbol.Name == "sum");

        var mergedSum = Assert.Single(model.GetVisibleSymbolsAt(new SourcePosition(6, 3)), symbol => symbol.Name == "sum");
        Assert.Equal(IdentifierClassification.Builtin, mergedSum.Classification);
    }

    [Fact]
    public void VisibleSymbol_MembersListStructuralDotSurface()
    {
        var model = BuildModel(
            """
            F(a) = {
              public L = a + 1
              public V = 2
              W = 3
              L + V + W
            }
            F(3)
            """);

        // Structural dot ignores public/private (W stays) and selects by declaration, so
        // the local-only L (it captures the ancestor parameter `a`) is a member of the
        // surface too: whether a site may use it is the accessibility question the
        // evaluator decides after selection, not a different member set.
        var f = SingleSymbol(model.FindScopeAt(new SourcePosition(7, 1)), "F");
        Assert.Equal(["L", "V", "W"], f.Members.Select(static member => member.Name).ToList());
        Assert.All(f.Members, static member => Assert.Empty(member.Members));
    }

    [Fact]
    public void ScopeVisibility_ConditionalClauseBodyBindsBinders()
    {
        var model = BuildModel(
            """
            Fib(0) = 0
            Fib(1) = 1
            Fib(n) = Fib(n - 1) + Fib(n - 2)
            Fib(10)
            """);

        var clauseBody = model.FindScopeAt(new SourcePosition(3, 15));
        Assert.Equal(
            IdentifierClassification.ConditionalBinderReference,
            SingleSymbol(clauseBody, "n").Classification);
        Assert.Single(clauseBody.Symbols, symbol => symbol.Name == "Fib");

        // Literal-clause bodies bind nothing.
        Assert.DoesNotContain(model.FindScopeAt(new SourcePosition(4, 1)).Symbols, symbol => symbol.Name == "n");
    }

    [Fact]
    public void ScopeVisibility_BraceArgumentBlockKeepsExactExtent()
    {
        var model = BuildModel("K = a.t\nK(7, {x + 1})");

        var brace = model.FindScopeAt(new SourcePosition(2, 8));
        AssertSpan(Assert.NotNull(brace.Span), 2, 6, 2, 13);
        Assert.Equal(
            IdentifierClassification.ImplicitParameterReference,
            SingleSymbol(brace, "x").Classification);

        // K's one-line body scope carries its implicit parameters.
        var kBody = model.FindScopeAt(new SourcePosition(1, 6));
        Assert.Single(kBody.Symbols, symbol => symbol.Name == "a");
        Assert.Single(kBody.Symbols, symbol => symbol.Name == "t");
    }

    [Fact]
    public void ScopeVisibility_ModuleElaboratedSubtreeEmitsNoRegions()
    {
        var module =
            """
            public Tax = 0.21
            public Deep = {
              public Inner = 1
              Inner
            }
            Helper = 9
            """;
        var model = BuildModel(
            "open 'https://katlang.org/lib.kat'\nTax + 1",
            new Dictionary<string, string> { ["https://katlang.org/lib.kat"] = module });

        // Module nodes carry no positions (the spliced module is its locationless import
        // view): no region may claim current-document positions, so only the root scope
        // exists here.
        var root = Assert.Single(model.ScopeVisibilities);
        Assert.Null(root.Span);

        // The module's exported names are still visible (with members), and the
        // non-exported Helper is not.
        var deep = SingleSymbol(root, "Deep");
        Assert.Equal(["Inner"], deep.Members.Select(static member => member.Name).ToList());
        Assert.Single(root.Symbols, symbol => symbol.Name == "Tax");
        Assert.DoesNotContain(root.Symbols, symbol => symbol.Name == "Helper");
    }

    // ── Module provenance: imported source locations are never document sites (K7-SEM-R1) ──

    private static Func<string, CancellationToken, ValueTask<string>> TrackingDownloader(
        Dictionary<string, string> files,
        ICollection<string> fetched)
    {
        var downloader = MockDownloader(files);
        return (url, cancellationToken) =>
        {
            fetched.Add(url);
            return downloader(url, cancellationToken);
        };
    }

    private static SemanticModel BuildModel(string source, Func<string, CancellationToken, ValueTask<string>> downloader)
    {
        var parseResult = Parser.ParseAsync(source, new RunOptions { DownloadCode = downloader })
            .GetAwaiter().GetResult();
        Assert.False(
            parseResult.HasErrors,
            string.Join(Environment.NewLine, parseResult.Diagnostics.Select(d => d.Message)));
        return SemanticModelBuilder.Build(parseResult);
    }

    private static string Evaluate(string source, Dictionary<string, string> remoteFiles)
        => Evaluate(source, MockDownloader(remoteFiles));

    // The in-memory downloader completes synchronously, so the async engine run does too.
    private static string Evaluate(string source, Func<string, CancellationToken, ValueTask<string>> downloader)
        => KatLangEngine.RunAsync(source, new RunOptions { DownloadCode = downloader })
            .GetAwaiter().GetResult().ToDisplayString();

    private static string[] Lines(string source) => source.Replace("\r", "").Split('\n');

    /// <summary>The document text an identifier site claims: a single-line half-open range inside the document.</summary>
    private static string SliceOf(string source, SourceSpan span)
    {
        var lines = Lines(source);
        Assert.Equal(span.Start.Line, span.End.Line);
        Assert.InRange(span.Start.Line, 1, lines.Length);
        var line = lines[span.Start.Line - 1];
        Assert.InRange(span.Start.Column, 1, line.Length);
        Assert.InRange(span.End.Column, span.Start.Column + 1, line.Length + 1);
        return line.Substring(span.Start.Column - 1, span.End.Column - span.Start.Column);
    }

    private static HashSet<DeclarationOccurrence> DocumentDeclarations(SemanticModel model)
        => new(model.Declarations, ReferenceEqualityComparer.Instance);

    /// <summary>
    /// A declaration a site, property, or symbol points at is either locationless
    /// (<see langword="null"/>) or one of the document's own declaration occurrences —
    /// never a span positioned in some other source text.
    /// </summary>
    private static void AssertDocumentTarget(HashSet<DeclarationOccurrence> declarations, DeclarationOccurrence? target)
    {
        if (target is not null)
            Assert.True(declarations.Contains(target), $"'{target.Name}' at {target.Span} is not a declaration site of this document.");
    }

    private static void AssertDocumentProperty(string source, HashSet<DeclarationOccurrence> declarations, PropertyInfo? property)
    {
        if (property is null)
            return;

        AssertDocumentTarget(declarations, property.Declaration);
        foreach (var parameter in property.Parameters.Concat(property.Signatures.SelectMany(static signature => signature.Parameters)))
        {
            if (parameter.Span is { } parameterSpan)
                Assert.Equal(parameter.Name, SliceOf(source, parameterSpan));
        }

        foreach (var branch in property.ConditionalBranches)
        {
            if (branch.HeadSpan is { } headSpan)
                Assert.Equal(property.Name, SliceOf(source, headSpan));
        }
    }

    private static void AssertDocumentSymbol(string source, HashSet<DeclarationOccurrence> declarations, VisibleSymbol symbol)
    {
        AssertDocumentTarget(declarations, symbol.Declaration);
        AssertDocumentProperty(source, declarations, symbol.Property);
        foreach (var member in symbol.Members)
            AssertDocumentSymbol(source, declarations, member);
    }

    /// <summary>
    /// The identifier-slice invariant over every public listing surface: each declaration,
    /// occurrence, and resolution site slices the document to the identifier written there,
    /// and every declaration or span reachable from a resolution, property, or visible
    /// symbol is either locationless or a document site. Scope hulls are deliberately not
    /// sliced — they are extents, not identifier sites.
    /// </summary>
    private static void AssertIdentifierSitesSliceToTheirSpelling(SemanticModel model, string source)
    {
        var declarations = DocumentDeclarations(model);

        foreach (var declaration in model.Declarations)
            Assert.Equal(declaration.Name, SliceOf(source, declaration.Span));

        foreach (var occurrence in model.IdentifierOccurrences)
            Assert.Equal(occurrence.Name, SliceOf(source, occurrence.Span));

        foreach (var resolution in model.IdentifierResolutions)
        {
            Assert.Equal(resolution.Occurrence.Name, SliceOf(source, resolution.Occurrence.Span));
            AssertDocumentTarget(declarations, resolution.ResolvedDeclaration);
            AssertDocumentProperty(source, declarations, resolution.ResolvedProperty);
        }

        foreach (var property in model.PropertyInfos)
            AssertDocumentProperty(source, declarations, property);

        foreach (var scope in model.ScopeVisibilities)
        {
            foreach (var symbol in scope.Symbols)
                AssertDocumentSymbol(source, declarations, symbol);
        }
    }

    /// <summary>
    /// The position-based query surface, swept over every character of the document: a hit
    /// is one of the listed document sites containing the position, the property and scope
    /// queries agree with it, and no visible symbol points outside the document.
    /// </summary>
    private static void AssertPositionalQueriesReturnOnlyDocumentSites(SemanticModel model, string source)
    {
        var declarations = DocumentDeclarations(model);
        var lines = Lines(source);
        for (var line = 1; line <= lines.Length; line++)
        {
            for (var column = 1; column <= lines[line - 1].Length; column++)
            {
                var resolution = model.FindResolutionAt(new SourcePosition(line, column));
                if (resolution is not null)
                {
                    Assert.Contains(model.IdentifierResolutions, candidate => ReferenceEquals(candidate, resolution));
                    Assert.Equal(resolution.Occurrence.Name, SliceOf(source, resolution.Occurrence.Span));
                    Assert.Equal(line, resolution.Occurrence.Span.Start.Line);
                    Assert.InRange(column, resolution.Occurrence.Span.Start.Column, resolution.Occurrence.Span.End.Column);
                }

                Assert.Same(resolution?.ResolvedProperty, model.FindPropertyAt(new SourcePosition(line, column)));
                Assert.Contains(model.ScopeVisibilities, candidate => ReferenceEquals(candidate, model.FindScopeAt(new SourcePosition(line, column))));
                foreach (var symbol in model.GetVisibleSymbolsAt(new SourcePosition(line, column)))
                    AssertDocumentSymbol(source, declarations, symbol);
            }
        }
    }

    private static PropertyInfo AssertModuleProvidedTarget(IdentifierResolution resolution, string name)
    {
        // The existing no-local-location convention: the target is identified by its
        // property metadata and has no declaration site in this document.
        Assert.Null(resolution.ResolvedDeclaration);
        var target = Assert.IsType<PropertyInfo>(resolution.ResolvedProperty);
        Assert.Equal(name, target.Name);
        Assert.Null(target.Declaration);
        Assert.NotEqual(PropertyShape.Builtin, target.Shape);
        return target;
    }

    private static void AssertNoSites(SemanticModel model, params string[] names)
    {
        foreach (var name in names)
        {
            Assert.Empty(model.FindDeclarations(name));
            Assert.Empty(model.FindResolutions(name));
            Assert.DoesNotContain(model.IdentifierOccurrences, occurrence => occurrence.Name == name);
            Assert.Empty(model.FindProperties(name));
        }
    }

    [Fact]
    public void ModuleProvenance_ImportedPrivateDeclarationDoesNotHijackDocumentLookup()
    {
        // K7-SEM-R1, repro A. The module's private `Fee` is declared at MODULE coordinates
        // 2:1–2:3, which coincide with the document's `Total` reference at 2:1–2:5: a
        // definition site registered for it sorted ahead of the document's own site and won
        // FindResolutionAt(new SourcePosition(2, 1)).
        const string source = "open 'https://katlang.org/lib2.kat'\nTotal + 1";
        var remoteFiles = new Dictionary<string, string>
        {
            ["https://katlang.org/lib2.kat"] = "public Total = 5\nFee = 9",
        };
        var model = BuildModel(source, remoteFiles);

        var reference = ResolutionAt(model, 2, 1);
        Assert.Equal("Total", reference.Occurrence.Name);
        AssertSpan(reference.Occurrence.Span, 2, 1, 2, 6);
        Assert.Equal(OccurrenceKind.ResolveReference, reference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, reference.Classification);
        var target = AssertModuleProvidedTarget(reference, "Total");
        Assert.Equal(PropertyShape.Ordinary, target.Shape);
        Assert.True(target.IsPublic);
        Assert.True(target.IsExported);
        Assert.Same(target, model.FindPropertyAt(new SourcePosition(2, 1)));
        Assert.Same(target, Assert.Single(model.FindProperties("Total")));

        // Fee contributes no site of any kind, and neither does the imported Total's own
        // declaration: the document's reference is the only site in this model.
        AssertNoSites(model, "Fee");
        Assert.Empty(model.Declarations);
        Assert.Same(reference, Assert.Single(model.IdentifierResolutions));
        Assert.Same(reference.Occurrence, Assert.Single(model.IdentifierOccurrences));

        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
        Assert.Equal("6", Evaluate(source, remoteFiles));
    }

    [Fact]
    public void ModuleProvenance_ImportedDeclarationsExposeNoDocumentSites()
    {
        // K7-SEM-R1, repro B. Module coordinates 1:8–1:10 slice the document's URL ("ttp")
        // and 2:1–2:6 slice "Tax + ": neither may surface as a declaration of this document,
        // and neither range may acquire an identifier-definition classification.
        const string source = "open 'https://katlang.org/lib.kat'\nTax + 1";
        var remoteFiles = new Dictionary<string, string>
        {
            ["https://katlang.org/lib.kat"] = "public Tax = 21\nHelper = 9",
        };
        var model = BuildModel(source, remoteFiles);

        Assert.Empty(model.Declarations);
        Assert.DoesNotContain(
            model.IdentifierResolutions,
            resolution => resolution.Classification == IdentifierClassification.PropertyDefinition);
        AssertNoIdentifierSemanticSiteOverlaps(model, StringLiteralSpan(source));
        Assert.Null(model.FindResolutionAt(new SourcePosition(1, 8)));

        var reference = ResolutionAt(model, 2, 1);
        Assert.Equal("Tax", reference.Occurrence.Name);
        AssertSpan(reference.Occurrence.Span, 2, 1, 2, 4);
        Assert.Equal(OccurrenceKind.ResolveReference, reference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, reference.Classification);
        var target = AssertModuleProvidedTarget(reference, "Tax");
        Assert.True(target.IsPublic);
        Assert.Same(reference, Assert.Single(model.FindResolutions("Tax")));

        // Every position of "Tax + " sees the document's reference or nothing — never Helper.
        for (var column = 1; column <= 6; column++)
            Assert.Same(column <= 3 ? reference : null, model.FindResolutionAt(new SourcePosition(2, column)));
        AssertNoSites(model, "Helper");

        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
        Assert.Equal("22", Evaluate(source, remoteFiles));
    }

    [Fact]
    public void ModuleProvenance_DocumentOwnedOpenBlockAndNestedAlgorithmKeepTheirSites()
    {
        // Positive control with the same names declared by the DOCUMENT: suppression follows
        // module provenance, not the presence of an `open`. The inline open block's private
        // Fee and the nested Lib's private Helper keep their local sites even though they are
        // invisible outside their scopes.
        const string source = """
            open {
              public Total = Fee - 4
              Fee = 9
            }
            Lib = {
              public Tax = Helper + 12
              Helper = 9
            }
            Total + Lib.Tax
            """;
        var model = BuildModel(source);

        Assert.Equal(
            [("Total", 2, 10, 15), ("Fee", 3, 3, 6), ("Lib", 5, 1, 4), ("Tax", 6, 10, 13), ("Helper", 7, 3, 9)],
            model.Declarations
                .Select(static declaration => (declaration.Name, declaration.Span.Start.Line, declaration.Span.Start.Column, declaration.Span.End.Column))
                .ToList());
        foreach (var declaration in model.Declarations)
        {
            Assert.Equal(OccurrenceKind.PropertyDefinition, declaration.Kind);
            var definition = Assert.Single(
                model.IdentifierResolutions,
                resolution => ReferenceEquals(resolution.Occurrence, declaration));
            Assert.Equal(IdentifierClassification.PropertyDefinition, definition.Classification);
            Assert.Same(declaration, definition.ResolvedDeclaration);
            Assert.Same(model.FindPropertyByDeclaration(declaration), definition.ResolvedProperty);
            Assert.Same(declaration, definition.ResolvedProperty!.Declaration);
        }

        var fee = Assert.Single(model.FindDeclarations("Fee"));
        var feeReference = ResolutionAt(model, 2, 18);
        Assert.Equal(OccurrenceKind.ResolveReference, feeReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, feeReference.Classification);
        Assert.Same(fee, feeReference.ResolvedDeclaration);

        var helper = Assert.Single(model.FindDeclarations("Helper"));
        var helperReference = ResolutionAt(model, 6, 16);
        Assert.Equal(IdentifierClassification.PropertyReference, helperReference.Classification);
        Assert.Same(helper, helperReference.ResolvedDeclaration);

        var total = Assert.Single(model.FindDeclarations("Total"));
        var totalReference = ResolutionAt(model, 9, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, totalReference.Classification);
        Assert.Same(total, totalReference.ResolvedDeclaration);
        Assert.Same(total, totalReference.ResolvedProperty!.Declaration);

        var lib = Assert.Single(model.FindDeclarations("Lib"));
        Assert.Same(lib, ResolutionAt(model, 9, 9).ResolvedDeclaration);
        var tax = Assert.Single(model.FindDeclarations("Tax"));
        var taxReference = ResolutionAt(model, 9, 13);
        Assert.Equal(OccurrenceKind.DotMemberReference, taxReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, taxReference.Classification);
        Assert.Same(tax, taxReference.ResolvedDeclaration);

        // Visibility: the open provides Total (public) to the root, never Fee; inside the
        // block both are directly visible with their local declaration sites.
        var root = model.FindScopeAt(new SourcePosition(9, 1));
        Assert.Same(total, SingleSymbol(root, "Total").Declaration);
        Assert.DoesNotContain(root.Symbols, symbol => symbol.Name is "Fee" or "Tax" or "Helper");
        var block = model.FindScopeAt(new SourcePosition(3, 3));
        Assert.Same(fee, SingleSymbol(block, "Fee").Declaration);
        Assert.Same(total, SingleSymbol(block, "Total").Declaration);

        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
        Assert.Equal("26", KatLangEngine.Run(source).ToDisplayString());
    }

    [Fact]
    public void InvalidOpenTargetMember_ReportsTheResolverDiagnostic_OnAnUnchangedModel()
    {
        // X-48: an open target is validated like any body, so the parse result an editor reads
        // carries the resolver's bare-forwarding verdict at the bare `N`. The verdict adds a
        // diagnostic only: the elaborated tree, and so the model built from it, is the one the
        // resolver always produced for this text — `P` keeps its written signature `P(x)` and its
        // row still resolves to the target's own `N`.
        const string source = """
            open {
              N(y) = y
              public P(x) = N
              public X = 1
            }
            X
            """;
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var error = Assert.Single(parsed.Diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Equal(DiagnosticCode.UnforwardableParameter, error.Code);
        AssertSpan(Assert.NotNull(error.Span), 3, 17, 3, 18);

        var model = SemanticModelBuilder.Build(parsed.Parsed);
        AssertPropertySignature(SingleProperty(model, "P"), "P(x)", "x");
        var n = Assert.Single(model.FindDeclarations("N"));
        var bareN = ResolutionAt(model, 3, 17);
        Assert.Equal(IdentifierClassification.PropertyReference, bareN.Classification);
        Assert.Same(n, bareN.ResolvedDeclaration);
    }

    [Theory]
    [InlineData("[{0}]")]
    [InlineData("({0} + 0)")]
    [InlineData("-{0}")]
    [InlineData("Pick({0})")]
    public void RejectedOpenTarget_IsModeledInThePreludeRootedRegion_LikeACaptureRow(string shape)
    {
        // Everything written in an open target belongs to a region rooted at the prelude: parameter detection,
        // implicit-argument resolution and open-provider validation elaborate every shape there, and static admission
        // declares the blocks written in it there. The model visited a capture row (`open (…, 0)`) in that region but
        // every other shape the parser rejects under the OPENER: a name the opener's chain declares resolved to that
        // declaration, and a block had no completed context, so the member read from it stayed unresolved (and a lookup
        // through the block's own `open` threw; RejectedOpenTargetBlockTests). Each shape is now modeled exactly like
        // the capture row holding the same item.
        foreach (var item in new[] { "L", "{ public X = Y }.X" })
        {
            var rejected = SitesOf(shape.Replace("{0}", item, StringComparison.Ordinal), item);
            Assert.Equal(SitesOf("(" + item + ", 0)", item), rejected);
            // The root's `L` is not visible in that region; the block's `Y` is its own `X`'s implicit parameter there.
            List<(string, OccurrenceKind, IdentifierClassification, int, SourcePosition?)> expected = item == "L"
                ? [("L", OccurrenceKind.ResolveReference, IdentifierClassification.Unresolved, 0, null)]
                : [
                    ("X", OccurrenceKind.PropertyDefinition, IdentifierClassification.PropertyDefinition, 9, new SourcePosition(5, 9)),
                    ("Y", OccurrenceKind.ParameterReference, IdentifierClassification.ImplicitParameterReference, 13, null),
                    ("X", OccurrenceKind.DotMemberReference, IdentifierClassification.PropertyReference, 17, new SourcePosition(5, 9)),
                ];
            Assert.Equal(expected, rejected);
        }

        // The sites of the item inside `open <target>` on line 5, at columns relative to the item; a declaration on
        // that line is relative too.
        static List<(string, OccurrenceKind, IdentifierClassification, int, SourcePosition?)> SitesOf(string target, string item)
        {
            var source = "L = { public X = 1 }\nPick(v) = v\nY = 2\nA = {\n    open " + target + "\n    1\n}\nA";
            var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
            Assert.Equal(DiagnosticCode.BadOpenForm, Assert.Single(parsed.Diagnostics).Code);
            var start = 10 + target.IndexOf(item, StringComparison.Ordinal);
            var model = SemanticModelBuilder.Build(parsed.Parsed);
            Assert.DoesNotContain(model.GetVisibleSymbolsAt(new SourcePosition(5, start)), symbol => symbol.Name == "L");
            Assert.Contains(model.GetVisibleSymbolsAt(new SourcePosition(6, 5)), symbol => symbol.Name == "L");
            return model.IdentifierResolutions
                .Where(r => r.Occurrence.Span.Start.Line == 5 && r.Occurrence.Span.Start.Column >= start
                    && r.Occurrence.Span.End.Column <= start + item.Length)
                .OrderBy(static r => r.Occurrence.Span.Start.Column)
                .Select(r => (r.Occurrence.Name, r.Occurrence.Kind, r.Classification, r.Occurrence.Span.Start.Column - start,
                    r.ResolvedDeclaration?.Span.Start is { } at
                        ? (SourcePosition?)(at.Line == 5 ? new SourcePosition(5, at.Column - start) : at)
                        : null))
                .ToList();
        }
    }

    [Fact]
    public void ModuleProvenance_LocalContentAfterImportedOpenKeepsItsSites()
    {
        // Suppression must not leak past the imported subtree: document declarations,
        // references, and a nested algorithm written AFTER the open keep every site, a local
        // Helper shadows the module's public Helper (direct beats open), and references to the
        // imported Total still bind to the locationless imported target.
        const string source = """
            open 'https://katlang.org/lib.kat'
            Local = Total + 1
            Helper = 3
            F = {
              Fee = Helper + Total
              Fee
            }
            Local + F
            """;
        var remoteFiles = new Dictionary<string, string>
        {
            ["https://katlang.org/lib.kat"] = "public Total = 5\nFee = 9\npublic Helper = 100",
        };
        var model = BuildModel(source, remoteFiles);

        Assert.Equal(
            [("Local", 2, 1, 6), ("Helper", 3, 1, 7), ("F", 4, 1, 2), ("Fee", 5, 3, 6)],
            model.Declarations
                .Select(static declaration => (declaration.Name, declaration.Span.Start.Line, declaration.Span.Start.Column, declaration.Span.End.Column))
                .ToList());

        var helper = Assert.Single(model.FindDeclarations("Helper"));
        var helperReference = ResolutionAt(model, 5, 9);
        Assert.Equal(IdentifierClassification.PropertyReference, helperReference.Classification);
        Assert.Same(helper, helperReference.ResolvedDeclaration);
        Assert.Same(helper, helperReference.ResolvedProperty!.Declaration);

        var fee = Assert.Single(model.FindDeclarations("Fee"));
        var feeReference = ResolutionAt(model, 6, 3);
        Assert.Equal(IdentifierClassification.PropertyReference, feeReference.Classification);
        Assert.Same(fee, feeReference.ResolvedDeclaration);

        foreach (var (line, column) in new[] { (2, 9), (5, 18) })
        {
            var totalReference = ResolutionAt(model, line, column);
            Assert.Equal("Total", totalReference.Occurrence.Name);
            Assert.Equal(IdentifierClassification.PropertyReference, totalReference.Classification);
            AssertModuleProvidedTarget(totalReference, "Total");
        }

        Assert.Same(Assert.Single(model.FindDeclarations("Local")), ResolutionAt(model, 8, 1).ResolvedDeclaration);
        Assert.Same(Assert.Single(model.FindDeclarations("F")), ResolutionAt(model, 8, 9).ResolvedDeclaration);
        Assert.Equal(2, model.FindResolutions("Total").Count);
        Assert.Equal(2, model.FindResolutions("Fee").Count);
        Assert.Equal(2, model.FindResolutions("Helper").Count);

        // The nested block sees its own Fee and the local Helper; the module's private Fee and
        // public Helper never reach either scope, and Total is visible without a location.
        var block = model.FindScopeAt(new SourcePosition(6, 3));
        Assert.Same(fee, SingleSymbol(block, "Fee").Declaration);
        Assert.Same(helper, SingleSymbol(block, "Helper").Declaration);
        Assert.Null(SingleSymbol(block, "Total").Declaration);
        var root = model.FindScopeAt(new SourcePosition(8, 1));
        Assert.DoesNotContain(root.Symbols, symbol => symbol.Name == "Fee");
        Assert.Same(helper, SingleSymbol(root, "Helper").Declaration);
        var visibleTotal = SingleSymbol(root, "Total");
        Assert.Equal(IdentifierClassification.PropertyReference, visibleTotal.Classification);
        Assert.Null(visibleTotal.Declaration);
        Assert.Equal("Total", visibleTotal.Property!.Name);

        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
        Assert.Equal("14", Evaluate(source, remoteFiles));
    }

    [Fact]
    public void ModuleProvenance_SuppressionIsInheritedAtEveryDepthAndAcrossChainedModules()
    {
        // An ordinary nested algorithm inside the module, and a module that opens another
        // module: no declaration, reference, or classification site surfaces from any depth,
        // while the document's references bind to the imported targets.
        const string source = "open 'https://katlang.org/lib.kat'\nTax + Deep.Inner";
        var remoteFiles = new Dictionary<string, string>
        {
            ["https://katlang.org/lib.kat"] = """
                open 'https://katlang.org/base.kat'
                public Tax = Base + 1
                public Deep = {
                  public Inner = Base - 19
                  Secret = 2
                  Inner
                }
                Helper = 9
                """,
            ["https://katlang.org/base.kat"] = "public Base = 20\nHidden = 3",
        };
        var fetched = new List<string>();
        var model = BuildModel(source, TrackingDownloader(remoteFiles, fetched));

        // Both modules were elaborated (not deferred): the sources were fetched and no name
        // is left indeterminate.
        Assert.Equal(["https://katlang.org/lib.kat", "https://katlang.org/base.kat"], fetched);
        Assert.DoesNotContain(
            model.IdentifierResolutions,
            resolution => resolution.Classification is IdentifierClassification.DeferredModuleReference or IdentifierClassification.Unresolved);

        Assert.Empty(model.Declarations);
        Assert.Equal(
            [("Tax", 2, 1, 4), ("Deep", 2, 7, 11), ("Inner", 2, 12, 17)],
            model.IdentifierOccurrences
                .Select(static occurrence => (occurrence.Name, occurrence.Span.Start.Line, occurrence.Span.Start.Column, occurrence.Span.End.Column))
                .ToList());
        AssertNoSites(model, "Base", "Hidden", "Secret", "Helper");

        var taxReference = ResolutionAt(model, 2, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, taxReference.Classification);
        AssertModuleProvidedTarget(taxReference, "Tax");

        var deepReference = ResolutionAt(model, 2, 7);
        Assert.Equal(IdentifierClassification.PropertyReference, deepReference.Classification);
        AssertModuleProvidedTarget(deepReference, "Deep");

        var innerReference = ResolutionAt(model, 2, 12);
        Assert.Equal(OccurrenceKind.DotMemberReference, innerReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, innerReference.Classification);
        var inner = AssertModuleProvidedTarget(innerReference, "Inner");
        Assert.True(inner.IsPublic);
        Assert.Same(innerReference, Assert.Single(model.FindResolutions("Inner")));

        // Visibility: lib's public names, and nothing that lib merely opened or kept private.
        // Deep's structural member surface lists its declared members (private ones included,
        // as structural dot access reaches them), every one locationless.
        var root = Assert.Single(model.ScopeVisibilities);
        Assert.Null(root.Span);
        Assert.Equal(["Deep", "Tax"], root.Symbols.Select(static symbol => symbol.Name).ToList());
        var deep = SingleSymbol(root, "Deep");
        Assert.Null(deep.Declaration);
        Assert.Equal(["Inner", "Secret"], deep.Members.Select(static member => member.Name).ToList());
        Assert.All(deep.Members, member => Assert.Null(member.Declaration));
        Assert.All(deep.Members, member => Assert.Null(member.Property!.Declaration));

        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
        Assert.Equal("22", Evaluate(source, remoteFiles));
    }

    [Fact]
    public void ModuleProvenance_ImportedCallableMetadataCarriesNoDocumentSpans()
    {
        // Imported explicit parameters and clause binders are declarations positioned in the
        // module: they register no sites, and the imported property metadata keeps its
        // callable shape without any span a consumer could take for a document position.
        const string source = "open 'https://katlang.org/lib.kat'\nScale(2) + Pick(1)";
        var remoteFiles = new Dictionary<string, string>
        {
            ["https://katlang.org/lib.kat"] = "public Scale(x) = x * 2\npublic Pick(0) = 0\npublic Pick(n) = n",
        };
        var model = BuildModel(source, remoteFiles);

        Assert.Empty(model.Declarations);
        AssertNoSites(model, "x", "n");

        var scale = AssertModuleProvidedTarget(ResolutionAt(model, 2, 1), "Scale");
        Assert.Equal(PropertyShape.Ordinary, scale.Shape);
        AssertPropertySignature(scale, "Scale(x)", "x");
        var x = Assert.Single(scale.Parameters);
        Assert.Equal(PropertyParameterKind.Explicit, x.Kind);
        Assert.Null(x.Span);
        Assert.All(scale.Signatures.SelectMany(static signature => signature.Parameters), parameter => Assert.Null(parameter.Span));

        var pick = AssertModuleProvidedTarget(ResolutionAt(model, 2, 12), "Pick");
        Assert.Equal(PropertyShape.Conditional, pick.Shape);
        Assert.Equal(["Pick(0)", "Pick(n)"], pick.ConditionalBranches.Select(static branch => branch.HeadText).ToList());
        Assert.All(pick.ConditionalBranches, branch => Assert.Null(branch.HeadSpan));
        Assert.All(pick.Signatures.SelectMany(static signature => signature.Parameters), parameter => Assert.Null(parameter.Span));

        // Apart from the spans, the imported metadata is exactly what the same declarations
        // produce when they are written in the document itself.
        var local = BuildModel("public Scale(x) = x * 2\npublic Pick(0) = 0\npublic Pick(n) = n\nScale(2) + Pick(1)");
        var localScale = SingleProperty(local, "Scale");
        Assert.Equal(localScale.DisplaySignature, scale.DisplaySignature);
        Assert.Equal(
            localScale.Signatures.Select(static signature => signature.DisplayText),
            scale.Signatures.Select(static signature => signature.DisplayText));
        Assert.NotNull(Assert.Single(localScale.Parameters).Span);
        var localPick = SingleProperty(local, "Pick");
        Assert.Equal(localPick.DisplaySignature, pick.DisplaySignature);
        Assert.Equal(
            localPick.ConditionalBranches.Select(static branch => branch.HeadText),
            pick.ConditionalBranches.Select(static branch => branch.HeadText));
        Assert.Equal(
            localPick.Signatures.Select(static signature => signature.DisplayText),
            pick.Signatures.Select(static signature => signature.DisplayText));
        Assert.All(localPick.ConditionalBranches, branch => Assert.NotNull(branch.HeadSpan));

        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
        Assert.Equal("5", Evaluate(source, remoteFiles));
    }

    [Fact]
    public void ModuleProvenance_LookupReachingAnUnwalkedModuleSubtreeIsLocationless()
    {
        // Provenance is structural, not a walk position: A's body is analyzed before the walk
        // reaches M's value (the module), so the lookup of T — a member of the NESTED module
        // algorithm Sub, reached through `open M.Sub` — creates T's symbol from document
        // context. It must still be locationless, and Sub/T/Hid must register no sites.
        const string source = "open M.Sub\nA = T\nM = load('https://katlang.org/lib.kat')\nA + 1";
        var remoteFiles = new Dictionary<string, string>
        {
            ["https://katlang.org/lib.kat"] = "public Sub = {\n  public T = 4\n  Hid = 1\n}",
        };
        var model = BuildModel(source, remoteFiles);

        Assert.Equal(
            [("A", 2, 1, 2), ("M", 3, 1, 2)],
            model.Declarations
                .Select(static declaration => (declaration.Name, declaration.Span.Start.Line, declaration.Span.Start.Column, declaration.Span.End.Column))
                .ToList());
        AssertNoSites(model, "Hid");
        Assert.Empty(model.FindDeclarations("Sub"));
        Assert.Empty(model.FindDeclarations("T"));

        var openHead = ResolutionAt(model, 1, 6);
        Assert.Equal(OccurrenceKind.OpenTargetReference, openHead.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.OpenTarget, openHead.Classification);
        Assert.Same(Assert.Single(model.FindDeclarations("M")), openHead.ResolvedDeclaration);

        var openMember = ResolutionAt(model, 1, 8);
        Assert.Equal(OccurrenceKind.OpenTargetMemberReference, openMember.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.OpenTarget, openMember.Classification);
        AssertModuleProvidedTarget(openMember, "Sub");

        var tReference = ResolutionAt(model, 2, 5);
        Assert.Equal(OccurrenceKind.ResolveReference, tReference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, tReference.Classification);
        AssertModuleProvidedTarget(tReference, "T");
        Assert.Same(tReference, Assert.Single(model.FindResolutions("T")));

        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
        Assert.Equal("5", Evaluate(source, remoteFiles));
    }

    [Fact]
    public void ModuleProvenance_EqualCoordinatesDoNotConflateDistinctSourceAnchors()
    {
        const string source = "open 'https://katlang.org/lib.kat'\nTotal";
        var model = BuildModel(source, new Dictionary<string, string>
        {
            ["https://katlang.org/lib.kat"] = "public Total = 5\nTotal",
        });

        // The module's own Total reference has exactly the document reference's spelling,
        // and was written at exactly the same coordinates in the module's text; it carries
        // none here, so only the document-backed occurrence is emitted.
        var reference = Assert.Single(model.IdentifierResolutions);
        Assert.Equal("Total", reference.Occurrence.Name);
        Assert.Equal(OccurrenceKind.ResolveReference, reference.Occurrence.Kind);
        Assert.Equal(IdentifierClassification.PropertyReference, reference.Classification);
        AssertSpan(reference.Occurrence.Span, 2, 1, 2, 6);
        var target = AssertModuleProvidedTarget(reference, "Total");
        Assert.Same(target, Assert.Single(model.GetVisibleSymbolsAt(new SourcePosition(2, 1)), symbol => symbol.Name == "Total").Property);
        Assert.Empty(model.Declarations);
        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
    }

    [Fact]
    public async Task ModuleProvenance_AModuleIsPositionedOnlyWhenParsedAsTheCurrentDocument()
    {
        // The module's row is a calculation, so its spliced root stays an ordinary module body (a module
        // whose one row is a bare reference is a structural forwarding carrier, M4★ — pinned by
        // ModuleProvenance_EqualCoordinatesDoNotConflateDistinctSourceAnchors).
        const string moduleSource = "open 'https://katlang.org/base.kat'\npublic Total = Base + 1\nTotal + 0";
        var options = new RunOptions
        {
            DownloadCode = (url, _) => ValueTask.FromResult(url.EndsWith("/lib.kat", StringComparison.Ordinal)
                ? moduleSource : "public Base = 4\nHidden = 3"),
        };
        var parsed = await Parser.ParseAsync("open 'https://katlang.org/lib.kat'\nTotal", options);
        Assert.False(parsed.HasErrors);
        Assert.False(Assert.IsType<Algorithm.User>(parsed.Root).IsModuleElaborated);
        var module = Assert.IsType<Algorithm.User>(
            Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(parsed.Root.Opens)).Algorithm);
        Assert.True(module.IsModuleElaborated);

        // The SPLICED module is its locationless import view: supplying it to Build treats it
        // as the current document (its own mark is ignored) but it carries no positions of
        // any document, so nothing is a site — no declaration, no occurrence, no region.
        var viewModel = SemanticModelBuilder.Build(module);
        Assert.Empty(viewModel.Declarations);
        Assert.Empty(viewModel.IdentifierOccurrences);
        Assert.Empty(viewModel.IdentifierResolutions);
        Assert.Null(Assert.Single(viewModel.ScopeVisibilities).Span);
        Assert.Null(Assert.Single(viewModel.ScopeVisibilities).Symbols.Single(symbol => symbol.Name == "Total").Declaration);

        // The module's own coordinates exist exactly where it is processed as its own
        // source: parsing ITS text as the document yields its sites, while what it imports
        // in turn stays locationless.
        var model = SemanticModelBuilder.Build(await Parser.ParseAsync(moduleSource, options));
        var total = Assert.Single(model.FindDeclarations("Total"));
        AssertSpan(total.Span, 2, 8, 2, 13);
        var reference = ResolutionAt(model, 3, 1);
        Assert.Equal(IdentifierClassification.PropertyReference, reference.Classification);
        Assert.Same(total, reference.ResolvedDeclaration);
        Assert.Same(model.FindPropertyByDeclaration(total), reference.ResolvedProperty);
        var imported = ResolutionAt(model, 2, 16);
        Assert.Equal("Base", imported.Occurrence.Name);
        Assert.Equal(IdentifierClassification.PropertyReference, imported.Classification);
        AssertModuleProvidedTarget(imported, "Base");
        AssertNoSites(model, "Hidden");
        Assert.Empty(model.FindDeclarations("Base"));
        AssertIdentifierSitesSliceToTheirSpelling(model, moduleSource);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, moduleSource);
    }

    [Fact]
    public async Task ModuleProvenance_CachedModuleDagSharesLocationlessTargets()
    {
        const string source = "A = load('https://katlang.org/lib.kat')\nB = load('https://katlang.org/lib.kat')\nA.F(2) + B.F(3)";
        var fetches = 0;
        var parsed = await Parser.ParseAsync(source, new RunOptions
        {
            DownloadCode = (_, _) =>
            {
                fetches++;
                return ValueTask.FromResult("public F(x) = x + 1\nHidden = 9");
            },
        });
        Assert.False(parsed.HasErrors);
        Assert.Equal(1, fetches);
        Assert.Same(parsed.Root.Properties[0].Value, parsed.Root.Properties[1].Value);

        var model = SemanticModelBuilder.Build(parsed);
        Assert.Equal(["A", "B"], model.Declarations.Select(declaration => declaration.Name));
        var first = ResolutionAt(model, 3, 3);
        var second = ResolutionAt(model, 3, 12);
        Assert.Equal(IdentifierClassification.PropertyReference, first.Classification);
        Assert.Equal(IdentifierClassification.PropertyReference, second.Classification);
        Assert.Equal(OccurrenceKind.DotMemberReference, first.Occurrence.Kind);
        Assert.Equal(OccurrenceKind.DotMemberReference, second.Occurrence.Kind);
        var target = AssertModuleProvidedTarget(first, "F");
        Assert.Same(target, AssertModuleProvidedTarget(second, "F"));
        AssertPropertySignature(target, "F(x)", "x");
        AssertNoSites(model, "Hidden", "x");
        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
        Assert.Equal(1, fetches); // Building and querying the model perform no I/O.
    }

    [Fact]
    public async Task ModuleProvenance_SharedImportedNodesDoNotAcquireDocumentSites()
    {
        const string source = "open 'https://katlang.org/lib.kat', 'https://katlang.org/other.kat'\nAlias = 0\nLocal = 3\nLocal";
        var parsed = await Parser.ParseAsync(source, new RunOptions
        {
            DownloadCode = (url, _) => ValueTask.FromResult(url.EndsWith("/lib.kat", StringComparison.Ordinal)
                ? "public F(x) = x + 1\nFee = 9\n{ F(2) }"
                : "public F(other) = other + 2"),
        });
        Assert.False(parsed.HasErrors);
        var module = Assert.IsType<Expr.AlgorithmExpr>(parsed.Root.Opens[0]).Algorithm;
        var imported = Assert.Single(module.Properties, property => property.Name == "F");
        var alias = Assert.Single(parsed.Root.Properties, property => property.Name == "Alias");
        var sharedBlock = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(module.Output));

        // The public Build(Algorithm) path accepts shared acyclic graphs. Moving the SAME
        // imported declaration/reference under another parent gives it no position: the
        // imported nodes are locationless, so no provenance bookkeeping is needed for them.
        // Alias has a local declaration and a copied algorithm with shared imported
        // body/parameter nodes. F is also installed directly: it must beat BOTH opens.
        var root = parsed.Root with
        {
            Properties = [imported, alias with { Value = imported.Value with { } },
                .. parsed.Root.Properties.Where(property => property.Name != "Alias")],
            Output = new OutputBundle([sharedBlock,
                sharedBlock with { Algorithm = sharedBlock.Algorithm with { } }, .. parsed.Root.Output]),
        };
        var model = SemanticModelBuilder.Build(root);

        Assert.Equal(["Alias", "Local"], model.Declarations.Select(declaration => declaration.Name));
        AssertNoSites(model, "F", "Fee", "x", "other");
        var local = ResolutionAt(model, 4, 1);
        Assert.Equal("Local", local.Occurrence.Name);
        Assert.Same(Assert.Single(model.FindDeclarations("Local")), local.ResolvedDeclaration);
        var aliasInfo = SingleProperty(model, "Alias");
        Assert.Same(Assert.Single(model.FindDeclarations("Alias")), aliasInfo.Declaration);
        AssertPropertySignature(aliasInfo, "Alias(x)", "x");
        Assert.Null(Assert.Single(aliasInfo.Parameters).Span);
        var visible = Assert.Single(model.GetVisibleSymbolsAt(new SourcePosition(4, 1)), symbol => symbol.Name == "F");
        Assert.Equal(IdentifierClassification.PropertyReference, visible.Classification);
        Assert.Null(visible.Declaration);
        Assert.Equal("F(x)", visible.Property!.DisplaySignature);
        // The copied block has no extent (its nodes are locationless), so it cannot create a
        // local scope over the document's Local declaration either.
        Assert.Same(model.ScopeVisibilities[0], model.FindScopeAt(new SourcePosition(3, 1)));
        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
    }

    [Fact]
    public async Task ModuleProvenance_LocalAliasToImportedBodyKeepsOnlyLocalDeclarationSpans()
    {
        const string source = "open 'https://katlang.org/lib.kat'\nAlias = 0\nAlias";
        var parsed = await Parser.ParseAsync(source, new RunOptions
        {
            DownloadCode = (_, _) => ValueTask.FromResult(
                "public Pick(n, 0) = n\npublic Pick(n, k) = n + k"),
        });
        Assert.False(parsed.HasErrors);
        var module = Assert.IsType<Expr.AlgorithmExpr>(Assert.Single(parsed.Root.Opens)).Algorithm;
        var imported = Assert.Single(module.Properties);
        var alias = Assert.Single(parsed.Root.Properties);
        var model = SemanticModelBuilder.Build(parsed.Root with
        {
            // Copying the family retains shared branch patterns and bodies, which carry no
            // spans at all (the module is its locationless import view) even though this
            // algorithm has a local owner.
            Properties = [alias with { Value = imported.Value with { } }],
        });

        var info = SingleProperty(model, "Alias");
        Assert.Equal(PropertyShape.Conditional, info.Shape);
        var declaration = Assert.Single(model.FindDeclarations("Alias"));
        Assert.Same(declaration, info.Declaration);
        Assert.Equal(declaration.Span, info.ConditionalBranches[0].HeadSpan);
        Assert.Equal("n", info.Signatures[0].Parameters[0].Name);
        Assert.Equal("Alias(n, 0)", info.ConditionalBranches[0].HeadText);
        Assert.Equal(new[] { "n", "k" }, info.ConditionalBranches[1].BinderNames);
        Assert.Null(info.Signatures[0].Parameters[0].Span);
        Assert.Same(info, ResolutionAt(model, 3, 1).ResolvedProperty);
        AssertNoSites(model, "Pick", "n", "k");
        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);
    }

    [Fact]
    public void ModuleProvenance_VisibilityAndDeferredModuleBoundaryAreUnchanged()
    {
        // The eager open's public name stays visible (locationless) and its private name does
        // not leak; the deferred branch (B2c) keeps its indeterminate classification and its
        // module is never fetched — by the model build or by an evaluation that selects the
        // other branch.
        const string source = """
            open 'https://katlang.org/lib2.kat'
            F(0) = {
              open 'https://katlang.org/deferred.kat'
              Later + Total
            }
            F(1) = Total
            F(1)
            """;
        var remoteFiles = new Dictionary<string, string>
        {
            ["https://katlang.org/lib2.kat"] = "public Total = 5\nFee = 9",
        };
        var fetched = new List<string>();
        var model = BuildModel(source, TrackingDownloader(remoteFiles, fetched));
        Assert.Equal(["https://katlang.org/lib2.kat"], fetched);

        var later = Assert.Single(model.FindResolutions("Later"));
        Assert.Equal(IdentifierClassification.DeferredModuleReference, later.Classification);
        Assert.Null(later.ResolvedDeclaration);
        Assert.Null(later.ResolvedProperty);

        // Under the deferred open, the eagerly imported Total is indeterminate (the deferred
        // module may supply or ambiguate it); outside it, it is the imported target.
        var deferredTotal = ResolutionAt(model, 4, 11);
        Assert.Equal(IdentifierClassification.DeferredModuleReference, deferredTotal.Classification);
        Assert.Null(deferredTotal.ResolvedDeclaration);
        var eagerTotal = ResolutionAt(model, 6, 8);
        Assert.Equal(IdentifierClassification.PropertyReference, eagerTotal.Classification);
        AssertModuleProvidedTarget(eagerTotal, "Total");

        var visibleTotal = Assert.Single(model.GetVisibleSymbolsAt(new SourcePosition(6, 8)), symbol => symbol.Name == "Total");
        Assert.Equal(IdentifierClassification.PropertyReference, visibleTotal.Classification);
        Assert.Null(visibleTotal.Declaration);
        Assert.Equal("Total", visibleTotal.Property!.Name);
        Assert.DoesNotContain(model.GetVisibleSymbolsAt(new SourcePosition(6, 8)), symbol => symbol.Name == "Fee");
        var deferredVisibleTotal = Assert.Single(model.GetVisibleSymbolsAt(new SourcePosition(4, 3)), symbol => symbol.Name == "Total");
        Assert.Equal(IdentifierClassification.DeferredModuleReference, deferredVisibleTotal.Classification);
        Assert.Null(deferredVisibleTotal.Declaration);
        Assert.DoesNotContain(model.GetVisibleSymbolsAt(new SourcePosition(4, 3)), symbol => symbol.Name == "Fee");

        AssertNoSites(model, "Fee");
        Assert.Equal(2, model.FindDeclarations("F").Count);
        AssertIdentifierSitesSliceToTheirSpelling(model, source);
        AssertPositionalQueriesReturnOnlyDocumentSites(model, source);

        var evaluationFetches = new List<string>();
        Assert.Equal("5", Evaluate(source, TrackingDownloader(remoteFiles, evaluationFetches)));
        Assert.Equal(["https://katlang.org/lib2.kat"], evaluationFetches);
    }

    [Fact]
    public void ScopeVisibility_DeconstructionSyntheticsNeverSurface()
    {
        var model = BuildModel("x, *y = (1, 2, 3)\nx");

        var root = model.FindScopeAt(new SourcePosition(2, 1));
        Assert.Single(root.Symbols, symbol => symbol.Name == "x");
        Assert.Single(root.Symbols, symbol => symbol.Name == "y");
        Assert.DoesNotContain(root.Symbols, symbol => symbol.Name.StartsWith('$'));
    }

    [Fact]
    public void PreludeCatalog_CoversPreludeWithSignatures()
    {
        var names = PreludeCatalog.Symbols.Select(static symbol => symbol.Name).ToList();

        // Every BuiltinId spelling plus load and Math, no duplicates.
        foreach (var builtin in Enum.GetValues<BuiltinId>())
            Assert.Contains(builtin.ToString(), names);
        Assert.Contains("load", names);
        Assert.Contains("Math", names);
        Assert.Equal(names.Count, names.Distinct(StringComparer.Ordinal).Count());

        var count = Assert.Single(PreludeCatalog.Symbols, symbol => symbol.Name == "count");
        Assert.Equal("count(collection)", count.Property!.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Equal("collection.count", count.Property!.GetDisplaySignature(PropertyCallStyle.Dot));
        Assert.NotNull(count.Property!.FindSignature(PropertyCallStyle.Dot));

        // Every runtime callable follows the same receiver-injection rule.
        var ifSymbol = Assert.Single(PreludeCatalog.Symbols, symbol => symbol.Name == "if");
        Assert.Equal(
            "condition.if(whenTrue, whenFalse)",
            ifSymbol.Property!.FindSignature(PropertyCallStyle.Dot)!.DisplayText);

        var atoms = Assert.Single(PreludeCatalog.Symbols, symbol => symbol.Name == "atoms");
        Assert.Equal("value.atoms", atoms.Property!.FindSignature(PropertyCallStyle.Dot)!.DisplayText);

        var range = Assert.Single(PreludeCatalog.Symbols, symbol => symbol.Name == "range");
        Assert.Equal("start.range(stop)", range.Property!.FindSignature(PropertyCallStyle.Dot)!.DisplayText);

        // META-S3-3: the loops' ONE registry signature declares a genuine META step, displayed and
        // flagged exactly like a user META parameter; the dot surface omits the receiver as usual.
        var whileSymbol = Assert.Single(PreludeCatalog.Symbols, symbol => symbol.Name == "while");
        Assert.Equal("while(meta step)", whileSymbol.Property!.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Equal("step.while", whileSymbol.Property!.GetDisplaySignature(PropertyCallStyle.Dot));
        var whileStep = Assert.Single(whileSymbol.Property.GetParameters(PropertyCallStyle.Plain));
        Assert.True(whileStep.IsMeta);
        Assert.Equal("meta step", whileStep.DisplayName);
        Assert.Empty(whileSymbol.Property.GetParameters(PropertyCallStyle.Dot));

        var repeat = Assert.Single(PreludeCatalog.Symbols, symbol => symbol.Name == "repeat");
        Assert.Equal("repeat(meta step, count)", repeat.Property!.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Equal("step.repeat(count)", repeat.Property!.GetDisplaySignature(PropertyCallStyle.Dot));
        Assert.Equal([true, false], repeat.Property.GetParameters(PropertyCallStyle.Plain).Select(static parameter => parameter.IsMeta));
        Assert.False(Assert.Single(repeat.Property.GetParameters(PropertyCallStyle.Dot)).IsMeta);

        // `load` is front-end sugar, not a runtime lexical callable. It must
        // never be offered as the fallback in `receiver.load(...)`.
        var load = Assert.Single(PreludeCatalog.Symbols, symbol => symbol.Name == "load");
        Assert.False(load.Property!.SupportsLexicalDotCall);
        Assert.Null(load.Property.FindSignature(PropertyCallStyle.Dot));

        var math = Assert.Single(PreludeCatalog.Symbols, symbol => symbol.Name == "Math");
        Assert.NotEmpty(math.Members);
        var sqrt = Assert.Single(math.Members, member => member.Name == "Sqrt");
        Assert.Equal("Sqrt(x)", sqrt.Property!.GetDisplaySignature(PropertyCallStyle.Plain));
        Assert.Single(math.Members, member => member.Name == "Pi");
    }

    [Fact]
    public void Build_DotFallbackConsumesFirstParameterForUserAndConditionalCallables()
    {
        var ordinary = BuildModel(
            "Transform(value, suffix) = value\nF(x) = x.Transform('!')");
        var ordinaryFallback = PropertyAt(ordinary, 2, 12);
        Assert.Equal(PropertyCallStyle.Dot, ordinaryFallback.PreferredCallStyle);
        Assert.Equal("value.Transform(suffix)", ordinaryFallback.DisplaySignature);
        Assert.Equal(["suffix"], ordinaryFallback.Parameters.Select(static parameter => parameter.Name).ToList());

        var conditional = BuildModel(
            "Choose(0, x) = x\nChoose(n, x) = n\nF(value) = value.Choose(1)");
        var conditionalFallback = PropertyAt(conditional, 3, 18);
        Assert.Equal(PropertyShape.Conditional, conditionalFallback.Shape);
        Assert.True(conditionalFallback.SupportsLexicalDotCall);
        Assert.Equal(PropertyCallStyle.Dot, conditionalFallback.PreferredCallStyle);
        Assert.Equal("argument1.Choose(x)", conditionalFallback.DisplaySignature);
        Assert.Equal(["x"], conditionalFallback.Parameters.Select(static parameter => parameter.Name).ToList());

        var zero = SingleProperty(BuildModel("Zero = 1\nZero"), "Zero");
        Assert.False(zero.SupportsLexicalDotCall);
        Assert.Null(zero.FindSignature(PropertyCallStyle.Dot));
    }

    [Fact]
    public void Build_StructuralMemberKeepsPlainSignatureWhileFallbackUsesDotSignature()
    {
        var model = BuildModel(
            "M = { public Transform(value, suffix) = value }\nM.Transform\nTransform(value, suffix) = value\nF(x) = x.Transform('!')");

        var structural = PropertyAt(model, 2, 3);
        Assert.Equal(PropertyCallStyle.Plain, structural.PreferredCallStyle);
        Assert.Equal("Transform(value, suffix)", structural.DisplaySignature);

        var fallback = PropertyAt(model, 4, 12);
        Assert.Equal(PropertyCallStyle.Dot, fallback.PreferredCallStyle);
        Assert.Equal("value.Transform(suffix)", fallback.DisplaySignature);
    }

    [Fact]
    public void FindScopeAt_EqualHullsUseLexicalDepthNotCollectionOrder()
    {
        var span = new SourceSpan(1, 1, 1, 6);
        var outer = new ScopeVisibility(
            span,
            [new VisibleSymbol("Outer", IdentifierClassification.PropertyReference, null, null)],
            NestingDepth: 1);
        var inner = new ScopeVisibility(
            span,
            [new VisibleSymbol("Inner", IdentifierClassification.PropertyReference, null, null)],
            NestingDepth: 2);
        var root = SourceProvenance.ParseValid("1").Root;
        var model = new SemanticModel(
            root,
            [],
            [],
            [],
            [],
            new Dictionary<DeclarationOccurrence, PropertyInfo>(),
            [outer, inner, new ScopeVisibility(null, [], NestingDepth: 0)]);

        Assert.Equal("Inner", Assert.Single(model.FindScopeAt(new SourcePosition(1, 3)).Symbols).Name);
    }

    [Fact]
    public void PublicSemanticDtosSnapshotInputCollections()
    {
        var parameterInputs = new List<PropertyParameterInfo>
        {
            new("value", PropertyParameterKind.Explicit, null),
        };
        var signatureInputs = new List<PropertySignatureInfo>
        {
            new(PropertyCallStyle.Plain, "F(value)", parameterInputs),
        };
        var property = new PropertyInfo(
            "F",
            null,
            PropertyShape.Ordinary,
            false,
            PropertyExposure.Exported,
            parameterInputs,
            [])
        {
            Signatures = signatureInputs,
        };
        var memberInputs = new List<VisibleSymbol>
        {
            new("M", IdentifierClassification.PropertyReference, null, null),
        };
        var symbol = new VisibleSymbol(
            "F",
            IdentifierClassification.PropertyReference,
            null,
            property,
            memberInputs);
        var symbolInputs = new List<VisibleSymbol> { symbol };
        var scope = new ScopeVisibility(null, symbolInputs);

        parameterInputs.Clear();
        signatureInputs.Clear();
        memberInputs.Clear();
        symbolInputs.Clear();

        Assert.Single(property.Parameters);
        Assert.Single(property.Signatures);
        Assert.Single(property.Signatures[0].Parameters);
        Assert.Single(symbol.Members);
        Assert.Single(scope.Symbols);
    }

    [Fact]
    public void FindPropertyByDeclaration_DoesNotCollapseEqualModuleLocalCoordinates()
    {
        var span = new SourceSpan(1, 1, 1, 2);
        var firstDeclaration = new DeclarationOccurrence("X", span, OccurrenceKind.PropertyDefinition);
        var secondDeclaration = new DeclarationOccurrence("X", span, OccurrenceKind.PropertyDefinition);
        Assert.Equal(firstDeclaration, secondDeclaration);

        var first = new PropertyInfo(
            "First",
            firstDeclaration,
            PropertyShape.Ordinary,
            false,
            PropertyExposure.Exported,
            [],
            []);
        var second = new PropertyInfo(
            "Second",
            secondDeclaration,
            PropertyShape.Ordinary,
            false,
            PropertyExposure.Exported,
            [],
            []);
        var root = SourceProvenance.ParseValid("1").Root;
        var properties = new Dictionary<DeclarationOccurrence, PropertyInfo>(ReferenceEqualityComparer.Instance)
        {
            [firstDeclaration] = first,
            [secondDeclaration] = second,
        };
        var model = new SemanticModel(root, [], [], [], [], properties, []);

        Assert.Same(first, model.FindPropertyByDeclaration(firstDeclaration));
        Assert.Same(second, model.FindPropertyByDeclaration(secondDeclaration));
        Assert.Null(model.FindPropertyByDeclaration(
            new DeclarationOccurrence("X", span, OccurrenceKind.PropertyDefinition)));
    }

    [Fact]
    public void PreludeCatalog_DotIntrinsicsAndKeywords()
    {
        // The dot-only intrinsics, name-ordered: `Algorithm` (META-S3-1), `Arguments` (CallReference S2),
        // `Invoke` (S1) and `string`.
        Assert.Equal(["Algorithm", "Arguments", "Invoke", "string"], PreludeCatalog.DotIntrinsicSymbols.Select(static symbol => symbol.Name));
        var algorithmIntrinsic = PreludeCatalog.DotIntrinsicSymbols[0];
        var algorithmSignature = Assert.Single(algorithmIntrinsic.Property!.Signatures);
        Assert.Equal(PropertyCallStyle.Dot, algorithmSignature.CallStyle);
        Assert.Equal("reference.Algorithm(arguments)", algorithmSignature.DisplayText);
        var argumentsIntrinsic = PreludeCatalog.DotIntrinsicSymbols[1];
        var argumentsSignature = Assert.Single(argumentsIntrinsic.Property!.Signatures);
        Assert.Equal(PropertyCallStyle.Dot, argumentsSignature.CallStyle);
        Assert.Equal("reference.Arguments", argumentsSignature.DisplayText);
        var invokeIntrinsic = PreludeCatalog.DotIntrinsicSymbols[2];
        var invokeSignature = Assert.Single(invokeIntrinsic.Property!.Signatures);
        Assert.Equal(PropertyCallStyle.Dot, invokeSignature.CallStyle);
        Assert.Equal("reference.Invoke()", invokeSignature.DisplayText);
        var stringIntrinsic = PreludeCatalog.DotIntrinsicSymbols[3];
        Assert.Equal("string", stringIntrinsic.Name);
        var signature = Assert.Single(stringIntrinsic.Property!.Signatures);
        Assert.Equal(PropertyCallStyle.Dot, signature.CallStyle);
        Assert.Equal("value.string", signature.DisplayText);

        Assert.Equal(
            ["div", "mod", "and", "or", "xor", "not", "public", "open", "true", "false"],
            PreludeCatalog.KeywordNames);
    }

    [Fact]
    public void DotIntrinsicCatalog_IsTheEditorsOneMissRouteTable()
    {
        // The editor declares each dot intrinsic once: the catalog names exactly the spellings whose
        // miss route the front end treats as an intrinsic, and both of the editor's miss routes — a
        // value receiver's and a known receiver's structural miss — resolve to the catalog entry's
        // own PropertyInfo.
        foreach (var intrinsic in PreludeCatalog.DotIntrinsicSymbols)
            Assert.True(new Expr.DotCall(new Expr.Resolve("x"), intrinsic.Name).UsesDotMissIntrinsic(), intrinsic.Name);
        foreach (var nearMiss in new[] { "String", "Strings", "invoke", "Invokes", "arguments", "Argument", "algorithm", "Algorithms" })
            Assert.False(new Expr.DotCall(new Expr.Resolve("x"), nearMiss).UsesDotMissIntrinsic(), nearMiss);

        var model = BuildModel(
            """
            String(v) = v
            invoke(v) = v
            Box = { other = 1 }
            5.Algorithm, 5.Arguments, 5.Invoke(), 5.string
            Box.Algorithm, Box.Arguments, Box.Invoke(), Box.string
            5.String, Box.invoke
            """);
        List<IdentifierResolution> MemberSites(int line) => model.IdentifierResolutions
            .Where(resolution => resolution.Occurrence.Span.Start.Line == line && resolution.Occurrence.Name != "Box")
            .OrderBy(static resolution => resolution.Occurrence.Span.Start.Column)
            .ToList();

        foreach (var line in new[] { 4, 5 })
        {
            var sites = MemberSites(line);
            Assert.Equal(PreludeCatalog.DotIntrinsicSymbols.Select(static symbol => symbol.Name), sites.Select(static site => site.Occurrence.Name));
            for (var index = 0; index < sites.Count; index++)
            {
                Assert.Equal(IdentifierClassification.Builtin, sites[index].Classification);
                Assert.Null(sites[index].ResolvedDeclaration);
                Assert.Same(PreludeCatalog.DotIntrinsicSymbols[index].Property, sites[index].ResolvedProperty);
            }
        }

        // A near-miss spelling is an ordinary member: its miss takes the extension call to the declared function.
        var nearMisses = MemberSites(6);
        Assert.Equal(["String", "invoke"], nearMisses.Select(static site => site.Occurrence.Name));
        Assert.Equal([1, 2], nearMisses.Select(static site => site.ResolvedDeclaration!.Span.Start.Line));
        Assert.All(nearMisses, static site => Assert.NotEqual(IdentifierClassification.Builtin, site.Classification));
    }

    [Fact]
    public void GetVisibleSymbolsAt_NamesAreUnique()
    {
        var model = BuildModel(
            """
            sum = 5
            F(a) = {
              count = a
              count + 1
            }
            F(2)
            """);

        foreach (var (line, column) in new[] { (1, 1), (4, 5), (6, 1) })
        {
            var names = model.GetVisibleSymbolsAt(new SourcePosition(line, column)).Select(static symbol => symbol.Name).ToList();
            Assert.Equal(names.Count, names.Distinct(StringComparer.Ordinal).Count());
        }
    }
}

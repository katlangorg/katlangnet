using KatLang.Semantics;

namespace KatLang.Tests;

/// <summary>
/// Compares what two parses elaborated, for sources whose identifiers share their coordinates: a source with a marker
/// and its twin with the marker blanked. The two parses have no object in common, so declarations are compared BY
/// CORRESPONDENCE. The walk pairs the two trees node by node and relates the written declarations of the algorithms it
/// pairs, one to one; what a node selects must then lie at the corresponding declaration.
/// <para>Compared exactly: the encoded program (<see cref="LeanAstEncoder"/>: names, operators, signatures in order,
/// calls with their arguments, alias kinds), each node's kind and source span, each member's published facts with the
/// owner of every requirement, and each alias's kind, target, target signature and structure.
/// <see cref="AssertSameEditorView"/> adds the editor's reading: every occurrence, its classification and the
/// declaration it selects.</para>
/// Nothing here evaluates a tree, so a rejected program's recovery tree may be compared.
/// </summary>
internal static class ElaboratedTreeCorrespondence
{
    /// <param name="expected">The twin's elaborated root.</param>
    /// <param name="actual">The marked source's elaborated root.</param>
    /// <param name="marker">
    /// Where the marked source holds the marker. The written extent of a compound expression covers a marker at its edge,
    /// and the twin's blank lies outside it, so such an extent is compared without the marker. A name's span never holds one.
    /// </param>
    internal static void AssertSame(Algorithm.User expected, Algorithm.User actual, SourcePosition marker)
    {
        // Text for this comparison alone, so the provisional body of a clause that loads a module is compared like any other.
        Assert.Equal(LeanAstEncoder.EncodeProgram(expected, LeanEncodingDomain.SyntaxOnly), LeanAstEncoder.EncodeProgram(actual, LeanEncodingDomain.SyntaxOnly));

        var declarations = new DeclarationPairs();
        var aliases = new List<(string Path, Algorithm.Alias Expected, Algorithm.Alias Actual)>();
        var counterparts = new Dictionary<object, object>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<(string Path, object Expected, object Actual)>();
        pending.Push(("root", expected, actual));
        while (pending.TryPop(out var pair))
        {
            var (path, left, right) = pair;
            if (!counterparts.TryAdd(left, right))
            {
                // A shared node is shared in both trees.
                Assert.True(ReferenceEquals(counterparts[left], right), $"{path}: the trees share different nodes");
                continue;
            }

            Assert.True(left.GetType() == right.GetType(), $"{path}: {left.GetType().Name} corresponds to {right.GetType().Name}");
            if (left is Expr leftExpression)
            {
                var (leftSites, rightSites) = (Sites(leftExpression, leftExpression.Span), Sites((Expr)right, ExtentWithoutMarker((Expr)right, marker)));
                Assert.True(leftSites == rightSites, $"{path}: {leftSites} corresponds to {rightSites}");
            }

            if (left is Algorithm leftBody)
            {
                var rightBody = (Algorithm)right;
                declarations.Relate(path, leftBody, rightBody);
                Assert.Equal(leftBody.Properties.Select(Facts), rightBody.Properties.Select(Facts));
                if (leftBody is Algorithm.Alias alias)
                    aliases.Add((path, alias, (Algorithm.Alias)rightBody));
            }

            for (var index = 0; ; index++)
            {
                var more = AstStructuralPreflight.TryGetChild(left, index, out var leftChild);
                Assert.True(more == AstStructuralPreflight.TryGetChild(right, index, out var rightChild), $"{path}: different numbers of children");
                if (!more)
                    break;
                pending.Push(($"{path}/{index}", leftChild, rightChild));
            }
        }

        // Selections last: a target may be declared later than the alias that names it.
        foreach (var (path, left, right) in aliases)
        {
            Assert.Equal((left.IsReference, left.HasRuntimeTarget), (right.IsReference, right.HasRuntimeTarget));
            declarations.AssertCorrespond($"{path}: target", left.ResolvedTarget?.Algorithm, right.ResolvedTarget?.Algorithm);
            Assert.Equal(Signature(left), Signature(right));
            declarations.AssertCorrespond($"{path}: structure", left.ResolvedStructure, right.ResolvedStructure);
        }
    }

    /// <summary>The editor reads both parses alike: the same occurrences, each classified alike and resolved to the same declaration.</summary>
    internal static void AssertSameEditorView(ParseResult expected, ParseResult actual)
    {
        var (left, right) = (View(expected), View(actual));
        Assert.NotEmpty(left);
        Assert.Equal(left, right);

        static List<string> View(ParseResult parsed)
        {
            var model = SemanticModelBuilder.Build(parsed);
            return [.. model.IdentifierOccurrences.Select(occurrence =>
            {
                var resolution = model.FindResolutionAt(occurrence.Span.Start);
                return $"{occurrence.Name} {occurrence.Kind} {occurrence.Span}: {resolution?.Classification}"
                    + $" -> {resolution?.ResolvedDeclaration?.Span} {resolution?.ResolvedProperty?.DisplaySignature}";
            })];
        }
    }

    private static string Sites(Expr expression, SourceSpan? extent)
        => $"{expression.GetType().Name} {extent}" + (expression is Expr.DotCall edge ? $" member {edge.MemberSpan}" : "");

    private static SourceSpan? ExtentWithoutMarker(Expr expression, SourcePosition marker)
    {
        if (expression is Expr.Resolve or Expr.Param || expression.Span is not { } extent)
            return expression.Span;
        var (start, end) = (extent.Start, extent.End);
        return new SourceSpan(
            start.Line, start == marker ? start.Column + 1 : start.Column,
            end.Line, end.Line == marker.Line && end.Column == marker.Column + 1 ? end.Column - 1 : end.Column);
    }

    private static string Facts(Property property)
        => $"{property.Name} public={property.IsPublic} {property.Exposure} at {string.Join(',', property.DeclarationSpans)}"
            + $" requires {string.Join(',', property.RequiredAncestorParameters)}"
            + $" of owners {string.Join(',', (property.CaptureRequirements ?? []).Select(static requirement => $"{requirement.Name}@{requirement.OwnerDepth}"))}";

    private static string? Signature(Algorithm.Alias alias)
        => alias.ResolvedTarget is not { Signature: var lifting } ? null
            : lifting.Signature is { } signature ? string.Join(", ", signature.ParameterPatterns.Select(static pattern => pattern.DisplayName))
            : $"unnameable at {lifting.Unnameable?.Position}";

    /// <summary>The written declarations of the two trees, related one to one.</summary>
    private sealed class DeclarationPairs
    {
        private readonly Dictionary<object, object> _forward = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<object, object> _backward = new(ReferenceEqualityComparer.Instance);

        internal void Relate(string path, Algorithm expected, Algorithm actual)
        {
            var (left, right) = (expected.Declaration?.Written, actual.Declaration?.Written);
            Assert.True(left is null == right is null, $"{path}: only one of the bodies is a written declaration");
            if (left is null || right is null)
                return;
            _forward.TryAdd(left, right);
            _backward.TryAdd(right, left);
            Assert.True(ReferenceEquals(_forward[left], right) && ReferenceEquals(_backward[right], left), $"{path}: not the corresponding declaration");
        }

        internal void AssertCorrespond(string selection, Algorithm? expected, Algorithm? actual)
        {
            if (expected is null || actual is null)
                Assert.True(expected is null && actual is null, $"{selection}: selected in only one of the trees");
            else if (expected is Algorithm.Builtin builtin)
                Assert.Equal(builtin.Id, Assert.IsType<Algorithm.Builtin>(actual).Id);
            else
                Assert.True(
                    expected.Declaration is { Written: var left } && actual.Declaration is { Written: var right }
                        && _forward.TryGetValue(left, out var counterpart) && ReferenceEquals(counterpart, right),
                    $"{selection}: not the corresponding declaration");
        }
    }
}

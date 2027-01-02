using System.Numerics;
using System.Runtime.InteropServices;

namespace KatLang;

/// <summary>
/// Immutable written-occurrence DAG. Flow guards are graph edges, never copied root-to-node histories. Incoming
/// activation is OR; an edge into a lexical fallback is additionally guarded by that written dot's selection.
/// </summary>
internal sealed class StaticInputGraph
{
    internal sealed record Link(Expr Node, Expr.DotCall? Guard = null);

    /// <summary>
    /// One written occurrence. Its edge lists are created by the first edge (implementation only): a leaf has no
    /// children and a row root no parents, so a constant row's one node, and every leaf, holds no empty list object
    /// while its body is resolved. The edges are read as read-only spans, by index, never through a boxed enumerator.
    /// </summary>
    internal sealed class Node(Expr expression)
    {
        private List<Link>? _children;
        private List<Link>? _parents;
        internal Expr Expression { get; } = expression;
        internal ReadOnlySpan<Link> Children => CollectionsMarshal.AsSpan(_children);
        internal ReadOnlySpan<Link> Parents => CollectionsMarshal.AsSpan(_parents);
        internal int Roots;

        internal void AddChild(Link child) => (_children ??= []).Add(child);

        internal void AddParent(Link parent) => (_parents ??= []).Add(parent);
    }
    internal Dictionary<Expr, Node> Nodes { get; } = new(ReferenceEqualityComparer.Instance);
    // One graph exists per body whose inputs are asked for, and most bodies (every constant row) read no name: the use
    // index is created by the first written name, and a graph without one shares this empty index. Never mutated.
    private static readonly Dictionary<string, List<Expr>> NoUses = new(StringComparer.Ordinal);
    private readonly Dictionary<string, List<Expr>>? _uses;
    private readonly List<string>? _names;
    internal IReadOnlyDictionary<string, List<Expr>> Uses => _uses ?? NoUses;
    internal IReadOnlyList<string> Names => _names ?? (IReadOnlyList<string>)[];
    internal IReadOnlyList<Expr> Rows { get; }
    internal List<Node> Topological { get; } = [];
    internal long RetainedStorageUnits { get; private set; }

    internal StaticInputGraph(IReadOnlyList<Expr> rows, StaticQueryResourceBudget? resourceBudget = null, CancellationToken cancellationToken = default)
    {
        Rows = rows;
        using var storage = resourceBudget?.Temporary();
        storage?.Add(2L * rows.Count, cancellationToken);
        var pending = new Stack<Expr>(rows.Reverse());
        while (pending.TryPop(out var expression))
        {
            cancellationToken.ThrowIfCancellationRequested();
            if (Nodes.ContainsKey(expression)) continue;
            resourceBudget?.Metadata(6, cancellationToken: cancellationToken);
            RetainedStorageUnits += 6;
            var node = new Node(expression);
            Nodes.Add(expression, node);
            if (expression is Expr.Resolve { Name.Length: > 0 } resolve)
            {
                _uses ??= new(StringComparer.Ordinal);
                if (!_uses.TryGetValue(resolve.Name, out var uses)) { _uses.Add(resolve.Name, uses = []); (_names ??= []).Add(resolve.Name); }
                uses.Add(expression);
            }
            foreach (var child in Children(expression))
            {
                cancellationToken.ThrowIfCancellationRequested();
                resourceBudget?.Metadata(2, cancellationToken: cancellationToken);
                RetainedStorageUnits += 2;
                node.AddChild(child);
            }
            var children = node.Children;
            for (var i = children.Length - 1; i >= 0; i--) pending.Push(children[i].Node);
        }
        foreach (var row in rows) Nodes[row].Roots++;
        foreach (var node in Nodes.Values)
            foreach (var child in node.Children)
            {
                cancellationToken.ThrowIfCancellationRequested();
                resourceBudget?.Metadata(2, cancellationToken: cancellationToken);
                RetainedStorageUnits += 2;
                Nodes[child.Node].AddParent(new(node.Expression, child.Guard));
            }
        storage?.Add(3L * Nodes.Count, cancellationToken);
        var counts = new Dictionary<Node, int>();
        var ready = new Queue<Node>();
        foreach (var node in Nodes.Values)
        {
            cancellationToken.ThrowIfCancellationRequested();
            counts.Add(node, node.Parents.Length);
            if (node.Parents.Length == 0) ready.Enqueue(node);
        }
        while (ready.TryDequeue(out var node))
        {
            cancellationToken.ThrowIfCancellationRequested();
            Topological.Add(node);
            foreach (var child in node.Children)
            {
                cancellationToken.ThrowIfCancellationRequested();
                if (--counts[Nodes[child.Node]] == 0) ready.Enqueue(Nodes[child.Node]);
            }
        }
        if (Topological.Count != Nodes.Count) throw new InvalidOperationException("Static inputs require a preflighted acyclic syntax graph.");
    }

    private static IEnumerable<Link> Children(Expr expression)
    {
        switch (expression)
        {
            case Expr.DotCall edge:
                yield return new(edge.Target);
                yield return new(edge.EffectiveLexicalFallback, edge);
                if (edge.Args is { } dotArguments) foreach (var argument in dotArguments) yield return new(argument);
                break;
            case Expr.Call(var callee, var arguments):
                yield return new(callee);
                foreach (var argument in arguments) yield return new(argument);
                break;
            case Expr.Binary(_, var left, var right):
                yield return new(left); yield return new(right); break;
            case Expr.Unary(_, var operand): yield return new(operand); break;
            case Expr.SequenceSpread(var operand): yield return new(operand); break;
            case Expr.Grace(var operand, _): yield return new(operand); break;
            case Expr.Comparison(var first, var links):
                yield return new(first); foreach (var link in links) yield return new(link.Operand); break;
            case Expr.Index(var target, var selectors):
                yield return new(target); foreach (var selector in selectors) yield return new(selector); break;
            case Expr.ListLiteral(var items): foreach (var item in items) yield return new(item); break;
            case Expr.Capture(var items): foreach (var item in items) yield return new(item); break;
            case Expr.Resolve or Expr.AlgorithmExpr or Expr.Num or Expr.Param or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence or Expr.NativeCall:
                break;
            default: throw new InvalidOperationException($"Unhandled static input expression: {expression.GetType().Name}");
        }
    }
}

internal sealed partial class StaticStructureQueries
{
    private static StaticFact And(StaticFact a, StaticFact b)
        => a.Kind == StaticFactKind.No || b.Kind == StaticFactKind.No ? StaticFact.No
            : a.Kind == StaticFactKind.Yes && b.Kind == StaticFactKind.Yes ? StaticFact.Yes : StaticFact.Unknown;
    private static StaticFact Or(StaticFact a, StaticFact b)
        => a.Kind == StaticFactKind.Yes || b.Kind == StaticFactKind.Yes ? StaticFact.Yes
            : a.Kind == StaticFactKind.No && b.Kind == StaticFactKind.No ? StaticFact.No : StaticFact.Unknown;
    private StaticFact FallbackUse(StaticScopeKey scope, Expr.DotCall edge, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (edge.UsesDotMissIntrinsic()) return StaticFact.No;
        var selection = reader.Read(StaticQueryKey.MissSelection(scope, edge));
        return selection.IsUnknown
            ? reader.Read(Project(StaticQueryKind.MissSelection, scope, StaticQueryProjection.FallbackParticipation, node: edge))
            : selection.Kind == StaticFactKind.Never ? StaticFact.No : StaticFact.Yes;
    }
    private StaticFact Activation(BodyContext context, Expr expression, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        var node = context.Syntax.Nodes[expression];
        return node.Roots != 0 ? StaticFact.Yes : reader.Read(StaticQueryKey.Project(StaticQueryKind.IsInput, context.Key,
            StaticQueryProjection.ActivationRange, node: expression, length: node.Parents.Length));
    }
    private StaticFact ActivationRange(BodyContext context, StaticQueryKey key, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (key.Length == 0) return StaticFact.No;
        if (key.Length == 1)
        {
            var link = context.Syntax.Nodes[key.Node!].Parents[key.Offset];
            var active = reader.Read(Project(StaticQueryKind.IsInput, context.Key, StaticQueryProjection.InputUse, node: link.Node));
            return link.Guard is { } edge ? And(active, FallbackUse(context.Key, edge, reader)) : active;
        }
        var half = key.Length / 2;
        return Or(reader.Read(StaticQueryKey.Project(key.Kind, key.Scope, key.Projection, node: key.Node, offset: key.Offset, length: half)),
            reader.Read(StaticQueryKey.Project(key.Kind, key.Scope, key.Projection, node: key.Node, offset: key.Offset + half, length: key.Length - half)));
    }
    private StaticFact InputRange(BodyContext context, StaticQueryKey key, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (key.Length == 0) return key.Name is null ? StaticFact.No : StaticFact.Yes;
        if (key.Length > 1)
        {
            var half = key.Length / 2;
            var a = reader.Read(StaticQueryKey.Project(key.Kind, key.Scope, key.Projection, key.Name, offset: key.Offset, length: half));
            var b = reader.Read(StaticQueryKey.Project(key.Kind, key.Scope, key.Projection, key.Name, offset: key.Offset + half, length: key.Length - half));
            return key.Name is null ? Or(a, b) : And(a, b);
        }
        var input = reader.Read(StaticQueryKey.IsInput(context.Key, context.Syntax.Names[key.Offset]));
        return key.Name == "none" ? input.IsUnknown ? input : input.Kind == StaticFactKind.Yes ? StaticFact.No : StaticFact.Yes
            : input.IsUnknown ? input : StaticFact.Yes;
    }
    private static StaticQueryKey NoInputsKey(BodyContext context)
        => StaticQueryKey.Project(StaticQueryKind.IsInput, context.Key, StaticQueryProjection.InputRange,
            "none", length: context.Syntax.Names.Count);

    private StaticFact NoInputs(BodyContext context, StaticQueryReader<StaticQueryKey, StaticFact> reader)
        => reader.Read(NoInputsKey(context));

    private StaticFact InputUses(BodyContext context, StaticQueryKey key, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (key.Length == 0) return StaticFact.No;
        if (key.Length == 1)
            return reader.Read(Project(StaticQueryKind.IsInput, context.Key, StaticQueryProjection.InputUse, node: context.Syntax.Uses[key.Name!][key.Offset]));
        var half = key.Length / 2;
        return Or(reader.Read(StaticQueryKey.Project(key.Kind, key.Scope, key.Projection, key.Name, offset: key.Offset, length: half)),
            reader.Read(StaticQueryKey.Project(key.Kind, key.Scope, key.Projection, key.Name, offset: key.Offset + half, length: key.Length - half)));
    }

    private StaticFact IsInput(BodyContext context, string name, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        var result = Candidate(context, name, reader);
        if (result.Kind == StaticFactKind.No || ReferenceEquals(context.Key, Root) || MemberPathRow(context) is not { } row)
            return result;
        // OD-B: a lone member path through an enclosing parameter or a transparent runtime reference infers no member names.
        var head = MemberPathHead(row);
        if (head is Expr.Param) return StaticFact.No;
        if (head is not (Expr.Resolve or Expr.AlgorithmExpr)) return result;
        // Any other head is decided once for the whole body, the name's one further dependency. It is read while the name's
        // own candidacy is still open too: an enclosing candidate may wait on this body, and a decided exemption breaks that.
        var reference = reader.Read(StaticQueryKey.Project(StaticQueryKind.IsInput, context.Key, StaticQueryProjection.RuntimeMemberReference));
        return reference.IsUnknown ? reference : reference.Kind == StaticFactKind.Yes ? StaticFact.No : result;
    }

    /// <summary>
    /// Whether the body would infer <paramref name="name"/> before OD-B applies: nothing binds the name for the body and
    /// one of its uses participates.
    /// </summary>
    private StaticFact Candidate(BodyContext context, string name, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (!context.Infers || context.WrittenParameters.Contains(name) || context.Members.Declared(name) is not null
            || !context.Syntax.Uses.TryGetValue(name, out var uses)) return StaticFact.No;
        var available = reader.Read(Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.InferenceBinding, name));
        var unbound = available.IsUnknown ? available : available.Kind == StaticFactKind.Missing ? StaticFact.Yes : StaticFact.No;
        if (unbound.Kind == StaticFactKind.No) return unbound;
        var participation = reader.Read(StaticQueryKey.Project(StaticQueryKind.IsInput, context.Key, StaticQueryProjection.InputUses,
            name, length: uses.Count));
        return And(unbound, participation);
    }

    /// <summary>OD-B's shape: a parameterless body whose one written row is an argumentless member path.</summary>
    private static Expr.DotCall? MemberPathRow(BodyContext context)
        => context.Body is Algorithm.User { ParameterPatterns.Count: 0, Output.Count: 1 } body && context.Syntax.Rows.Count == 1
            && body.Output[0] is Expr.DotCall { Args: null } row ? row : null;

    private static Expr MemberPathHead(Expr.DotCall row)
    {
        var head = StepReceiver(row);
        while (head is Expr.DotCall { Args: null } edge) head = StepReceiver(edge);
        return head;
    }

    /// <summary>
    /// OD-B for a body of <see cref="MemberPathRow"/>'s shape: Yes when it is a runtime member reference. This is decided
    /// from pre-existing ownership, never from the body's own candidate inference. The head's inference binding already
    /// leaves that inference out. Q3's receiver does not: it may wait on the body's own candidates, or be runtime only
    /// through one of them (`P = { N = { open X ⏎ public S = h ⏎ 0 } ⏎ N.S.h }`, where `S = h` reads P's candidate `h`).
    /// So while the body has a candidate, a receiver that is runtime or undecided defers to the <c>NonRuntimeReceiver</c>
    /// certificate, which closes the receiver graph without this body's inputs. Without one, nothing the body infers can
    /// make the receiver runtime, and the receiver decides.
    /// </summary>
    private StaticFact RuntimeMemberReference(BodyContext context, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        var row = MemberPathRow(context) ?? throw new InvalidOperationException("OD-B is asked only of a lone member path.");
        var head = MemberPathHead(row);
        if (head is Expr.Param) return StaticFact.Yes;
        if (head is Expr.Resolve resolve)
        {
            var binding = reader.Read(Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.InferenceBinding, resolve.Name));
            if (binding.HasUnknownSelection) return StaticFact.Unknown;
            if (binding.Kind == StaticFactKind.Parameter) return StaticFact.Yes;
            if (binding.Kind != StaticFactKind.Declaration) return StaticFact.No;
        }
        else if (head is not Expr.AlgorithmExpr) return StaticFact.No;

        // Ask the same receiver question as member selection. It stops at a carrier's own
        // structure and follows a transparent alias even when its callee comes from a call reference.
        var receiver = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.Receiver, node: row.Target));
        if (!receiver.IsUnknown && receiver.Kind != StaticFactKind.Runtime) return StaticFact.No;
        var verdict = receiver.IsUnknown ? StaticFact.Unknown : StaticFact.Yes;
        if (!HasCandidate(context, reader)) return verdict;
        // Candidacy only grows, so the certificate, once asked, stays asked: its sticky Yes keeps this answer No when an
        // input admitted on that proof makes the receiver runtime. Asked first of a runtime receiver, it never answers Yes.
        var preexisting = reader.Read(Project(StaticQueryKind.TargetWalk, context.Key, StaticQueryProjection.NonRuntimeReceiver, node: row.Target));
        return preexisting.Kind == StaticFactKind.Yes ? StaticFact.No : verdict;
    }

    private bool HasCandidate(BodyContext context, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        foreach (var name in context.Syntax.Names)
            if (Candidate(context, name, reader).Kind == StaticFactKind.Yes) return true;
        return false;
    }

    // The row OD-D can follow, including a carrier's, under the same eligibility and marker rules as Q3.
    internal Expr? ReferenceRowOf(StaticScopeKey scope) => WrittenReferenceRow(ContextOf(scope));

    /// <summary>Whether the rows <paramref name="scope"/> infers its list from write <paramref name="name"/> at all (<see cref="WrittenUses"/>).</summary>
    internal bool WritesUse(StaticScopeKey scope, string name) => ContextOf(scope) is { Infers: true } context && context.Syntax.Uses.ContainsKey(name);

    /// <summary>
    /// How the rows <paramref name="scope"/> infers its list from use <paramref name="name"/>: whether an occurrence reads it
    /// whatever the dot edges select, and the edges that fall back to it. Nothing for a body that infers no list. This is
    /// the text of the body's one occurrence graph, never a query: it says nothing about which route an edge takes.
    /// </summary>
    internal (bool Direct, IReadOnlyList<Expr.DotCall> Fallbacks) WrittenUses(StaticScopeKey scope, string name)
    {
        var context = ContextOf(scope);
        if (!context.Infers || !context.Syntax.Uses.TryGetValue(name, out var uses)) return (false, []);
        var direct = false;
        var fallbacks = new List<Expr.DotCall>();
        var pending = new Stack<Expr>(uses);
        while (pending.TryPop(out var use))
        {
            _cancellationToken.ThrowIfCancellationRequested();
            var node = context.Syntax.Nodes[use];
            direct |= node.Roots != 0;
            foreach (var link in node.Parents)
            {
                if (link.Guard is { } edge)
                {
                    if (!edge.UsesDotMissIntrinsic()) fallbacks.Add(edge);
                }
                else if (link.Node is Expr.Grace) pending.Push(link.Node); // `A.~foo` marks the fallback itself
                else direct = true;
            }
        }
        return (direct, fallbacks);
    }

    private StaticFact Inputs(BodyContext context, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        if (!context.Infers) return new(StaticFactKind.Inputs, Data: Array.Empty<string>());
        var syntax = context.Syntax;
        var decided = reader.Read(StaticQueryKey.Project(StaticQueryKind.IsInput, context.Key, StaticQueryProjection.InputRange,
            "decided", length: syntax.Names.Count));
        if (decided.IsUnknown) return decided;
        using var storage = Resources.Temporary();
        storage.Add(6L * syntax.Nodes.Count + 4L * syntax.Names.Count + syntax.Rows.Count, _cancellationToken);
        var inferred = new HashSet<string>(StringComparer.Ordinal);
        var names = syntax.Names;
        for (var index = 0; index < names.Count; index++)
            if (reader.Read(StaticQueryKey.IsInput(context.Key, names[index])).Kind == StaticFactKind.Yes) inferred.Add(names[index]);
        if (inferred.Count == 0) return new(StaticFactKind.Inputs, Data: Array.Empty<string>());
        if (OccurrenceOrder(context, inferred, reader, out var blocked) is not { } order) return blocked!;
        var weights = new Dictionary<string, BigInteger>(StringComparer.Ordinal);
        var multiplicity = new Dictionary<Expr, BigInteger>(ReferenceEqualityComparer.Instance);
        foreach (var row in syntax.Rows) multiplicity[row] = multiplicity.GetValueOrDefault(row) + 1;
        foreach (var node in syntax.Topological)
        {
            Resources.Metadata(0, cancellationToken: _cancellationToken);
            multiplicity.Remove(node.Expression, out var count);
            if (count.IsZero) continue;
            if (node.Expression is Expr.Grace(var operand, var weight) && operand.UnwrapGraceOperand() is Expr.Resolve(var name) && inferred.Contains(name))
                weights[name] = weights.GetValueOrDefault(name) + weight * count;
            foreach (var child in node.Children)
            {
                if (child.Guard is { } edge)
                {
                    var guard = FallbackUse(context.Key, edge, reader);
                    if (guard.IsUnknown) return guard;
                    if (guard.Kind == StaticFactKind.No) continue;
                }
                multiplicity[child.Node] = multiplicity.GetValueOrDefault(child.Node) + count;
            }
        }
        GraceMovement.Apply(order, weights);
        Resources.Metadata(order.Count, cancellationToken: _cancellationToken);
        return new(StaticFactKind.Inputs, Data: order.ToArray());
    }

    /// <summary>
    /// The inferred names of a body in first-occurrence order: its rows left to right, depth first, a dot edge's receiver,
    /// then its selected fallback name, then its written arguments. A MARKED EXTENSION EDGE (declaration-level output
    /// spreading, D1: <see cref="LoweredReceiver"/>) is the call <c>F(R*, args)</c>, so its fallback name comes first, as
    /// the callee of the written call does; it is examined only where that can move a name (the fallback is an inferred
    /// name) and only in a program that admitted a marker. Null with <paramref name="blocked"/> while a fallback's
    /// selection is undecided, or while the order still depends on an undecided marked-receiver verdict.
    /// <para>BRANCH AGREEMENT. Several verdicts can be undecided at once and settle in any combination, so an order is the
    /// answer only when EVERY combination gives it; comparing "none lowered" with "all lowered" would miss the mixed
    /// ones. One walk decides that. It reads an undecided edge <c>R.F(args)</c> as written, receiver first. Lowering the
    /// edge moves no name exactly when <c>F</c> has occurred already or is the next name to occur (it is AWAITED);
    /// otherwise lowering that edge alone gives another order. An undecided edge entered while a name is awaited must
    /// await the same one, and then moves nothing either way when the outer edge puts that name first.</para>
    /// </summary>
    private List<string>? OccurrenceOrder(BodyContext context, HashSet<string> inferred, StaticQueryReader<StaticQueryKey, StaticFact> reader,
        out StaticFact? blocked)
    {
        blocked = null;
        string? awaited = null;
        bool IsAnotherThanAwaited(string name) => awaited is not null && !string.Equals(awaited, name, StringComparison.Ordinal);
        var syntax = context.Syntax;
        var order = new List<string>();
        var ordered = new HashSet<string>(StringComparer.Ordinal);
        var seen = new HashSet<Expr>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<Expr>(syntax.Rows.Reverse());
        while (pending.TryPop(out var expression))
        {
            Resources.Metadata(0, cancellationToken: _cancellationToken);
            if (!seen.Add(expression)) continue;
            if (expression is Expr.Resolve resolve && inferred.Contains(resolve.Name) && ordered.Add(resolve.Name))
            {
                if (IsAnotherThanAwaited(resolve.Name)) { blocked = StaticFact.Unknown; return null; }
                awaited = null;
                order.Add(resolve.Name);
            }
            var children = syntax.Nodes[expression].Children;
            var calleeFirst = false;
            if (AdmittedWithOutputSpreadMarkers && expression is Expr.DotCall dot
                && children[1].Node.UnwrapGraceOperand() is Expr.Resolve member && inferred.Contains(member.Name))
            {
                var verdict = LoweredReceiver(context.Key, dot, reader);
                // While a verdict is undecided the edge's fallback is used (or blocks the walk below), so the walk meets
                // the awaited name right after the receiver at the latest.
                if (verdict.IsUnknown && !ordered.Contains(member.Name))
                {
                    if (IsAnotherThanAwaited(member.Name)) { blocked = StaticFact.Unknown; return null; }
                    awaited = member.Name;
                }
                calleeFirst = verdict.Marker is not null;
            }
            for (var i = children.Length - 1; i >= 0; i--)
            {
                // The callee (the fallback, child 1) before the receiver (child 0) of a lowered edge.
                var child = children[calleeFirst && i <= 1 ? 1 - i : i];
                if (child.Guard is { } edge)
                {
                    var guard = FallbackUse(context.Key, edge, reader);
                    if (guard.IsUnknown) { blocked = guard; return null; }
                    if (guard.Kind == StaticFactKind.No) continue;
                }
                pending.Push(child.Node);
            }
        }
        return order;
    }
}

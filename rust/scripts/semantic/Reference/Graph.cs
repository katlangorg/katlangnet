// Passive records from the actual published graph. Each identity class
// gets a fresh number at its first occurrence, independent of record equality.
using KatLang;
using System.Globalization;
using System.Numerics;

sealed class Graph
{
    readonly Dictionary<object, int> declarations = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<object, int> instances = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<object, int> expressions = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<object, int> binders = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<object, int> helpers = new(ReferenceEqualityComparer.Instance);
    List<object> tape = [];

    /// The clauses of the latest reading that wait for a module and that no
    /// earlier reading met.
    internal List<DeferredModuleRegion> Waiting { get; private set; } = [];
    readonly HashSet<DeferredModuleRegion> met = new(ReferenceEqualityComparer.Instance);

    /// The bodies that joined the run. Such a body stands wherever the
    /// program holds its clause, also in a module that is imported again.
    internal Dictionary<DeferredModuleRegion, Algorithm> Joined { get; } = new(ReferenceEqualityComparer.Instance);

    static int Id(Dictionary<object, int> table, object value)
    {
        if (!table.TryGetValue(value, out var i))
            table.Add(value, i = table.Count);
        return i;
    }

    /// The numbers that the latest reading gave.
    internal int Written(Algorithm a) => declarations[a.Declaration!.Written];
    internal int Node(Expr e) => expressions[e];

    internal static int[]? At(SourceSpan? s) => s is { } span ?
        [span.Start.Line, span.Start.Column, span.End.Line, span.End.Column] : null;

    static object Number(Decimal128 value)
    {
        if (!Decimal128.IsFinite(value)) throw new InvalidDataException("A literal was not finite.");
        var magnitude = Decimal128Numerics.CoefficientOf(Decimal128.Abs(value), out var exponent);
        return new object[]{Decimal128.IsNegative(value), magnitude.ToString(CultureInfo.InvariantCulture), exponent};
    }

    void Add(params object?[] fields) => tape.Add(fields);

    internal static object Shape(ParameterPattern p) => p switch
    {
        CaptureParameterPattern(var d) => new object[]{d.Kind.ToString(), d.Name},
        SequenceValueParameterPattern(var items) => new object[]{"Sequence", items.Select(Shape)},
        ListValueParameterPattern(var items) => new object[]{"List", items.Select(Shape)},
        UnpackingParameterPattern(var items) => new object[]{"Unpack", items.Select(Shape)},
    };

    void Parameter(ParameterPattern p)
    {
        switch (p)
        {
            case CaptureParameterPattern(var d):
                Add("Bind", d.Name, d.Kind.ToString(), At(d.Span), At(d.CollectMarkerSpan),
                    d.IsRecoveryPlaceholder, At(d.OriginSpan), Id(binders, d), Id(binders, d.OriginalDeclaration ?? d));
                return;
            case SequenceValueParameterPattern(var children) s:
                Add("Sequence",children.Count,At(s.Source?.WrittenSpan),At(s.Source?.OriginSpan));
                foreach (var item in children) Parameter(item);
                return;
            case ListValueParameterPattern(var children) l:
                Add("List",children.Count,At(l.Source?.WrittenSpan),At(l.Source?.OriginSpan));
                foreach (var item in children) Parameter(item);
                return;
            case UnpackingParameterPattern(var children):
                Add("Unpack",children.Count);
                foreach (var item in children) Parameter(item);
                return;
            default: throw new InvalidDataException(p.GetType().Name);
        }
    }

    void Head(Pattern p)
    {
        switch (p)
        {
            case Pattern.Bind b:
                Add("Pattern",b.Name,b.ParameterKind.ToString(),At(b.NameSpan),At(b.CollectMarkerSpan),b.IsRecoveryPlaceholder);
                return;
            case Pattern.SequenceValue(var children) s:
                Add("SequencePattern",children.Count,At(s.Span));
                foreach (var item in children) Head(item);
                return;
            case Pattern.ListValue(var children) l:
                Add("ListPattern",children.Count,At(l.Span));
                foreach (var item in children) Head(item);
                return;
            case Pattern.LitInt(var n): Add("NumberPattern",Number(n)); return;
            case Pattern.LitString(var text): Add("TextPattern",text); return;
            case Pattern.LitBool(var b): Add("BooleanPattern",b); return;
            default: throw new InvalidDataException(p.GetType().Name);
        }
    }

    void Expression(Expr e)
    {
        if (expressions.TryGetValue(e, out var seen)) { Add("SameExpression", seen); return; }
        var id = Id(expressions, e);
        var s = At(e.Span);
        switch (e)
        {
            case Expr.Num(var n): Add("Num",id,s,Number(n)); return;
            case Expr.StringLiteral(var text) t: Add("String",id,s,text,t.IsRecoveryLiteral); return;
            case Expr.BoolLiteral(var b): Add("Bool",id,s,b); return;
            case Expr.EmptySequence: Add("Empty",id,s); return;
            case Expr.Param(var name): Add("Param",id,s,name); return;
            case Expr.Resolve(var name) r: Add("Resolve",id,s,name,r.ForwardingGap is not null); return;
            case Expr.Unary(var op, var value):
                Add("Unary",id,s,op.ToString()); Expression(value); return;
            case Expr.Binary(var op, var left, var right):
                Add("Binary",id,s,op.ToString()); Expression(left); Expression(right); return;
            case Expr.Comparison(var first, var links):
                Add("Comparison",id,s,links.Count); Expression(first);
                foreach (var link in links) { Add("Link",link.Op.ToString()); Expression(link.Operand); }
                return;
            case Expr.Index(var target, var selectors):
                Add("Select",id,s,selectors.Count); Expression(target);
                foreach (var item in selectors) Expression(item);
                return;
            case Expr.SequenceSpread(var child) spread:
                Add("Spread",id,s,At(spread.SpreadMarkerSpan),spread.InsertedFor?.DeclarationName,
                    At(spread.InsertedFor?.Span)); Expression(child); return;
            case Expr.ListLiteral(var list):
                Add("List",id,s,list.Count);
                foreach (var item in list) Expression(item);
                return;
            case Expr.AlgorithmExpr(var body): Add("Block",id,s); AlgorithmNode(body); return;
            case Expr.Capture(var captured):
                Add("Capture",id,s,captured.Count);
                foreach (var item in captured) Expression(item);
                return;
            case Expr.Call(var function, var supplied):
                Add("Call",id,s,supplied.Count); Expression(function);
                foreach (var arg in supplied) Expression(arg);
                return;
            case Expr.DotCall(var receiver, var name, var supplied) dot:
                Add("Dot",id,s,name,At(dot.MemberSpan),supplied?.Count,dot.LexicalFallback is not null,
                    dot.ElaboratedMissSelection?.ToString(),At(dot.InferredFallbackProvenance?.Span));
                Expression(receiver);
                if (dot.LexicalFallback is { } fallback) Expression(fallback);
                if (supplied is not null) foreach (var arg in supplied) Expression(arg);
                return;
            case Expr.Grace(var child, var weight):
                Add("Grace",id,s,weight); Expression(child); return;
            case Expr.NativeCall(var name, var args): Add("Native",id,s,name,args); return;
            default: throw new InvalidDataException(e.GetType().Name);
        }
    }

    void Declare(Property p)
    {
        Add("Property",p.Name,p.IsPublic,p.DeclarationSpans.Select(s => At(s)).ToArray(),p.Exposure.ToString(),
            p.RequiredAncestorParameters,p.CaptureRequirements?.Select(r => new object[]{ r.Name, r.OwnerDepth }).ToArray());
        AlgorithmNode(p.Value);
    }

    void AlgorithmNode(Algorithm a)
    {
        if (a.DeferredRegion is { } clause && Joined.TryGetValue(clause, out var joined)) a = joined;
        if (instances.TryGetValue(a, out var seen)) { Add("SameInstance", seen); return; }
        if (a.DeferredRegion is { } region && met.Add(region)) Waiting.Add(region);
        var marker = a.OutputSpread;
        Add("Identity",Id(instances,a),a.Declaration is { } d ? Id(declarations,d) : null,
            a.Declaration is { } w ? Id(declarations,w.Written) : null,marker?.DeclarationName,At(marker?.Span));
        switch (a)
        {
            case Algorithm.User body:
                var target = body.AssignmentDeconstructionTarget;
                Add("User",body.IsWrittenBlock,body.HasExplicitParameterList,body.AssignmentDeconstructionRowIndex,
                    target is { } t ? Id(helpers,t.Group) : null,target?.Index,body.ParameterPatterns.Count,
                    body.Opens.Count,body.Properties.Count,body.Output.Count,body.ForwardingParameterStart,
                    body.ValueViewIsReference);
                foreach (var p in body.ParameterPatterns) Parameter(p);
                foreach (var open in body.Opens) Expression(open);
                foreach (var p in body.Properties) Declare(p);
                foreach (var row in body.Output) Expression(row);
                return;
            case Algorithm.Conditional family:
                Add("Family",family.Branches.Count,family.Opens.Count);
                foreach (var open in family.Opens) Expression(open);
                foreach (var branch in family.Branches)
                {
                    Add("Branch",branch.HasRecoveredHead);
                    Head(branch.Pattern); AlgorithmNode(branch.Body);
                }
                return;
            case Algorithm.Alias alias:
                Add("Alias",alias.IsReference,alias.HasRuntimeTarget,alias.Opens.Count,alias.Properties.Count,
                    alias.IsModuleElaborated);
                foreach (var open in alias.Opens) Expression(open);
                foreach (var p in alias.Properties) Declare(p);
                Expression(alias.Target);
                return;
            case Algorithm.Builtin(var builtin): Add("Builtin",builtin.ToString()); return;
            default: throw new InvalidDataException(a.GetType().Name);
        }
    }

    /// Every reading numbers its nodes anew. Declarations, binders and groups
    /// keep their numbers, because a later body can hold them again.
    internal List<object> Read(Algorithm root)
    {
        instances.Clear();
        expressions.Clear();
        tape = [];
        Waiting = [];
        AlgorithmNode(root);
        return tape;
    }
}

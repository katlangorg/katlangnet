// Test-only serial raw-stage observer at the semantic pin. No loader, name
// resolution or execution. The AST stream has explicit counts and tags so
// that JSON depth does not depend on syntax depth.
using KatLang;
using System.Globalization;
using System.Numerics;
using System.Text;
using System.Text.Json;

internal static class Program
{
    static int[]? At(SourcePosition? p) => p is { } pos ? [pos.Line, pos.Column] : null;
    static int[]? Site(SourceSpan? s) => s is { } span ?
        [span.Start.Line, span.Start.Column, span.End.Line, span.End.Column] : null;

    // JSON strings cannot round-trip isolated surrogates. Keep those
    // values as an explicitly tagged sequence of code units on both sides.
    static object Value(string text)
    {
        for (int i = 0; i < text.Length; i++)
        {
            if (!char.IsSurrogate(text[i])) continue;
            if (!char.IsSurrogatePair(text, i))
                return new { units = text.Select(c => (ushort)c).ToArray() };
            i++;
        }
        return text;
    }

    static object Number(Decimal128 value)
    {
        if (!Decimal128.IsFinite(value)) throw new InvalidDataException("A literal was not finite.");
        var coefficient = Decimal128Numerics.CoefficientOf(Decimal128.Abs(value), out var exponent);
        return new object[]{Decimal128.IsNegative(value), coefficient.ToString(CultureInfo.InvariantCulture), exponent};
    }

    sealed class Writer
    {
        readonly List<object> tape = [];
        readonly Dictionary<object, int> projections = new(ReferenceEqualityComparer.Instance);
        readonly Dictionary<int, IReadOnlyList<ParameterPattern>> patterns = [];

        void Add(params object?[] fields) => tape.Add(fields);

        void Bind(string name, ParameterKind kind, SourceSpan? span, SourceSpan? marker, bool placeholder)
            => Add("Bind", name, kind.ToString(), Site(span), Site(marker), placeholder);

        void Parameter(ParameterPattern p)
        {
            switch (p)
            {
                case CaptureParameterPattern(var d):
                    Bind(d.Name, d.Kind, d.Span, d.CollectMarkerSpan, d.IsRecoveryPlaceholder);
                    return;
                case SequenceValueParameterPattern(var children) s:
                    Add("Sequence",children.Count,Site(s.Source?.WrittenSpan));
                    foreach (var item in children) Parameter(item);
                    return;
                case ListValueParameterPattern(var children) l:
                    Add("List",children.Count,Site(l.Source?.WrittenSpan));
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
                    Bind(b.Name, b.ParameterKind, b.NameSpan, b.CollectMarkerSpan, b.IsRecoveryPlaceholder);
                    return;
                case Pattern.SequenceValue(var children) s:
                    Add("Sequence",children.Count,Site(s.Span));
                    foreach (var item in children) Head(item);
                    return;
                case Pattern.ListValue(var children) l:
                    Add("List",children.Count,Site(l.Span));
                    foreach (var item in children) Head(item);
                    return;
                case Pattern.LitInt(var n): Add("Number",Number(n)); return;
                case Pattern.LitString(var text): Add("Text",Value(text)); return;
                case Pattern.LitBool(var b): Add("Boolean",b); return;
                default: throw new InvalidDataException(p.GetType().Name);
            }
        }

        void Expression(Expr e)
        {
            var s = Site(e.Span);
            switch (e)
            {
                case Expr.Num(var n): Add("Num",s,Number(n)); return;
                case Expr.StringLiteral(var text) t: Add("String",s,Value(text),t.IsRecoveryLiteral); return;
                case Expr.BoolLiteral(var b): Add("Bool",s,b); return;
                case Expr.EmptySequence: Add("Empty",s); return;
                case Expr.Resolve(var name): Add("Resolve",s,name); return;
                case Expr.Unary(var op, var value):
                    Add("Unary",s,op.ToString()); Expression(value); return;
                case Expr.Binary(var op, var left, var right):
                    Add("Binary",s,op.ToString()); Expression(left); Expression(right); return;
                case Expr.Comparison(var first, var links):
                    Add("Comparison",s,links.Count); Expression(first);
                    foreach (var link in links) { Add("Link",link.Op.ToString()); Expression(link.Operand); }
                    return;
                case Expr.Index(var target, var selectors):
                    Add("Select",s,selectors.Count); Expression(target);
                    foreach (var item in selectors) Expression(item);
                    return;
                case Expr.SequenceSpread(var child) spread:
                    Add("Spread",s,Site(spread.SpreadMarkerSpan)); Expression(child); return;
                case Expr.ListLiteral(var list):
                    Add("List",s,list.Count);
                    foreach (var item in list) Expression(item);
                    return;
                case Expr.AlgorithmExpr(var body): Add("Block",s); AlgorithmNode(body); return;
                case Expr.Capture(var captured):
                    Add("Capture",s,captured.Count);
                    foreach (var item in captured) Expression(item);
                    return;
                case Expr.Call(var function, var supplied):
                    Add("Call",s,supplied.Count); Expression(function);
                    foreach (var arg in supplied) Expression(arg);
                    return;
                case Expr.DotCall(var receiver, var name, var supplied) dot:
                    Add("Dot",s,name,Site(dot.MemberSpan),supplied?.Count,dot.LexicalFallback is not null);
                    Expression(receiver);
                    if (dot.LexicalFallback is { } fallback) Expression(fallback);
                    if (supplied is not null) foreach (var arg in supplied) Expression(arg);
                    return;
                case Expr.Grace(var child, var weight):
                    Add("Grace",s,weight); Expression(child); return;
                default: throw new InvalidDataException(e.GetType().Name);
            }
        }

        void AlgorithmNode(Algorithm a)
        {
            if (a.Parent is not null) throw new InvalidDataException("Unexpected wiring before elaboration.");
            var marker = a.OutputSpread;
            switch (a)
            {
                case Algorithm.User body:
                    var target = body.AssignmentDeconstructionTarget;
                    int? group = null;
                    if (target is { } assignment)
                    {
                        if (!projections.TryGetValue(assignment.Group, out var index))
                        {
                            index = projections.Count;
                            projections.Add(assignment.Group,index);
                            patterns.Add(index,body.ParameterPatterns);
                            if (assignment.Index != 0) throw new InvalidDataException("Helper order");
                        }
                        group = index;
                        if (!ReferenceEquals(patterns[index],body.ParameterPatterns) ||
                            assignment.Group is not AssignmentDeconstructionGroup shared ||
                            !ReferenceEquals(shared.Patterns,body.ParameterPatterns))
                            throw new InvalidDataException("A helper lost its shared receiver.");
                    }
                    Add("User",body.IsWrittenBlock,body.HasExplicitParameterList,body.AssignmentDeconstructionRowIndex,
                        group,target?.Index,body.ParameterPatterns.Count,body.Opens.Count,body.Properties.Count,
                        body.Output.Count,marker?.DeclarationName,Site(marker?.Span));
                    if (target is null || target.Value.Index == 0)
                        foreach (var p in body.ParameterPatterns) Parameter(p);
                    foreach (var open in body.Opens) Expression(open);
                    foreach (var p in body.Properties)
                    {
                        Add("Property",p.Name,p.IsPublic,p.DeclarationSpans.Select(s => Site(s)).ToArray());
                        AlgorithmNode(p.Value);
                    }
                    foreach (var row in body.Output) Expression(row);
                    return;
                case Algorithm.Conditional family:
                    if (family.Opens.Count != 0) throw new InvalidDataException("Unexpected opens on a family.");
                    Add("Family",family.Branches.Count,marker?.DeclarationName,Site(marker?.Span));
                    foreach (var branch in family.Branches)
                    {
                        Add("Branch",branch.HasRecoveredHead);
                        Head(branch.Pattern); AlgorithmNode(branch.Body);
                    }
                    return;
                default: throw new InvalidDataException(a.GetType().Name);
            }
        }

        internal List<object> Write(Algorithm root)
        {
            AlgorithmNode(root);
            return tape;
        }
    }

    static object Read(JsonElement input)
    {
        var id = input.GetProperty("id").GetString();
        var source = input.TryGetProperty("units", out var units)
            ? new string(units.EnumerateArray().Select(u => (char)u.GetUInt16()).ToArray())
            : input.GetProperty("source").GetString()!;
        var cap = input.TryGetProperty("limit",out var limit) ? limit.GetInt32() : 1000;
        var parsed = Parser.ParseSyntax(source, new DiagnosticBag(cap));
        var tokens = new List<object>();
        var lexical = new DiagnosticBag(cap);
        if (source.Length <= SourceProcessingLimits.MaxSupportedSourceLength)
        {
            var starts = new List<SourcePosition>();
            var raw = Lexer.Tokenize(source,lexical,starts);
            var faults = starts.ToHashSet();
            foreach (var t in raw)
            {
                object? value = t.Kind == TokenKind.Number ? Number(t.NumValue)
                    : t.StringValue is { } literal ? Value(literal) : null;
                tokens.Add(new object?[]{t.Kind.ToString(), t.Position,t.Position+t.Length,t.Line,t.Column,
                    value,faults.Contains(t.Span.Start)});
            }
        }
        var diagnostics = parsed.Diagnostics.Select((d,i) => new object?[]{
            d.Code == DiagnosticCode.SourceLengthExceeded ? "Input" :
            d.Code == DiagnosticCode.DiagnosticCountExceeded ? "Retention" :
            i < lexical.ReportedErrorCount ? "Lexer" : "Parser",
            d.Code.ToString(),(int)d.Code, d.Severity.ToString(), Site(d.Span), Value(d.Message) }).ToArray();
        // Ask the uncapped counters. The stopping report may have been omitted.
        var limits = new[] {
            parsed.Diagnostics.HasReported(DiagnosticCode.SourceLengthExceeded),
            parsed.Diagnostics.HasReported(DiagnosticCode.NestingTooDeep),
            parsed.Diagnostics.HasReported(DiagnosticCode.ExpressionChainTooDeep),
            parsed.Diagnostics.HasReported(DiagnosticCode.AstDepthLimitExceeded)
        };
        return new { id, tokens, diagnostics, limits, blocked=parsed.HasErrors, errors=parsed.Diagnostics.ReportedErrorCount,
            reserved=At(parsed.FirstReservedBindingName), height=parsed.FullyRecursiveHeight,
            tree=new Writer().Write(parsed.Root) };
    }

    static void Main(string[] args)
    {
        CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
        if (args is ["--units", var destination])
        {
            using var units = new FileStream(destination, FileMode.CreateNew);
            for (var index = 0; index <= char.MaxValue; index++)
            {
                var unit = (char)index;
                units.WriteByte((byte)((char.IsLetter(unit) || unit == '_' ? 1 : 0)
                    | (char.IsDigit(unit) ? 2 : 0)
                    | (char.IsWhiteSpace(unit) ? 4 : 0)
                    | (char.GetUnicodeCategory(unit) == UnicodeCategory.Format ? 8 : 0)));
            }
            Console.WriteLine($"Unit table covers {units.Length} UTF-16 code units on .NET {Environment.Version}");
            return;
        }
        if (args is ["--suites", var root, var list, var file])
        {
            Suites.Extract(root, list, file);
            return;
        }
        // A fixed native stack separates the pinned grammar budgets from ambient stack reserve.
        var worker = new Thread(() =>
        {
            using var output = new StreamWriter(new FileStream(args[1],FileMode.CreateNew),new UTF8Encoding(false));
            foreach (var line in File.ReadLines(args[0],Encoding.UTF8))
            {
                using var input = JsonDocument.Parse(line);
                output.WriteLine(JsonSerializer.Serialize(Read(input.RootElement)));
            }
        }, 32 * 1024 * 1024);
        worker.Start();
        worker.Join();
    }
}

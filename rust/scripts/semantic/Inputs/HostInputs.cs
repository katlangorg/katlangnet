// Serialize the actual reference-built inputs, including object sharing,
// before any Rust observer runs. No evaluations or synthetic rewrites.
using System.Collections;
using System.Globalization;
using System.Numerics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text;
using System.Text.Json;
using KatLang;
using KatLang.Tests;

internal sealed class HostInputs
{
    const BindingFlags Instance = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;
    static readonly MethodInfo Check = typeof(Expr).Assembly.GetType("KatLang.AlgorithmValidation",true)!
        .GetMethod("FindFirstPreEvaluationViolation", [typeof(Expr)])!;
    static readonly PropertyInfo Identity = typeof(Algorithm).GetProperty("Declaration",Instance)!;
    static readonly Type Preflight = typeof(Expr).Assembly.GetType("KatLang.AstStructuralPreflight",true)!;
    static readonly MethodInfo Structure = Preflight.GetMethods(BindingFlags.Static | BindingFlags.NonPublic)
        .Single(m => m.Name == "Check" && m.GetParameters().Length == 4);
    static readonly object Consumer = Enum.Parse(Structure.GetParameters()[2].ParameterType,"EvaluatorIterativeSpreadChains");
    static readonly object Limit = Read(EvaluationLimits.Default,"EffectiveMaxAstDepth")!;
    readonly Dictionary<object,int> declarations = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<object,int> expressions = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<object,int> instances = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<object,int> parents = new(ReferenceEqualityComparer.Instance);
    readonly List<object> nodes = [];
    readonly List<object> bodies = [];
    readonly List<object> levels = [];

    static object? Read(object o, string key) => o.GetType().GetProperty(key,Instance)?.GetValue(o);
    static string Number(Decimal128 n) => Unsafe.BitCast<Decimal128,UInt128>(n).ToString("x32",CultureInfo.InvariantCulture);
    static int[]? At(SourceSpan? s) => s is {} t ? [t.Start.Line,t.Start.Column,t.End.Line,t.End.Column] : null;
    static object?[] Prefix(params object?[] values) => values;
    int[] Rows(IEnumerable<Expr> source) => source.Select(Node).ToArray();

    static object Formal(ParameterPattern p) => p switch
    {
        CaptureParameterPattern(var d) => Prefix("Bind",d.Name,d.Kind.ToString(),At(d.Span)),
        SequenceValueParameterPattern(var list) => Prefix("Sequence",list.Select(Formal).ToArray()),
        ListValueParameterPattern(var list) => Prefix("List",list.Select(Formal).ToArray()),
        UnpackingParameterPattern(var list) => Prefix("Unpack",list.Select(Formal).ToArray()),
        _ => throw new InvalidDataException(p.GetType().Name)
    };

    static object PatternNode(Pattern p) => p switch
    {
        Pattern.Bind b => Prefix("Bind",b.Name,b.ParameterKind.ToString(),At(b.NameSpan)),
        Pattern.SequenceValue(var list) s => Prefix("Sequence",list.Select(PatternNode).ToArray(),At(Read(s,"Span") as SourceSpan?)),
        Pattern.ListValue(var list) l => Prefix("List",list.Select(PatternNode).ToArray(),At(Read(l,"Span") as SourceSpan?)),
        Pattern.LitInt(var n) => Prefix("Num",Number(n)),
        Pattern.LitString(var s) => Prefix("Text",s),
        Pattern.LitBool(var b) => Prefix("Bool",b),
        _ => throw new InvalidDataException(p.GetType().Name)
    };

    int Node(Expr e)
    {
        if (expressions.TryGetValue(e,out var index)) return index;
        index = nodes.Count;
        expressions.Add(e,index);
        nodes.Add(false);
        var parts = e switch
        {
            Expr.Num(var n) => Prefix("Num",Number(n)),
            Expr.StringLiteral(var s) => Prefix("Text",s),
            Expr.BoolLiteral(var b) => Prefix("Bool",b),
            Expr.EmptySequence => Prefix("Empty"),
            Expr.Param(var n) => Prefix("Parameter",n),
            Expr.Resolve(var n) => Prefix("Read",n),
            Expr.Unary(var op,var value) => Prefix("Unary",op.ToString(),Node(value)),
            Expr.Binary(var op,var l,var r) => Prefix("Binary",op.ToString(),Node(l),Node(r)),
            Expr.Comparison(var n,var links) => Prefix("Compare",Node(n),links.Select(t => Prefix(t.Op.ToString(),Node(t.Operand))).ToArray()),
            Expr.Index(var n,var slots) => Prefix("Select",Node(n),Rows(slots)),
            Expr.SequenceSpread(var n) => Prefix("Spread",Node(n)),
            Expr.ListLiteral(var list) => Prefix("List",Rows(list)),
            Expr.AlgorithmExpr(var a) => Prefix("Block",Body(a)),
            Expr.Capture(var rows) => Prefix("Capture",Rows(rows)),
            Expr.Call(var f,var args) => Prefix("Call",Node(f),Rows(args)),
            Expr.DotCall(var r,var n,var args) d => Prefix("Dot",Node(r),n,
                d.LexicalFallback is {} fallback ? Node(fallback) : (int?)null, args is null ? null : Rows(args)),
            Expr.Grace(var n,var weight) => Prefix("Grace",Node(n),weight),
            Expr.NativeCall(var n,var args) => Prefix("Native",n,args),
            _ => throw new InvalidDataException(e.GetType().Name)
        };
        nodes[index] = new { parts, at=At(e.Span) };
        return index;
    }

    object PropertyNode(Property p)
    {
        var depths = (Read(p,"CaptureRequirements") as IEnumerable)?.Cast<object>()
            .Select(r => Prefix(Read(r,"Name"),Read(r,"OwnerDepth"))).ToArray();
        return new { name=p.Name, visible=p.IsPublic, body=Body(p.Value), access=p.Exposure.ToString(),
            names=p.RequiredAncestorParameters, depths, spans=p.DeclarationSpans.Select(s=>At(s)).ToArray() };
    }

    int? Level(ScopeCtx? p)
    {
        if (p is null) return null;
        if (parents.TryGetValue(p,out var index)) return index;
        index = levels.Count;
        parents.Add(p,index);
        levels.Add(false);
        levels[index] = new { parent=Level(p.Parent), parameters=p.Parameters,
            opens=Rows(p.Opens), members=p.Properties.Select(PropertyNode).ToArray() };
        return index;
    }

    object Arm(CondBranch b)
    {
        var head = b.Pattern is Pattern.SequenceValue(var slots) ? slots.Select(PatternNode).ToArray() : [PatternNode(b.Pattern)];
        return new { head, body=Body(b.Body) };
    }

    int Body(Algorithm a)
    {
        if (instances.TryGetValue(a,out var index)) return index;
        index=bodies.Count;
        instances.Add(a,index);
        bodies.Add(false);
        var identity=Identity.GetValue(a) ?? a;
        if (!declarations.TryGetValue(identity,out var id)) declarations.Add(identity,id=declarations.Count);
        object body=a switch
        {
            Algorithm.User u => new { kind="User", @explicit=u.HasExplicitParameterList, parent=Level(u.Parent), opens=Rows(u.Opens),
                parameters=u.ParameterPatterns.Select(Formal).ToArray(),members=u.Properties.Select(PropertyNode).ToArray(),output=Rows(u.Output) },
            Algorithm.Conditional c => new { kind="Family", parent=Level(c.Parent), opens=Rows(c.Opens),arms=c.Branches.Select(Arm).ToArray() },
            Algorithm.Alias r => new { kind="Alias", parent=Level(r.Parent), opens=Rows(r.Opens),
                members=r.Properties.Select(PropertyNode).ToArray(), reference=r.IsReference,target=Node(r.Target) },
            Algorithm.Builtin(var b) => new { kind="Builtin", builtin=b.ToString() },
            _ => throw new InvalidDataException(a.GetType().Name)
        };
        bodies[index]=new { id,body };
        return index;
    }

    object Observe(string id,Expr e,string? field)
    {
        var root=Node(e);
        var unsafeTree=Structure.Invoke(null,[e,Limit,Consumer,null]) is not null;
        var refusal=unsafeTree ? null : Check.Invoke(null,[e]);
        var violation=unsafeTree ? "structure" : refusal?.GetType().Name ?? "admitted";
        // Production refuses before it evaluates anything. An admitted program is not run.
        var stopped=violation=="admitted" ? null : KatLangError.FromEvalError(Evaluator.Run(e).Error);
        var error=stopped is null ? null : new { code=stopped.Code.ToString(), message=stopped.Message, at=At(stopped.Span) };
        var part=refusal is null ? null : Read(refusal,"Field")?.ToString();
        if (id.StartsWith("AD/",StringComparison.Ordinal) && field != part)
            throw new InvalidDataException($"handwritten field changed at {id}: {part} vs {field}");
        var details = refusal is null ? null : new {
            name=Read(refusal,"Name") ?? Read(refusal,"AlgorithmName"), expected=Read(refusal,"Expected"),
            actual=Read(refusal,"Actual"), span=At(Read(refusal,"Span") as SourceSpan?),
            first=Read(refusal,"First") is Algorithm f ? Body(f) : (int?)null,
            next=Read(refusal,"Conflicting") is Algorithm g ? Body(g) : (int?)null
        };
        return new { id,root,levels,bodies,nodes,violation,part,details,error };
    }

    // Host scope names are not parameter patterns. The second graph
    // separates a contextual alias from a large, context-free sibling.
    internal static void WriteSharing(string file)
    {
        static Property Edge(string name, Algorithm value) => new(name, value, IsPublic: true);
        static Algorithm Body(ScopeCtx? parent, Property[] members, params Expr[] rows) =>
            new Algorithm.User(parent, [], [], members, rows) { HasExplicitParameterList = true };
        static Algorithm Holder(params Property[] members) => Body(null, members);

        using var output = new StreamWriter(File.Open(file, FileMode.CreateNew), new UTF8Encoding(false)) { NewLine = "\n" };
        void Add(string id, Algorithm a) =>
            output.WriteLine(JsonSerializer.Serialize(new HostInputs().Observe("host-sharing/" + id, new Expr.AlgorithmExpr(a), null)));

        foreach (var depth in new[] { 298, 299 })
        foreach (var named in new[] { false, true })
        {
            ScopeCtx? parent = null;
            for (int i = 0; i < depth; ++i)
                parent = new ScopeCtx(parent, [], [], named && i == 0 ? ["x"] : []);
            Add($"{depth}/{named}", Body(parent, [], new Expr.BoolLiteral(true)));
        }

        var provider = Holder(Edge("M", Body(null, [], new Expr.BoolLiteral(true))));
        var target = new Algorithm.Alias(null, [], [], new Expr.DotCall(new Expr.Resolve("N"), "M"))
            { IsReference = true };
        Expr yes = new Expr.BoolLiteral(true);
        var other = Body(null, [], new Expr.ListLiteral(Enumerable.Repeat(yes, 8000).ToArray()));
        var shared = Holder(Edge("A", target), Edge("C", other));
        var holders = Enumerable.Range(0, 1000).Select(i =>
            Edge($"H{i}", Holder(Edge("N", provider), Edge("B", shared))));
        Add("sibling", Holder([.. holders]));
    }

    // Independent controls for direct algorithm submission. C# receives
    // the same root in its ordinary expression wrapper. The retained graph
    // records both distinct declaring owners at every shared level.
    internal static void WriteLimits(string file)
    {
        static Algorithm Holder(params Property[] members) =>
            new Algorithm.User(null, [], [], members, []) { HasExplicitParameterList = true };
        static Algorithm Leaf() =>
            new Algorithm.User(null, [], [], [], new List<Expr> { new Expr.BoolLiteral(true) })
            { HasExplicitParameterList = true };
        static Property Edge(string name, Algorithm value) => new(name, value, IsPublic: true);
        static Algorithm Lattice(int depth)
        {
            var value = Leaf();
            var links = Enumerable.Range(0, depth).Select(i => Edge($"A{i}",
                new Algorithm.Alias(null, [], [], new Expr.Resolve($"Z{i}")) { IsReference = true }));
            Property[] layer = [Edge("End", Holder([.. links]))];
            for (int i = depth - 1; i >= 0; --i)
            {
                Algorithm Side() => Holder([Edge($"Z{i}", value), .. layer]);
                layer = [Edge("L", Side()), Edge("R", Side())];
            }
            return Holder(layer);
        }

        using var output = new StreamWriter(File.Open(file, FileMode.CreateNew), new UTF8Encoding(false)) { NewLine = "\n" };
        void Add(string id, Algorithm a) =>
            output.WriteLine(JsonSerializer.Serialize(new HostInputs().Observe("algorithm-limit/" + id, new Expr.AlgorithmExpr(a), null)));
        Add("true", Leaf());
        foreach (var depth in new[] { 1, 8, 16 })
            Add($"levels/{depth}", Lattice(depth));
    }

    // The recorder follows deep spread chains recursively. Only its own stack is enlarged.
    internal static void Write(string file)
    {
        Exception? failure=null;
        var writer=new Thread(() => { try { Record(file); } catch (Exception e) { failure=e; } }, 512 << 20);
        writer.Start();
        writer.Join();
        if (failure is not null) throw new InvalidOperationException("The host graphs were not recorded.",failure);
    }

    static void Record(string file)
    {
        using var output=new StreamWriter(File.Open(file,FileMode.CreateNew),new UTF8Encoding(false)) { NewLine="\n" };
        var ids=new HashSet<string>();
        void Add(string id,Expr program,string? field)
        {
            if (!ids.Add(id)) throw new InvalidDataException($"duplicate {id}");
            output.WriteLine(JsonSerializer.Serialize(new HostInputs().Observe(id,program,field)));
        }
        foreach(var c in HostParentDifferentialCorpus.AllCases()) Add(c.Id,c.Program,null);
        var table=(IDictionary)typeof(DeclarationAdmissionTests).GetField("Table",BindingFlags.Static|BindingFlags.NonPublic)!.GetValue(null)!;
        foreach(DictionaryEntry entry in table)
        {
            var row=entry.Value!;
            var program=(Func<Expr>)Read(row,"Program")!;
            Add("AD/"+entry.Key,program(),Read(row,"Field")?.ToString());
        }
        var pinned=ids.Count;
        foreach(var (id,program) in HostPrograms.All()) Add(id,program,null);
        Console.WriteLine($"Captured {pinned} pinned and {ids.Count-pinned} additional host graphs with actual admission verdicts.");
    }
}

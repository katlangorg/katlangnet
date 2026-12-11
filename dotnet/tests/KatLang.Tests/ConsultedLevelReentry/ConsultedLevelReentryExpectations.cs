using System.Globalization;

namespace KatLang.ParserFuzz;

internal sealed partial record ConsultedLevelReentryCase
{
    /// <summary>
    /// One declaration's constructed classification: its display path as Lean's <c>memberExposures</c> spells it
    /// (property names, <c>#</c> for an anonymous level), and every binding it requires by name and owner position,
    /// counted in scope levels from its declaring level; none for an exported declaration.
    /// </summary>
    internal sealed record ExpectedDeclaration(IReadOnlyList<string> Path, IReadOnlyList<(string Name, int Depth)> Requirements)
    {
        public string Name => Path[^1];
    }

    /// <summary>The Lean definition's name.</summary>
    public string LeanName => $"clr{Binding}{Route}{Inside}{Outside}{OutsideRoute}"
        + (AbsentOwners > 0 ? string.Create(CultureInfo.InvariantCulture, $"Absent{AbsentOwners}") : "")
        + (Recovering ? "Recovery" : "")
        + (ReaderInM ? "ReaderInM" : "")
        + (BoundOwners > 0 ? string.Create(CultureInfo.InvariantCulture, $"Bound{BoundOwners}") : "");

    /// <summary>
    /// THE CONSTRUCTED CLASSIFICATION of every declaration. <c>D</c> reads <c>C</c> through the open of <c>T.U</c>, whose
    /// <c>U</c> reads the binding, so <c>D</c> requires it: <c>z</c> at <c>L</c> (position 0 from <c>D</c>) and <c>m</c>
    /// at <c>M</c> (position 1). <c>U</c> requires the same one level further down, and so do the inside readers
    /// <c>B</c> (position 0) and <c>K</c>, two levels below <c>L</c> (its block and <c>B</c>). The nested reader's
    /// <c>N</c> is exported and its <c>B</c>, one level below <c>L</c>, requires the binding and <c>N</c>'s <c>w</c>.
    /// <c>L</c> requires what is bound above it, <c>m</c>, and an alias of <c>L</c> reads <c>L</c>. The outside reader
    /// keeps only requirements reachable from its own check site (owner decision Q1): never <c>L</c>'s <c>z</c>,
    /// <c>m</c> when <c>M</c> binds it, and <c>R</c>'s <c>r</c>. For the same reason <c>D</c> requires no absent owner's
    /// <c>ak</c>: each <c>Qk.V</c> requires its own <c>ak</c>, and <c>Qk</c> is on no level of <c>D</c>'s chain. <c>M</c>'s
    /// own reader <c>Z</c> is such an outside reader at <c>M</c> itself and also adds <c>m</c>, so it requires <c>m</c> at
    /// position 0 alone. Every other declaration is exported; a recovery tree's declarations are classified as their
    /// clean counterparts'.
    ///
    /// <para>The <c>U</c> of the bound-owner and mixed-footprint series also reads the parameter <c>vk</c> of every
    /// enclosing owner <c>Wk</c>, so every declaration that requires what is bound above <c>L</c> requires each <c>vk</c>
    /// too, the innermost owner's one level above <c>m</c> and each further one a level higher. <c>M</c>, whose output
    /// reads <c>L</c>, requires them from position 0, and each <c>Wk</c>, whose output calls the next owner, requires
    /// those of the owners around it. The outermost owner is exported. A mixed-footprint case's <c>D</c> reads every
    /// <c>Qk.V</c> in a branch no run takes and, as in the absence series, requires no <c>ak</c>.</para>
    /// </summary>
    public IReadOnlyList<ExpectedDeclaration> ExpectedDeclarations
    {
        get
        {
            var declarations = new List<ExpectedDeclaration>();
            string[] enclosing = [.. Enumerable.Range(1, BoundOwners).Select(static k => string.Create(CultureInfo.InvariantCulture, $"W{k}"))];
            string[] owner = Wrapped ? ["#", .. enclosing, "M"] : ["#"];
            var outer = ReadsOuterBinder;

            if (DeclaresApply)
                Add(["#", "Apply"]);
            for (var k = 1; k <= AbsentOwners; k++)
            {
                var name = string.Create(CultureInfo.InvariantCulture, $"Q{k}");
                Add(["#", name]);
                Add(["#", name, "V"], (string.Create(CultureInfo.InvariantCulture, $"a{k}"), 0));
            }

            for (var k = 1; k <= BoundOwners; k++)
                Add(["#", .. enclosing[..k]], Enclosing(0, k - 1));
            if (Wrapped)
                Add(owner, Enclosing(0, BoundOwners));
            Add([.. owner, "L"], OuterOnly(0));
            Add([.. owner, "L", "T"]);
            Add([.. owner, "L", "T", "U"], Binders(1));
            Add([.. owner, "L", "T", "U", "C"]);
            Add([.. owner, "L", "D"], Binders(0));
            if (Route == ConsultedLevelReentryFamily.Route.AliasInside)
                Add([.. owner, "L", "A"], OuterOnly(1));
            if (InAbsenceSeries)
            {
                Add([.. owner, "L", "N"]);
                Add([.. owner, "L", "N", "B"], [.. Binders(1), ("w", 0)]);
            }
            else
            {
                Add([.. owner, "L", "B"], Binders(0));
                if (Inside != ConsultedLevelReentryFamily.InsideReader.Member)
                    Add([.. owner, "L", "B", "#", "K"], Binders(2));
            }

            if (DeclaresOutsideAlias)
                Add([.. owner, "A"], OuterOnly(0));
            switch (Outside)
            {
                case ConsultedLevelReentryFamily.OutsideReader.Row:
                    Add([.. owner, "#", "X"], OuterOnly(1));
                    break;
                case ConsultedLevelReentryFamily.OutsideReader.Member:
                    Add([.. owner, "P"]);
                    Add([.. owner, "P", "X"], OuterOnly(1));
                    break;
                default:
                    Add([.. owner, "P"]);
                    Add([.. owner, "P", "R"]);
                    Add([.. owner, "P", "R", "X"], [.. OuterOnly(2), ("r", 0)]);
                    break;
            }

            if (ReaderInM)
                Add([.. owner, "Z"], ("m", 0));

            return declarations;

            // The binding at a declaration whose distance to L is `level`: z at L, and what is bound above L from one level
            // above it.
            (string, int)[] Binders(int level)
                => [.. OuterOnly(level + 1), .. ReadsLevelBinder ? [("z", level)] : Array.Empty<(string, int)>()];

            // What U reads of the levels above L, at a declaration whose distance to M is `depth`: m, and the parameter of
            // every owner that encloses M.
            (string, int)[] OuterOnly(int depth)
                => [.. outer ? [("m", depth)] : Array.Empty<(string, int)>(), .. Enclosing(depth + 1, BoundOwners)];

            // The parameters of the `count` outermost enclosing owners, at a declaration whose distance to the innermost
            // of them is `depth`: each further owner is one level higher.
            (string, int)[] Enclosing(int depth, int count)
                => [.. Enumerable.Range(1, count).Select(k => (string.Create(CultureInfo.InvariantCulture, $"v{k}"), depth + count - k))];

            void Add(string[] path, params (string Name, int Depth)[] requirements)
                => declarations.Add(new(path, [.. requirements.OrderBy(static r => r.Name, StringComparer.Ordinal).ThenBy(static r => r.Depth)]));
        }
    }

    /// <summary>
    /// The constructed outcome of a run: <c>B</c> is <c>D</c>'s <c>1</c>, or <c>Apply</c>'s <c>0</c> when <c>K</c> is a call
    /// argument; the row reader passes <c>L.D</c> to <c>Apply</c>, which never demands it, so its row is <c>0</c>; the
    /// member reader's row is <c>L(1)</c>, which is <c>B</c>, or <c>N(2)</c>, <c>2</c>, for the nested reader; the deeper
    /// reader's row adds <c>P(3)</c>, which is <c>R(3)</c>, <c>3</c>. A recovery tree is refused before evaluation with
    /// <see cref="ExpectedDiagnostics"/> and has no value.
    /// </summary>
    public string ExpectedValue
    {
        get
        {
            if (Recovering)
                throw new InvalidOperationException($"{Id} is a recovery tree: no run evaluates it.");
            var b = InAbsenceSeries ? 2 : Inside == ConsultedLevelReentryFamily.InsideReader.Argument ? 0 : 1;
            return (Outside switch
            {
                ConsultedLevelReentryFamily.OutsideReader.Row => 0,
                ConsultedLevelReentryFamily.OutsideReader.Member => b,
                _ => b + 3,
            }).ToString(CultureInfo.InvariantCulture);
        }
    }

    /// <summary>
    /// THE CONSTRUCTED NEVER-PASSING READS (owner decision of 2026-12-09, Option B), in the order the front end's walk of
    /// the elaborated tree meets them: every read through a statically known receiver of a member that can never pass
    /// where it is written, as its member, the owner whose parameter it is local-only on, that parameter, and the path as
    /// written. <c>D</c>'s read of each absent owner's <c>Qk.V</c> (the absence, shared-settlement and mixed-footprint
    /// series): <c>V</c> needs <c>Qk</c>'s <c>ak</c>, and <c>Qk</c> is on no level of <c>D</c>'s chain. In a re-entry case
    /// the outside reader's read of <c>D</c>, and <c>M</c>'s reader <c>Z</c>'s: <c>D</c> needs <c>L</c>'s <c>z</c>, and
    /// both are written outside <c>L</c> (a control's <c>D</c> needs only <c>m</c>, which every reader inside <c>M</c>
    /// reaches). <c>Z</c> is written after <c>P</c>, but the elaborated <c>M</c> lists its parameterless <c>Z</c> before
    /// <c>L</c> and <c>P</c> (as the generated Lean trees show), so its read comes first. A recovery tree has other
    /// errors, so this pass never runs on it. A case with such a read is refused before it runs; its classification is
    /// unchanged.
    /// </summary>
    public IReadOnlyList<(string Member, string Owner, string Parameter, string Path)> ExpectedNeverPassingReads
    {
        get
        {
            if (Recovering)
                return [];
            var reads = new List<(string, string, string, string)>();
            if (ReadsLevelBinder && ReaderInM)
                reads.Add(("D", "L", "z", "M.L.D"));
            for (var k = 1; k <= AbsentOwners; k++)
                reads.Add(("V", string.Create(CultureInfo.InvariantCulture, $"Q{k}"), string.Create(CultureInfo.InvariantCulture, $"a{k}"),
                    string.Create(CultureInfo.InvariantCulture, $"Q{k}.V")));
            if (ReadsLevelBinder)
                reads.Add(("D", "L", "z", OutsidePath));

            return reads;
        }
    }

    /// <summary>The outside reader's path to <c>D</c>, as written.</summary>
    private string OutsidePath => OutsideRoute switch
    {
        ConsultedLevelReentryFamily.OutsideRoute.Name => "L.D",
        ConsultedLevelReentryFamily.OutsideRoute.Qualified => "M.L.D",
        _ => "A.D",
    };

    /// <summary>
    /// The constructed diagnostics as <c>{code} {span}</c>. A clean case's are its never-passing reads
    /// (<see cref="ExpectedNeverPassingReads"/>, each <c>LocalOnlyProperty</c> at its written path), none for most. A
    /// recovery tree is reported in this order: the parser's report that <c>P</c> declares <c>p</c> but no output, the
    /// undeclared <c>Missing</c> in <c>L</c>'s output row, then the open targets in written order, decided after signature
    /// completion: the unresolved <c>Nowhere</c> and <c>Apply</c>, an algorithm with a parameter and so no provider. Each
    /// span is the name's own, found in the generated source.
    /// </summary>
    public IReadOnlyList<string> ExpectedDiagnostics
    {
        get
        {
            var lines = Source.Split('\n');
            if (!Recovering)
            {
                // The reads of ExpectedNeverPassingReads, in its order: Z's, D's and X's.
                var reads = new List<string>();
                if (ReadsLevelBinder && ReaderInM)
                    reads.Add(At(DiagnosticCode.LocalOnlyProperty, "public Z = M.L.D + m", "public Z = ".Length, "M.L.D"));
                for (var k = 1; k <= AbsentOwners; k++)
                {
                    var path = string.Create(CultureInfo.InvariantCulture, $"Q{k}.V");
                    reads.Add(At(DiagnosticCode.LocalOnlyProperty, "public D = C + ", Offset("public D = C + ", path), path));
                }

                if (ReadsLevelBinder)
                    reads.Add(At(DiagnosticCode.LocalOnlyProperty, "public X = ", Offset("public X = ", OutsidePath), OutsidePath));

                return reads;
            }

            return
            [
                At(DiagnosticCode.ExplicitParametersRequireOutput, "P(p) = {", "P(".Length, "p"),
                At(DiagnosticCode.UndeclaredIdentifier, "B + Missing", "B + ".Length, "Missing"),
                At(DiagnosticCode.UnresolvedOpenTarget, "open T.U, Nowhere, Apply", "open T.U, ".Length, "Nowhere"),
                At(DiagnosticCode.IllegalInOpen, "open T.U, Nowhere, Apply", "open T.U, Nowhere, ".Length, "Apply"),
            ];

            // `name` at `offset` in the one line holding `text`: the 1-based line and the half-open column span.
            string At(DiagnosticCode code, string text, int offset, string name)
            {
                var line = Assert.Single(Enumerable.Range(0, lines.Length), i => lines[i].Contains(text, StringComparison.Ordinal));
                var column = lines[line].IndexOf(text, StringComparison.Ordinal) + offset + 1;
                Assert.Equal(name, lines[line].Substring(column - 1, name.Length));
                return string.Create(CultureInfo.InvariantCulture, $"{code} [{line + 1}:{column}, {line + 1}:{column + name.Length})");
            }

            // The offset from the start of `text` of the written path `path` that follows it on its one line: the first
            // occurrence that no letter or digit continues on either side.
            int Offset(string text, string path)
            {
                var line = Assert.Single(lines, candidate => candidate.Contains(text, StringComparison.Ordinal));
                var start = line.IndexOf(text, StringComparison.Ordinal);
                for (var at = line.IndexOf(path, start, StringComparison.Ordinal); at >= 0; at = line.IndexOf(path, at + 1, StringComparison.Ordinal))
                {
                    var end = at + path.Length;
                    if ((at == 0 || !char.IsLetterOrDigit(line[at - 1])) && (end == line.Length || !char.IsLetterOrDigit(line[end])))
                        return at - start;
                }

                throw new InvalidOperationException($"{Id}: no written {path} after {text}");
            }
        }
    }
}

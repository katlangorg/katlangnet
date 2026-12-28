namespace KatLang.Tests;

/// <summary>
/// THE EXPOSURE SUMMARY OF A REPEATED NAME. A level that declares one name twice is refused
/// (<see cref="DiagnosticCode.DuplicateProperty"/>, at the later declaration) and the program never runs, so what its
/// recovery tree requires is read by tooling alone. It still has to be ONE account of the program. The level's equations
/// give a repeated name the summary of its LAST declaration, and every reader of the name follows them: a sibling, an
/// algorithm that calls that sibling, a reader that reaches the name through a member path or an <c>open</c>, and the
/// root's rows (<c>PropertyExposureResolver.RootRowInputsOf</c>). Before, a reader below another level took the FIRST
/// declaration's body instead: <c>t</c> required <c>M</c> while <c>F</c>, whose only path to <c>k</c> is <c>t</c>, required
/// <c>N</c>.
/// <para>The convention is the summary's alone. Which declaration a name SELECTS stays name lookup's answer, the first
/// (<see cref="SelectionOfARepeatedName_IsUnchanged"/>), and a repeated name is refused whatever its declarations hold.
/// "Last" is the last in the level's declaration list, where the parser puts a clause-style declaration after the plain
/// ones.</para>
/// Each program is compared with the valid one that has the last declaration alone: a blank line stands for the removed
/// one, so every other declaration keeps its place.
/// </summary>
public class RepeatedNameExposureTests
{
    private const string Rows = "\nF(1), N, M";

    /// <summary>The published requirements of every declaration in <paramref name="root"/>, by path, each with the depth of its owner.</summary>
    private static List<string> Requirements(Algorithm.User root)
    {
        var lines = new List<string>();
        Visit(root, "");
        return lines;

        void Visit(Algorithm body, string path)
        {
            foreach (var property in body.Properties)
            {
                var requirements = (property.CaptureRequirements ?? []).Select(static requirement => $"{requirement.Name}@{requirement.OwnerDepth}").ToArray();
                // The public names and the owner-qualified requirements are one fact.
                Assert.Equal(property.RequiredAncestorParameters, requirements.Select(static requirement => requirement.Split('@')[0]).Distinct());
                Assert.Equal(
                    requirements.Length == 0 ? PropertyExposure.Exported : PropertyExposure.LocalOnlyCapturedAncestorParameters,
                    property.Exposure);
                lines.Add($"{path}{property.Name}: {string.Join(' ', requirements)}".TrimEnd());
                Visit(property.Value, $"{path}{property.Name}.");
            }

            foreach (var branch in body.Branches)
                Visit(branch.Body, path);
        }
    }

    /// <summary>The root inputs each output row requires, in row order.</summary>
    private static string RowInputs(Algorithm.User root)
        => root.RootRowInputs is { } rows ? string.Join(" | ", Enumerable.Range(0, rows.RowCount).Select(row => string.Join(',', rows.NamesOf(row)))) : "none";

    /// <summary>The recovery tree of <paramref name="source"/>, refused once for the name repeated at <paramref name="repeated"/>, and never run.</summary>
    private static async Task<Algorithm.User> RecoveredAsync(string source, SourceSpan repeated)
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(source);
        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal((DiagnosticCode.DuplicateProperty, DiagnosticSeverity.Error, repeated), (diagnostic.Code, diagnostic.Severity, diagnostic.Span));
        Assert.Equal(parsed.Diagnostics, (await Parser.ParseAsync(source, null)).Diagnostics);
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.ParseFailure>(run).Errors);
            Assert.Equal((KatLangErrorCode.DuplicateProperty, repeated), (error.Code, error.Span));
        }

        return parsed.Root;
    }

    private static string Program(string first, string second)
        => $"F(n) = {{\n    {first}\n    {second}\n    public t(x) = k\n    t(1)\n}}{Rows}";

    [Theory]
    [InlineData("N", "M")]
    [InlineData("M", "N")]
    public async Task EveryReaderOfARepeatedName_RequiresWhatItsLastDeclarationRequires(string first, string last)
    {
        var root = await RecoveredAsync(Program($"k = 1 + {first}", $"k = 1 + {last}"), new SourceSpan(3, 5, 3, 6));

        // `k` and `t` are declared in `F`, one level below the root that owns the input; `F` is declared at the root.
        Assert.Equal([$"F: {last}@0", $"F.k: {last}@1", $"F.k: {last}@1", $"F.t: {last}@1"], Requirements(root));
        // The first row requires it through `F`; the other two read the inputs themselves.
        Assert.Equal($"{last} | N | M", RowInputs(root));

        // Each declaration alone is a valid program, and gives the facts of its own right-hand side.
        foreach (var (firstLine, secondLine, input) in new[] { ($"k = 1 + {first}", "", first), ("", $"k = 1 + {last}", last) })
        {
            var valid = SourceProvenance.ParseValid(Program(firstLine, secondLine));
            Assert.Empty(valid.Diagnostics);
            Assert.Equal([$"F: {input}@0", $"F.k: {input}@1", $"F.t: {input}@1"], Requirements(valid.Root));
            Assert.Equal($"{input} | N | M", RowInputs(valid.Root));
        }
    }

    /// <summary>
    /// Shape, program and the place of the repeated name's last declaration. The line above it holds the declaration that the
    /// twin blanks.
    /// </summary>
    public static TheoryData<string, string, int, int> RepeatedNames => new()
    {
        // The readers.
        { "a reader two levels down", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    public t(x) = { public u(y) = k\n        u(1) }\n    t(1)\n}" + Rows, 3, 5 },
        { "a formula", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    public t = k + 0\n    t\n}" + Rows, 3, 5 },
        { "an alias", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    a = k\n    public t(x) = a\n    t(1)\n}" + Rows, 3, 5 },
        { "the level's own row", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    k\n}" + Rows, 3, 5 },
        { "a clause body", "F(0) = 0\nF(n) = {\n    k = 1 + N\n    k = 1 + M\n    public t(x) = k\n    t(1)\n}" + Rows, 4, 5 },
        { "a member called by path", "Lib = {\n    public k = 1 + N\n    public k = 1 + M\n    public t(x) = k\n}\nF(y) = Lib.t(y)" + Rows, 3, 12 },
        { "an opened member", "Lib = {\n    public k = 1 + N\n    public k = 1 + M\n    public t(x) = k\n}\nF(y) = { open Lib\n    t(y) }" + Rows, 3, 12 },
        { "a member whose step is missing", "F(n) = {\n    Show(v) = v\n    Lib = {\n        public k = 1 + N\n        public k = 1 + M\n    }\n    public t(x) = Lib.k.Show\n    t(1)\n}" + Rows, 5, 16 },
        { "a step through a reference", "F(n) = {\n    Box = {\n        public D1 = { public v = 1\n            N }\n        public D2 = { public v = 2\n            M }\n        0\n    }\n    k = Box.D1\n    k = Box.D2\n    public t(x) = k.v\n    t(1)\n}" + Rows, 10, 5 },
        // The declarations.
        { "declared at the root", "\nk = 1 + N\nk = 1 + M\nF(x) = k" + Rows, 3, 1 },
        { "a constant first", "F(n) = {\n    k = 1\n    k = 1 + M\n    public t(x) = k\n    t(1)\n}" + Rows, 3, 5 },
        { "a constant last", "F(n) = {\n    k = 1 + N\n    k = 1\n    public t(x) = k\n    t(1)\n}" + Rows, 3, 5 },
        { "the owner's own parameter", "F(n) = {\n    k = n + N\n    k = n + M\n    public t(x) = k\n    t(1)\n}" + Rows, 3, 5 },
        { "a first declaration that reads the reader", "F(n) = {\n    k = t(1) + N\n    k = 1 + M\n    public t(x) = k\n    t(1)\n}" + Rows, 3, 5 },
        { "parameters of an enclosing algorithm", "G(N, M) = { F(n) = {\n    k = 1 + N\n    k = 1 + M\n    public t(x) = k\n    t(1)\n}\nF(1) }\nG(1, 2)", 3, 5 },
        // Beside others: a sibling that reads the removed declaration's input for itself, and one that never reads the name.
        { "an unrelated sibling", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    j = 1 + N\n    public t(x) = k\n    public s(x) = j\n    t(1) + s(1)\n}" + Rows, 3, 5 },
        { "only an unrelated sibling is read", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    j = 1 + N\n    public s(x) = j\n    s(1)\n}" + Rows, 3, 5 },
        { "nobody reads it", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    n\n}" + Rows, 3, 5 },
        // A nearer declaration of the name is another property.
        { "shadowed in the reader", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    public t(x) = { k = 5\n        k }\n    t(1)\n}" + Rows, 3, 5 },
        { "shadowed below one reader", "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    public t(x) = { k = 1 + N\n        public u(y) = k\n        u(1) }\n    public s(x) = k\n    t(1) + s(1)\n}" + Rows, 3, 5 },
    };

    [Theory]
    [MemberData(nameof(RepeatedNames))]
    public async Task RepeatedName_GivesTheFactsOfItsLastDeclarationAlone(string shape, string source, int line, int column)
    {
        var root = await RecoveredAsync(source, new SourceSpan(line, column, line, column + 1));
        var lines = source.Split('\n');
        lines[line - 2] = "";
        var twin = SourceProvenance.ParseValid(string.Join('\n', lines));
        Assert.Empty(twin.Diagnostics);

        // The removed declaration publishes what the remaining one does, and everything else reads alike.
        var expected = Requirements(twin.Root);
        var actual = Requirements(root);
        Assert.True(expected.Count + 1 == actual.Count, shape);
        Assert.Equal(expected, actual.Distinct());
        Assert.Equal(RowInputs(twin.Root), RowInputs(root));
    }

    /// <summary>
    /// A clause that loads a module gives its family's requirements before it is selected, from its text alone. A repeated
    /// name in that text, or beside such a clause, follows the same rule, and nothing is fetched to decide it.
    /// </summary>
    [Theory]
    [InlineData("F(0) = 0\nF(n) = { open 'https://modules.example/m.kat'\n    k = 1 + N\n    k = 1 + M\n    public t(x) = k\n    t(1) + X(n)\n}" + Rows, 4)]
    [InlineData("L(0) = 0\nL(n) = { open 'https://modules.example/m.kat'\n    X(n) }\nF(n) = {\n    k = 1 + N\n    k = 1 + M\n    public t(x) = k\n    t(1)\n}" + Rows, 6)]
    public async Task RepeatedNameOfALoadingProgram_GivesTheFactsOfItsLastDeclarationAlone(string source, int line)
    {
        var options = new RunOptions
        {
            AllowedHosts = ["modules.example"],
            DownloadCode = static (url, _) => throw new InvalidOperationException($"requested {url}"),
        };
        var recovered = await Parser.ParseAsync(source, options);
        var diagnostic = Assert.Single(recovered.Diagnostics);
        Assert.Equal((DiagnosticCode.DuplicateProperty, new SourceSpan(line, 5, line, 6)), (diagnostic.Code, diagnostic.Span));
        Assert.IsType<RunResult.ParseFailure>(await KatLangEngine.RunAsync(source, options));

        var lines = source.Split('\n');
        lines[line - 2] = "";
        var twin = (await SourceProvenance.ParseValidAsync(string.Join('\n', lines), options)).Root;
        Assert.Equal(Requirements(twin), Requirements(recovered.Root).Distinct());
        Assert.Equal(("M | N | M", "M | N | M"), (RowInputs(twin), RowInputs(recovered.Root)));
    }

    [Fact]
    public void ThreeDeclarations_AreSummarizedByTheThird_AndEachRepeatIsRefused()
    {
        var parsed = SourceProvenance.ParseAllowingDiagnostics(
            "F(n) = {\n    k = 1 + N\n    k = 1 + M\n    k = 1 + O\n    public t(x) = k\n    t(1)\n}\nF(1), N, M, O");
        Assert.Equal(
            [(DiagnosticCode.DuplicateProperty, new SourceSpan(3, 5, 3, 6)), (DiagnosticCode.DuplicateProperty, new SourceSpan(4, 5, 4, 6))],
            parsed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Span!.Value)));
        Assert.Equal(["F: O@0", "F.k: O@1", "F.k: O@1", "F.k: O@1", "F.t: O@1"], Requirements(parsed.Root));
        Assert.Equal("O | N | M | O", RowInputs(parsed.Root));
    }

    [Fact]
    public async Task LastDeclaration_IsTheLastOfTheLevelsList_WhereAClauseStyleOneFollowsThePlainOnes()
    {
        // The parser lists `k(z) = …` after `k = …`, whichever is written first, so both programs summarize the clause-style one.
        foreach (var (first, second) in new[] { ("k(z) = z + N", "k = 1 + M"), ("k = 1 + M", "k(z) = z + N") })
        {
            var root = await RecoveredAsync(Program(first, second).Replace("t(x) = k", "t(x) = k(x)", StringComparison.Ordinal), new SourceSpan(3, 5, 3, 6));
            Assert.Equal(["F: N@0", "F.k: N@1", "F.k: N@1", "F.t: N@1"], Requirements(root));
            Assert.Equal("N | N | M", RowInputs(root));
        }
    }

    [Theory]
    [InlineData("k.v")]
    [InlineData("{ open k\n        v }")]
    public async Task SelectionOfARepeatedName_IsUnchanged(string reader)
    {
        // A member path and an `open` SELECT a declaration, which is name lookup's answer: the first one, whose member they
        // read. The reader and the algorithm that calls it agree on what that member requires.
        var root = await RecoveredAsync(
            $"F(n) = {{\n    k = {{ public v = N\n        0 }}\n    k = {{ public v = M\n        0 }}\n    public t(x) = {reader}\n    t(1)\n}}{Rows}",
            new SourceSpan(4, 5, 4, 6));
        Assert.Equal(["F: N@0", "F.k:", "F.k.v: N@2", "F.k:", "F.k.v: M@2", "F.t: N@1"], Requirements(root));
        Assert.Equal("N | N | M", RowInputs(root));
    }
}

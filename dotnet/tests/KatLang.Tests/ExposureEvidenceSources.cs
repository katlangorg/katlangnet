using System.Text;

namespace KatLang.Tests;

/// <summary>
/// Programs of <see cref="RequiredClauseAnalysisBudgetTests"/> and <see cref="ExposureEvidenceAccountingTests"/>, each written from one
/// or two small dimensions. <see cref="Url"/> only names the module an in-memory downloader would serve.
/// </summary>
internal static class ExposureEvidenceSources
{
    internal const string Url = "https://katlang.org/fixed-verdicts/a.kat";

    /// <summary>One line per index below <paramref name="count"/>.</summary>
    internal static string Lines(int count, Func<int, string> line)
        => string.Concat(Enumerable.Range(0, count).Select(i => line(i) + "\n"));

    /// <summary>The names <c>x0, x1, …</c>.</summary>
    internal static string Inputs(int count) => string.Join(", ", Enumerable.Range(0, count).Select(static i => $"x{i}"));

    /// <summary>
    /// A skipped or selected clause that opens one provider <paramref name="targets"/> times and marks <paramref name="names"/> of its
    /// names in a closed body. The provider is written directly or through the reference <c>P</c>.
    /// </summary>
    internal static string Evidence(int targets, int names, bool suffix = false,
        bool selected = false, bool direct = false, bool repeatName = false)
    {
        var provider = direct ? "Q" : "P";
        var s = new StringBuilder("H(0) = 42\nH(n) = {\nopen ");
        s.Append(string.Join(", ", Enumerable.Repeat(provider, targets))).Append('\n');
        s.Append("Q = {\nopen '").Append(Url).Append("'\n");
        for (var i = 0; i < names; i++)
            s.Append($"public a{i} = 1\n");
        s.Append("w\n}\n");
        if (!direct) s.Append("P = Q\n");
        s.Append("G() = {\nopen '").Append(Url).Append("'\n");
        for (var i = 0; i < names; i++)
        {
            var name = repeatName ? "a0" : $"a{i}";
            s.Append(suffix ? $"{name}~\n" : $"~{name}\n");
        }
        s.Append("}\nn\n}\n");
        return s.Append(selected ? "H(1)\n" : "H(0)\n").ToString();
    }

    /// <summary>The opened-name family of <see cref="ExposureDepthWidthTests"/>: <paramref name="names"/> rows under <paramref name="depth"/> bodies.</summary>
    internal static string Opened(int depth, int names)
    {
        var s = new StringBuilder("open M\nM = {\n");
        for (var i = 0; i < names; i++) s.Append($"public P{i} = {i}\n");
        s.Append("0\n}\n");
        for (var i = 0; i < depth; i++) s.Append($"B{i} = {{\n");
        for (var i = 0; i < names; i++) s.Append($"P{i}\n");
        for (var i = depth - 1; i >= 0; i--) s.Append($"}}\nB{i}\n");
        return s.ToString();
    }

    /// <summary>
    /// A clause that reads <c>S.W</c> <paramref name="width"/> times, in rows of its own or as the elements of one list. <c>W</c> captures
    /// <c>x</c> only in the refusal control.
    /// </summary>
    internal static string PendingReads(int width, bool captures, bool selected, bool list = false)
    {
        var s = new StringBuilder("H(0) = 42\nH(n) = {\nopen '");
        s.Append(Url).Append("'\nS(x) = {\npublic W = ");
        s.Append(captures ? "x" : "1").Append("\n0\n}\n");
        if (list) s.Append('[').Append(string.Join(", ", Enumerable.Repeat("S.W", width))).Append("]\n");
        else for (var i = 0; i < width; i++) s.Append("S.W\n");
        return s.Append(selected ? "}\nH(1)\n" : "}\nH(0)\n").ToString();
    }

    // The exposure families below are the members of one body `F(x0, x1, …)`.

    /// <summary>Each member reads both neighbours and an input of its own: the member solve writes about 2/3 of the cube of their number.</summary>
    internal static string TwoWayRing(int n)
        => $"F({Inputs(n)}) = {{\n" + Lines(n, i => $"G{i} = if(x{i} == 0, G{(i + n - 1) % n}, G{(i + 1) % n})") + "G0\n}\n";

    /// <summary>The same ring read one way round: a control, whose storage follows its size.</summary>
    internal static string OneWayRing(int n)
        => $"F({Inputs(n)}) = {{\n" + Lines(n, i => $"G{i} = if(x{i} == 0, 0, G{(i + 1) % n})") + "G0\n}\n";

    /// <summary>A line of members that each read themselves, the member before and an input of their own.</summary>
    internal static string SelfReadingLine(int n)
        => $"F({Inputs(n)}) = {{\nG0 = if(x0 == 0, G0, 0)\n" + Lines(n - 1, i => $"G{i + 1} = if(x{i + 1} == 0, G{i + 1}, G{i})") + "0\n}\n";

    /// <summary>A plain line of members: a control.</summary>
    internal static string Line(int n)
        => $"F({Inputs(n)}) = {{\nG0 = x0\n" + Lines(n - 1, i => $"G{i + 1} = [G{i}, x{i + 1}]") + "0\n}\n";

    /// <summary>One reader for each member of a library whose members read the two before them.</summary>
    internal static string LibraryViews(int n)
        => $"F({Inputs(n)}) = {{\nL = {{\npublic P0 = x0\npublic P1 = [P0, x1]\n" + Lines(n - 2, i => $"public P{i + 2} = [P{i + 1}, P{i}, x{i + 2}]")
            + "0\n}\n" + Lines(n, i => $"R{i} = L.P{i}") + "0\n}\n";

    /// <summary>As many namespaces over one member that requires every input.</summary>
    internal static string Namespaces(int n)
        => $"F({Inputs(n)}) = {{\nW = [{Inputs(n)}]\n" + Lines(n, i => $"A{i} = {{ public B = W\n0 }}") + Lines(n, i => $"A{i}.B") + "}\n";

    /// <summary>As many members that each require an interval of the inputs, and a reader of each pair of them.</summary>
    internal static string PairsOfIntervals(int n)
        => $"F({Inputs(2 * n)}) = {{\n" + Lines(n, i => $"A{i} = [{string.Join(", ", Enumerable.Range(i, n).Select(static j => $"x{j}"))}]")
            + Lines(n * n, i => $"C{i} = [A{i / n}, A{i % n}]") + "0\n}\n";

    /// <summary>One reader for each member of a library chain whose members read as many names of the level around it.</summary>
    internal static string LiveReads(int n)
        => $"F({Inputs(n)}) = {{\n" + Lines(n, i => $"H{i} = x{i}") + "L = {\npublic P0 = H0\n" + Lines(n - 1, i => $"public P{i + 1} = [P{i}, H{i + 1}]")
            + "0\n}\n" + Lines(n, i => $"R{i} = L.P{i}") + "0\n}\n";
}

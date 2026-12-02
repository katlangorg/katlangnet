internal static class Sources
{
    // Every edit here is to literal KatLang text, before the production parser sees it.
    internal static IEnumerable<(string Id, string Source)> Variants(string witness)
    {
        const string member = "  Box = { public Mk(k) = if(true, k + 1, y + 0) }";
        const string opened = """
              open Lib.Sub
              Lib = {
                public Sub = {
                  public Box = { public Mk(k) = k + 1 }
                  y
                }
                0
              }
            """;
        const string arguments = "Cap(v).Arguments.count";
        const string call = "Hold(Box.Mk(5))";
        const string collector = "[1].map{ n + v }";
        const string reader = "  P = A(0)";

        static string NoEarlyRoute(string text) => text.Replace("B(1), A(1)", "B(1), A(0)");
        static string Attached(string text) => text.Replace(", B(2)", ", B(1)[0]");
        static string NoWarmup(string text) => text.Replace("B(7), ", "");
        static string EarlyBeforeAdmission(string text) => text.Replace("B(1), A(1)", "A(1), B(1)");

        yield return ("W", witness);
        yield return ("WC1", NoEarlyRoute(witness));
        yield return ("WC2", Attached(witness));
        yield return ("WC3", NoWarmup(witness));
        yield return ("WC4", EarlyBeforeAdmission(witness));
        yield return ("WI", witness.Replace("[v]", "[Cap(v).Invoke()]"));
        var openWitness = witness.Replace(member, opened);
        yield return ("WO", openWitness);
        yield return ("WOC1", NoEarlyRoute(openWitness));

        var plusZero = witness.Replace("Q = P[0]", "Q = P[0] + 0");
        var mapped = plusZero.Replace("[v]", collector);
        var threeBranches = mapped.Replace(arguments, $"if(x == 1, {arguments}, 7)")
            .Replace("B(7), A(0)", "B(7), A(7)");
        var throughParameter = threeBranches.Replace(member, opened)
            .Replace(call, "Make(5)").Replace(reader, "  Make(w) = Hold(Box.Mk(w))\n" + reader);
        yield return ("S01", throughParameter);
        yield return ("S02", throughParameter.Replace("n + v", "n + Cap(v).Invoke()"));
        yield return ("S03", throughParameter.Replace(arguments, "Cap(v).Algorithm(5)"));
        yield return ("S04", throughParameter.Replace(arguments, "repeat(v, 2)"));
        yield return ("S05", throughParameter.Replace("B(1), A(1)", "B(1), A(7)"));
        yield return ("S06", Attached(throughParameter));

        yield return ("M1", threeBranches);
        yield return ("M2", mapped);
        yield return ("M2C1", NoEarlyRoute(mapped));
        yield return ("M2C2", Attached(mapped));
        yield return ("M2C3", EarlyBeforeAdmission(mapped));
        yield return ("M2C4", NoWarmup(mapped));
        yield return ("M2INV", mapped.Replace("n + v", "n + Cap(v).Invoke()"));
        yield return ("M3", plusZero);
        yield return ("M4", witness.Replace("[v]", collector));
        yield return ("M5", mapped.Replace("if(true, k + 1, y + 0)", "if(true, k, y)"));
        yield return ("M8", mapped.Replace(member, "  Mk(k) = if(true, k + 1, y + 0)")
            .Replace("Box.Mk(5)", "Mk(5)"));
        yield return ("M9", mapped.Replace(call, "Via(Box)")
            .Replace(reader, "  Via(bx) = Hold(bx.Mk(5))\n" + reader));

        int startOfF = mapped.IndexOf("F(y) =", StringComparison.Ordinal);
        var nested = string.Join("\n", mapped[startOfF..].TrimEnd().Split('\n').Select(line => "  " + line));
        yield return ("M10", mapped[..startOfF] + "Outer(z) = {\n" + nested + ", z\n}\nOuter(9)\n");
        yield return ("M11", mapped.Replace(", B(2)", ", B(2), B(2)"));
        yield return ("F1", mapped.Replace(call, "Cap(A1(0))")
            .Replace(reader, $"  A1 = {call}.Algorithm\n" + reader));
    }
}

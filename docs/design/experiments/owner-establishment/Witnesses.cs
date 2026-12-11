namespace KatLang.Tests;

/// <summary>
/// The witness programs of the owner establishment model (C1-c2) that are not read from a tracked corpus: the review's
/// programs (<c>docs/design/rule-consolidation-review-2026-12.md</c> §4.5), reconstructions of the review's witnesses whose
/// programs it does not print, and the new witnesses of the model, each in every row order. Copied into a scratch copy of
/// <c>KatLang.Tests</c> by <c>reproduce.ps1</c>; never built in the repository.
/// </summary>
internal static class OwnerEstablishmentWitnessList
{
    /// <summary>One witness: its group, id, what it shows and its source.</summary>
    internal sealed record Witness(string Group, string Id, string Note, string Source);

    // ── The review's two programs (§4.5), verbatim but for the rows. ──────────────────────────────────────────

    private const string AliasPair = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        F(y) = {
          Pick(k) = if(y == 1, Cap(Inc(0)), Cap(Dbl(0)))
          P = A(5) + 0
          Sel(k) = if(k == 0, Pick(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm

        """;

    private const string PropertyPair = """
        Cap(meta r) = r
        F(y) = {
          Pick(k) = if(y == 1, 100, 200)
          P = V + 0
          Sel(k) = if(k == 0, Pick(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        V = B(0)

        """;

    // ── Reconstructions: the review gives the rows and the outcome, not the program. ─────────────────────────

    /// <summary>X-C7, X-C8: a number retained from a member function, <c>(41, 41)</c> against <c>UnknownName(y)</c>.</summary>
    private const string MemberNumber = """
        Cap(meta r) = r
        F(y) = {
          Get(k) = y + 40
          P = V + 0
          Sel(k) = if(k == 0, Get(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        V = B(0)

        """;

    /// <summary>X-C5, X-C6 and (assumed) C-R7: a root alias whose target ticks, read attached and by an exported reader.</summary>
    private const string TickingRootAlias = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        Pick(t) = if(t > 0, Cap(Inc(0)), Cap(Dbl(0)))
        A = Pick(tick()).Algorithm
        F(y) = {
          P = A(5) + 0
          Sel(k) = if(k == 1, P, 7)
          Cap(Sel(0))
        }
        B = F(1).Algorithm

        """;

    /// <summary>C-R6: the retained-alias witness of <c>DetachedExportedEvaluationTests</c>, correctly classified.</summary>
    private const string RetainedAlias = """
        Cap(meta r) = r
        Inc(n) = n + 1
        Dbl(n) = n * 2
        Sel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))
        F(y) = {
          A = Sel(y).Algorithm
          P = A(5) + 0
          A(5), P
        }

        """;

    // ── New witnesses of the model. Each runs in every order of its rows. ──────────────────────────────────

    /// <summary>N1p: a lazy element of a PROPERTY ENTRY forced by an exported reader after the entry was established.</summary>
    private const string LazyElementProperty = """
        Cap(meta r) = r
        F(y) = {
          Mk(k) = [1, 2].map{ n + y }
          P = V[1] + 0
          Sel(k) = if(k == 0, Mk(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        V = B(0)

        """;

    /// <summary>N1a: a lazy element of an ALIAS CELL's value forced by an exported reader after the cell was established.</summary>
    private const string LazyElementAlias = """
        Cap(meta r) = r
        F(y) = {
          Mk(k) = {
            Z(*xs) = [1, 2].map{ n + y }
            Cap(Z())
          }
          P = A[1] + 0
          Sel(k) = if(k == 0, Mk(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm

        """;

    /// <summary>N2a: a returned callable that reads <c>y</c> when called, retained in an alias cell, called later.</summary>
    private const string ReturnedCallableAlias = """
        Cap(meta r) = r
        F(y) = {
          Get(k) = y + k
          P = A(5) + 0
          Sel(k) = if(k == 0, Cap(Get(0)), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm

        """;

    /// <summary>N2p: the same callable retained in a property entry as a call reference, invoked later.</summary>
    private const string ReturnedCallableProperty = """
        Cap(meta r) = r
        F(y) = {
          Get(k) = y + k
          P = V.Invoke() + 0
          Sel(k) = if(k == 0, Cap(Get(0)), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        V = B(0)

        """;

    /// <summary>N3a: NESTED DETACHMENT. The exported <c>Q</c> of <c>G(2)</c> is read inside the exported <c>P</c> of <c>F(1)</c>.</summary>
    private const string NestedDetachment = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        G(z) = {
          Q = A(5) + 0
          Sel2(k) = if(k == 1, Q, z)
          Cap(Sel2(0))
        }
        F(y) = {
          Pick(k) = if(y == 1, Cap(Inc(0)), Cap(Dbl(0)))
          P = G(2).Algorithm(1) + 0
          Sel(k) = if(k == 0, Pick(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm

        """;

    /// <summary>
    /// N3b: AN OWNER ENTERED DETACHED. <c>H(0)</c> is entered inside the exported <c>P</c>'s detached evaluation; its
    /// local-only alias <c>A</c>, whose computation reads <c>y</c> through <c>B</c>, is first demanded by an attached root row.
    /// </summary>
    private const string OwnerEnteredDetached = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        H(t) = {
          A = B(t).Algorithm
          Run(k) = A(k)
          Cap(Run(0))
        }
        F(y) = {
          Pick(k) = if(y == 1, Cap(Inc(0)), Cap(Dbl(0)))
          P = H(0)
          Sel(k) = if(k == 0, Pick(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        R = B(1).Algorithm

        """;

    /// <summary>N4p: RECURSION THROUGH A RETAINED BINDING. <c>V</c>'s computation reads <c>P</c>, which reads <c>V</c> (Q-37).</summary>
    private const string RecursionProperty = """
        Cap(meta r) = r
        F(y) = {
          P = V + 0
          Sel(k) = if(k == 0, if(tick() == 1, P, y), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        V = B(0)

        """;

    /// <summary>N4a: the same through an alias cell: <c>A</c>'s computation demands <c>P</c>, which calls <c>A</c>.</summary>
    private const string RecursionAlias = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        F(y) = {
          P = A(5) + 0
          Pick(k) = if(tick() == 1, if(P > 0, Cap(Inc(0)), Cap(Dbl(0))), Cap(Dbl(0)))
          Sel(k) = if(k == 0, Pick(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm

        """;

    /// <summary>
    /// N5: FAILED ESTABLISHMENT. <c>Bad</c>'s computation ticks and then divides by zero; the exported <c>P</c> of <c>F(1)</c>
    /// and an attached row read it, and a second binding <c>Good</c> is read beside it.
    /// </summary>
    private const string FailedEstablishment = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Fail(t) = if(t / 0 > 0, Cap(Inc(0)), Cap(Inc(0)))
        Bad = Fail(tick()).Algorithm
        BadValue = tick() / 0
        F(y) = {
          P = Bad(5) + 0
          Q = BadValue + 0
          Sel(k) = if(k == 1, P, if(k == 2, Q, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm

        """;

    /// <summary>N5b: an establishment REFUSED under its owner's detachment (N3b's alias), after a tick in its computation.</summary>
    private const string RefusedEstablishment = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        H(t) = {
          A = B(t).Algorithm
          Run(k) = A(k)
          Cap(Run(0))
        }
        F(y) = {
          Pick(k) = if(tick() > 0, if(y == 1, Cap(Inc(0)), Cap(Dbl(0))), Cap(Dbl(0)))
          P = H(0)
          Sel(k) = if(k == 0, Pick(0), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        R = B(1).Algorithm

        """;

    /// <summary>N6: EFFECTS ON BOTH STORES. A ticking root alias and a ticking root property, each read attached and by <c>P</c>.</summary>
    private const string EffectsBothStores = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        Pick(t) = if(t > 0, Cap(Inc(0)), Cap(Dbl(0)))
        A = Pick(tick()).Algorithm
        V = tick() * 10
        F(y) = {
          P = A(5) + V
          Sel(k) = if(k == 1, P, 7)
          Cap(Sel(0))
        }
        B = F(1).Algorithm

        """;

    /// <summary>N6b: a property entry of an INVOCATION (exported in <c>F(1)</c>) read by two readers of that invocation.</summary>
    private const string EffectsInvocationEntry = """
        Cap(meta r) = r
        F(y) = {
          T = tick() * 10
          P = T + 1
          Sel(k) = if(k == 1, P, if(k == 2, T, 7))
          Cap(Sel(0))
        }
        B = F(1).Algorithm

        """;

    /// <summary>N7: RETENTION UNDER A LOOP. Each step calls <c>F(n)</c>, whose exported <c>P</c> reuses the root alias <c>A</c>.</summary>
    private static string LoopOfDetachments(int calls) => """
        Cap(meta r) = r
        Inc(x) = x + 1
        A = Cap(Inc(0)).Algorithm
        F(y) = {
          P = A(5) + 0
          Sel(k) = if(k == 1, P, y)
          Cap(Sel(0))
        }
        Step(n) = n + F(n).Algorithm(1)

        """ + "repeat(Step(0), " + calls.ToString(System.Globalization.CultureInfo.InvariantCulture) + ")\n";

    /// <summary>N7b: each step calls <c>F(n)</c>, whose LOCAL alias cell reads a run-scoped cell (the R-1 retention witness).</summary>
    private static string LoopOfLocalCells(int calls) => """
        Cap(meta r) = r
        Use(*xs) = 9
        Seed = Cap(Use()).Algorithm
        F(y) = {
          Mk(v) = {
            G(*xs) = Seed
            Cap(G())
          }
          A = Mk(y).Algorithm
          A + 0
        }
        Step(n) = n + F(n)

        """ + "repeat(Step(0), " + calls.ToString(System.Globalization.CultureInfo.InvariantCulture) + ")\n";

    /// <summary>N7c: a loop whose steps each read an exported property of a fresh call that holds a lazy list.</summary>
    private static string LoopOfLazyEntries(int calls) => """
        Cap(meta r) = r
        F(y) = {
          L = [1, 2, 3].map{ n * 2 }
          P = L[2] + 0
          Sel(k) = if(k == 1, P, y)
          Cap(Sel(0))
        }
        Step(n) = n + F(n).Algorithm(1)

        """ + "repeat(Step(0), " + calls.ToString(System.Globalization.CultureInfo.InvariantCulture) + ")\n";

    // ── The lost refusal of the literal clause 6(c) (HP-29's class): smaller witnesses and controls. ───────────────

    /// <summary>D1: a NAMED local-only alias of <c>Sel(0)</c> that requires <c>F</c>'s <c>y</c>, returned in a call reference.</summary>
    private const string NestedLocalAlias = """
        Cap(meta r) = r
        F(y) = {
          P = X.Algorithm(5)
          Sel(k) = {
            A = y.M
            if(k == 0, Cap(A(0)), if(k == 1, P, 7))
          }
          Cap(Sel(0))
        }
        B = F({ M(k) = k + 1 }).Algorithm
        X = B(0)

        """;

    /// <summary>D2: a local-only PROPERTY of <c>Sel(0)</c> that requires <c>F</c>'s <c>y</c>, read by a returned callable.</summary>
    private const string NestedLocalProperty = """
        Cap(meta r) = r
        F(y) = {
          P = X.Algorithm(0)
          Sel(k) = {
            Q = y + 1
            Get(j) = Q + j
            if(k == 0, Cap(Get(0)), if(k == 1, P, 7))
          }
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        X = B(0)

        """;

    /// <summary>D4: HP-29's unnamed alias reading only <c>Sel</c>'s own parameter <c>z</c>, which the run supplies.</summary>
    private const string UnnamedAliasOwnInput = """
        Cap(meta r) = r
        Wrap(g) = Cap(g(0))
        F(y) = {
          P = X.Algorithm(5)
          Sel(k, z) = if(k == 0, Wrap({ z.M }), if(k == 1, P, 7))
          Cap(Sel(0, 0))
        }
        B = F(1).Algorithm
        X = B(0, { M(k) = k + 1 })

        """;

    internal static IEnumerable<Witness> All()
    {
        // The lost refusal of the literal clause 6(c) and its controls, every row order.
        foreach (var witness in Orders("D1", "named local alias of an inner call requiring the detached y", NestedLocalAlias, "X.Algorithm(5)", "B(1)"))
            yield return witness with { Group = "DEFECT" };
        foreach (var witness in Orders("D2", "local-only property of an inner call requiring the detached y", NestedLocalProperty, "X.Algorithm(0)", "B(1)"))
            yield return witness with { Group = "DEFECT" };
        foreach (var witness in Orders("D2c", "control: the inner property requires only the inner call's k",
                     NestedLocalProperty.Replace("Q = y + 1", "Q = k + 1", StringComparison.Ordinal), "X.Algorithm(0)", "B(1)"))
            yield return witness with { Group = "DEFECT" };
        foreach (var witness in Orders("D4", "control: an unnamed alias reading only the inner call's own input", UnnamedAliasOwnInput, "X.Algorithm(0)", "B(1, 0)"))
            yield return witness with { Group = "DEFECT" };

        // The review's table (§4.5).
        yield return new("REVIEW", "X-C11", "alias pair, attached first", AliasPair + "B(7), A(5), B(1)\n");
        yield return new("REVIEW", "X-C12", "alias pair, exported reader first", AliasPair + "B(7), B(1), A(5)\n");
        yield return new("REVIEW", "X-C13", "property pair, attached first", PropertyPair + "B(7), V, B(1)\n");
        yield return new("REVIEW", "X-C14", "property pair, exported reader first", PropertyPair + "B(7), B(1), V\n");
        yield return new("REVIEW", "X-C15", "alias pair, P read from outside every call", AliasPair + "A(5), F.P\n");
        yield return new("REVIEW", "X-C16", "property pair, P read from outside every call", PropertyPair + "V, F.P\n");

        // Reconstructions (labelled; the review's probe directory is not tracked).
        var w = HostParentDifferentialCorpus.HeldMemberCallWitness;
        const string wRows = "B(7), A(0), B(1), A(1), B(2)";
        yield return new("RECON", "X-C1", "held call counted by A(1), dot form Box.Mk(5)", w.Replace(wRows, "B(7), A(0), A(1), B(1)", StringComparison.Ordinal));
        yield return new("RECON", "X-C2", "held call counted by A(1), grouped form (Box.Mk)(5)",
            w.Replace(wRows, "B(7), A(0), A(1), B(1)", StringComparison.Ordinal).Replace("Hold(Box.Mk(5))", "Hold((Box.Mk)(5))", StringComparison.Ordinal));
        yield return new("RECON", "C-R2", "held call, B(1) before A(1)", w.Replace(wRows, "B(7), A(0), B(1), A(1)", StringComparison.Ordinal));
        yield return new("RECON", "X-C5", "ticking root alias, attached first", TickingRootAlias + "A(7), B(1), tick()\n");
        yield return new("RECON", "X-C6", "ticking root alias, exported reader first", TickingRootAlias + "B(1), A(7), tick()\n");
        yield return new("RECON", "C-R7", "ticking root alias, no exported reader (assumed reconstruction)", TickingRootAlias + "A(5), B(7), tick()\n");
        yield return new("RECON", "X-C7", "number from a member function, attached first", MemberNumber + "V, B(1)\n");
        yield return new("RECON", "X-C8", "number from a member function, exported reader first", MemberNumber + "B(1), V\n");
        yield return new("RECON", "C-R6", "retained alias, correctly classified", RetainedAlias + "F(1), F(2)\n");

        // New witnesses, every row order.
        foreach (var witness in Orders("N1p", "lazy element of a property entry forced later", LazyElementProperty, "V.count", "B(1)", "V[0]"))
            yield return witness;
        foreach (var witness in Orders("WarmPosition", "the attached and detached readers force the same position", LazyElementProperty, "V[1]", "B(1)"))
            yield return witness;
        var invokingReader = LazyElementProperty.Replace("P = V[1] + 0", "P = V().count", StringComparison.Ordinal);
        foreach (var witness in Orders("InvokePublishes", "a detached fresh call can publish the list before an attached read", invokingReader, "V[1]", "B(1)"))
            yield return witness;
        foreach (var witness in Orders("N1a", "lazy element of an alias cell forced later", LazyElementAlias, "A.count", "B(1)", "A[0]"))
            yield return witness;
        foreach (var witness in Orders("N2a", "returned callable in an alias cell, called later", ReturnedCallableAlias, "A(1)", "B(1)"))
            yield return witness;
        foreach (var witness in Orders("N2p", "returned callable in a property entry, invoked later", ReturnedCallableProperty, "V.Invoke()", "B(1)"))
            yield return witness;
        foreach (var witness in Orders("N3a", "nested detachment", NestedDetachment, "A(5)", "B(1)", "B(7)"))
            yield return witness;
        foreach (var witness in Orders("N3b", "owner entered detached, first demanded attached", OwnerEnteredDetached, "R(5)", "B(7)"))
            yield return witness;
        yield return new("NEW", "N3b-control", "the same alias with its owner entered attached", OwnerEnteredDetached.Replace("R = B(1).Algorithm", "R = H(0).Algorithm", StringComparison.Ordinal) + "R(5), B(7)\n");
        foreach (var witness in Orders("N4p", "recursion through a property entry", RecursionProperty, "V", "B(1)"))
            yield return witness;
        foreach (var witness in Orders("N4a", "recursion through an alias cell", RecursionAlias, "A(5)", "B(1)"))
            yield return witness;
        foreach (var witness in Orders("N5", "failed establishment", FailedEstablishment, "Bad(5)", "B(1)", "B(7)"))
            yield return witness;
        foreach (var witness in Orders("N5v", "failed establishment of a property", FailedEstablishment, "BadValue", "B(2)", "B(7)"))
            yield return witness;
        foreach (var witness in Orders("RetryAlias", "same-state retry of failed alias projection", FailedEstablishment, "Bad(5)", "B(1)"))
            yield return witness with { Group = "RETRY" };
        foreach (var witness in Orders("RetryProperty", "same-state retry of failed property calculation", FailedEstablishment, "BadValue", "B(2)"))
            yield return witness with { Group = "RETRY" };
        foreach (var witness in Orders("N5b", "establishment refused under its owner's detachment", RefusedEstablishment, "R(5)", "B(7)", "tick()"))
            yield return witness;
        foreach (var witness in Orders("N6", "effects on both stores", EffectsBothStores, "A(7)", "V", "B(1)", "tick()"))
            yield return witness;
        foreach (var witness in Orders("N6b", "an invocation's property entry read by two readers", EffectsInvocationEntry, "B(1)", "B(2)", "tick()"))
            yield return witness;
        foreach (var calls in new[] { 1, 2, 4, 8, 16 })
        {
            var label = calls.ToString(System.Globalization.CultureInfo.InvariantCulture);
            yield return new("LOOP", "N7-" + label, "detached reads in a loop", LoopOfDetachments(calls));
            yield return new("LOOP", "N7b-" + label, "local cells reading a run-scoped cell in a loop", LoopOfLocalCells(calls));
            yield return new("LOOP", "N7c-" + label, "exported lazy entries in a loop", LoopOfLazyEntries(calls));
        }
    }

    /// <summary>The witness <paramref name="prefix"/> + rows, once per order of <paramref name="rows"/>, numbered by order.</summary>
    private static IEnumerable<Witness> Orders(string id, string note, string prefix, params string[] rows)
    {
        var index = 0;
        foreach (var order in Permutations(rows))
        {
            index++;
            yield return new("NEW", $"{id}.{index}", note + " — rows " + string.Join(", ", order), prefix + string.Join(", ", order) + "\n");
        }
    }

    private static IEnumerable<string[]> Permutations(string[] items)
    {
        if (items.Length <= 1)
        {
            yield return items;
            yield break;
        }
        for (var i = 0; i < items.Length; i++)
        {
            var rest = items.Where((_, j) => j != i).ToArray();
            foreach (var tail in Permutations(rest))
                yield return [items[i], .. tail];
        }
    }
}

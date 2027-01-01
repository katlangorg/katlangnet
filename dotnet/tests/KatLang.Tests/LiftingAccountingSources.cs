using System;
using System.Linq;
using System.Text;

namespace KatLang.Tests;

internal static class LiftingAccountingSources
{
    private static string Names(int n) =>
        string.Join(", ", Enumerable.Range(0, n).Select(i => $"a{i}"));

    internal static string Enclosed(int n, int m, bool grouped = false)
    {
        var names = Names(n);
        var parameters = grouped ? $"({names})" : names;
        var s = new StringBuilder($"F({parameters}) = a0\nOuter({names}) = {{\n");
        for (var i = 0; i < m; i++)
            s.Append($"  G{i}() = F + {i}\n");
        return s.Append("  a0\n}\n1\n").ToString();
    }

    internal static string Nested(int n, int k, int m)
    {
        var group = $"({Names(n)})";
        var repeated = string.Join(", ", Enumerable.Repeat(group, k));
        var s = new StringBuilder($"F({repeated}) = a0\n");
        for (var i = 0; i < m; i++)
            s.Append($"G{i}({group}) = F\n");
        return s.Append("1\n").ToString();
    }

    // depth >= 1, readers >= 1. Only "singleton" deliberately has a pattern diagnostic.
    internal static string Recovery(int depth, int readers, string shape, bool bare)
    {
        if (depth < 1 || readers < 1)
            throw new ArgumentOutOfRangeException(depth < 1 ? nameof(depth) : nameof(readers));
        var pattern = shape switch
        {
            "flat" => "a0",
            "singleton" => new string('(', depth) + "a0" + new string(')', depth),
            "list" => new string('[', depth) + "a0" + new string(']', depth),
            _ => throw new ArgumentOutOfRangeException(nameof(shape))
        };
        var s = new StringBuilder($"F({pattern}) = a0\n");
        if (!bare) s.Append("Outer(a0) = {\n");
        for (var i = 0; i < readers; i++)
            s.Append(bare ? $"G{i}(a0) = F\n" : $"  G{i}() = F + {i}\n");
        if (!bare) s.Append("  a0\n}\n");
        return s.Append("1\n").ToString();
    }

    internal static string Installed(int n, int m, string variant = "plain")
    {
        var s = new StringBuilder($"F(({Names(n)}), b) = a0\n");
        for (var i = 0; i < m; i++)
        {
            var operand = variant switch
            {
                "plain" => FormattableString.Invariant($"{i}"),
                "same" => "a0",
                "distinct" => $"a{i % n}",
                _ => throw new ArgumentOutOfRangeException(nameof(variant))
            };
            s.Append($"G{i} = F + {operand}\n");
        }
        return s.Append("1\n").ToString();
    }

    internal static string Replay(int n, int m, int k)
    {
        var groups = string.Join(", ", Enumerable.Range(0, n).Select(i => $"(a{i}, b{i})"));
        var s = new StringBuilder($"X(({groups})) = 1\nY(({groups})) = 2\n");
        for (var i = 0; i < m; i++)
        {
            var leaf = i == 0 ? "Y" : "X";
            s.Append($"F{i} = F{(i + 1) % m} + {leaf}\n");
        }
        for (var j = 0; j < k; j++)
        {
            var order = Enumerable.Range(0, m).Select(i => (i + j % m) % m).ToArray();
            if ((j / m) % 2 == 1)
                Array.Reverse(order);
            var a = j % m;
            var b = (int)((7L * j + 1) % m);
            (order[a], order[b]) = (order[b], order[a]);
            var row = string.Join(" + ", order.Select(i => $"F{i}"));
            s.Append($"H{j} = {row}\n");
        }
        return s.Append("1\n").ToString();
    }
}

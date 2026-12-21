using System.Numerics;
using static KatLang.Tests.EvaluatorTestSupport;

namespace KatLang.Tests;

/// <summary>OP-07 and the member inventory of docs/design/math-domain-audit-c73.md.</summary>
public class MathDomainTests
{
    [Fact]
    public void AuditedSignatures_CoverTheRegistryAndRuntimeWrappers()
    {
        var report = Path.Combine(RepoRoot.Find(), "docs", "design", "math-domain-audit-c73.md");
        var audited = File.ReadLines(report)
            .Where(line => line.StartsWith("| `", StringComparison.Ordinal))
            .Select(line => line.Split('|', StringSplitOptions.TrimEntries))
            .ToDictionary(row => row[1].Trim('`'), row => row[2].Trim('`'));
        Assert.Equal(audited.Keys.Order(), BuiltinRegistry.MathMembers.Select(m => m.Name).Order());
        var runtime = BuiltinRegistry.CreateMathAlgorithm(MathAlgorithmFlavor.Runtime);
        foreach (var member in BuiltinRegistry.MathMembers)
        {
            var wrapper = Assert.Single(runtime.Properties, p => p.Name == member.Name).Value;
            var parameters = wrapper.Parameters.Select(p => p.Name).ToArray();
            Assert.Equal(parameters.Length, member.Arity);
            if (member.Name == "Pi")
            {
                Assert.Empty(parameters);
                Assert.Equal(audited[member.Name], member.PreludeAlias);
                Assert.Equal(Decimal128.Pi, member.ConstantValue);
                continue;
            }

            Assert.Equal(audited[member.Name], $"{member.PreludeAlias}({string.Join(", ", parameters)})");
            var native = Assert.IsType<Expr.NativeCall>(Assert.Single(wrapper.Output));
            Assert.Equal(member.Name, native.FnName);
            Assert.Equal(parameters, native.ArgNames);
        }
    }

    private static Decimal128 Number(string source)
    {
        var result = Eval(source);
        Assert.True(result.IsOk, result.IsError ? result.Error.ToString() : null);
        return Assert.Single(result.Value);
    }

    [Theory]
    [InlineData("open Math\nLog(1, -0.00)")]
    [InlineData("1.log(0)")]
    [InlineData("L = Math.Log\nL(1, 0)")]
    [InlineData("reduce([1], log, 0)")]
    [InlineData("reduce([1], Math.Log, -0)")]
    [InlineData("log(1, exp(20000))")]
    [InlineData("Math.Log(1.00, Math.Exp(20000))")]
    [InlineData("open Math\nLog(1, Exp(20000))")]
    [InlineData("1.log(exp(20000))")]
    [InlineData("L = Math.Log\nL(1, exp(20000))")]
    [InlineData("reduce([1], log, exp(20000))")]
    [InlineData("log(2, exp(20000))")]
    [InlineData("log(0, exp(20000))")]
    [InlineData("log(1, -exp(20000))")]
    [InlineData("log(1, sqrt(-1))")]
    [InlineData("atan2(sqrt(-1), sqrt(-1))")]
    [InlineData("Math.Atan2(sqrt(-1), sqrt(-1))")]
    [InlineData("log(-1, 0.5)")]
    [InlineData("log(-exp(20000), 2)")]
    [InlineData("sqrt(-1e-6176)")]
    [InlineData("Math.Sqrt(-exp(20000))")]
    [InlineData("asin(1 + 1e-33)")]
    [InlineData("Math.Asin(-1 - 1e-33)")]
    [InlineData("acos(-1 - 1e-33)")]
    [InlineData("Math.Acos(1 + 1e-33)")]
    [InlineData("ln(-1e-6176)")]
    [InlineData("lg(-1e-6176)")]
    [InlineData("(-2) ^ 0.5")]
    [InlineData("pow(-1, 0.5)")]
    [InlineData("Math.Pow(-1.01, -0.5)")]
    [InlineData("pow(-1e-6176, 1e-6176)")]
    [InlineData("sign(sqrt(-1))")]
    public void DomainViolations_GiveNaN(string source)
        => Assert.True(Decimal128.IsNaN(Number(source)), source);

    // OP-07 names no value for these special inputs. It requires only a number, never an error.
    [Theory]
    [InlineData("abs(sqrt(-1))")]
    [InlineData("ceil(-exp(20000))")]
    [InlineData("round(exp(20000), 2)")]
    [InlineData("sign(-exp(20000))")]
    [InlineData("exp(sqrt(-1))")]
    [InlineData("pow(-exp(20000), 0.5)")]
    [InlineData("lg(exp(20000))")]
    [InlineData("log(exp(20000), 2)")]
    [InlineData("sin(exp(20000))")]
    [InlineData("Math.Cos(-exp(20000))")]
    [InlineData("tan(sqrt(-1))")]
    [InlineData("atan(-exp(20000))")]
    public void UnnamedSpecialResults_AreStillNumbers(string source)
        => _ = Number(source);

    [Fact]
    public void InvalidBaseResult_UsesNumericEquality()
    {
        AssertEvalBool("log(1, 0) == 0", false);
        AssertEvalBool("log(1, 0) == sqrt(-1)", true);
    }

    [Theory]
    [InlineData("ln(0)", false)]
    [InlineData("ln(-0)", false)]
    [InlineData("lg(0)", false)]
    [InlineData("lg(-0)", false)]
    [InlineData("log(0, 0.5)", true)]
    [InlineData("log(-0, 0.5)", true)]
    [InlineData("log(0, 2)", false)]
    [InlineData("log(-0, 2)", false)]
    [InlineData("1e6144 * 10", true)]
    [InlineData("-1e6144 * 10", false)]
    [InlineData("9e6144 + 9e6144", true)]
    [InlineData("-9e6144 - 9e6144", false)]
    [InlineData("9e6144 / 0.1", true)]
    [InlineData("-9e6144 div 0.1", false)]
    [InlineData("sum([-9e6144, -9e6144])", false)]
    [InlineData("exp(20000)", true)]
    [InlineData("Math.Exp(20000)", true)]
    [InlineData("(-10) ^ 6145", false)]
    [InlineData("pow(-0.1, -6145)", false)]
    [InlineData("Math.Pow(10, 6145.5)", true)]
    [InlineData("(-2) ^ 10000000000000000001", false)]
    [InlineData("pow(1.001, 1e30)", true)]
    public void PolesAndOverflow_KeepTheInfinitySign(string source, bool positive)
        => Assert.Equal(positive ? Decimal128.PositiveInfinity : Decimal128.NegativeInfinity, Number(source));

    [Fact]
    public void ArithmeticOverflow_RespectsTheSingleRoundingOfOp05()
    {
        const string max = "9.999999999999999999999999999999999e6144";
        Assert.Equal(Decimal128.MaxValue, Number($"{max} + 1"));
        Assert.Equal(Decimal128.PositiveInfinity, Number($"{max} + 5e6110"));
        Assert.Equal(Decimal128.NegativeInfinity, Number($"-{max} - 5e6110"));
    }

    [Theory]
    [InlineData("log(1, 0.5)", true)]
    [InlineData("log(1, 2)", false)]
    [InlineData("sqrt(-0)", true)]
    [InlineData("asin(-0)", true)]
    [InlineData("acos(1 + 1e-34)", false)]
    public void ZeroResults_KeepTheirSigns(string source, bool negative)
    {
        var actual = Number(source);
        Assert.Equal(Decimal128.Zero, actual);
        Assert.Equal(negative, Decimal128.IsNegative(actual));
    }

    // Columns are x = +0, -0, positive finite, negative finite, +∞, -∞.
    // Magnitudes are in units of π/4. Both signs of y select the same
    // magnitude and opposite signs, including for a zero result.
    [Theory]
    [InlineData("0", 0, 4, 0, 4, 0, 4)]
    [InlineData("2", 2, 2, 1, 3, 0, 4)]
    [InlineData("exp(20000)", 2, 2, 2, 2, 1, 3)]
    public void Atan2_SignedQuadrants(string magnitude, params int[] quartersOfPi)
    {
        string[] columns = ["0", "-0", "2", "-2", "exp(20000)", "-exp(20000)"];
        Assert.Equal(columns.Length, quartersOfPi.Length);
        foreach (var function in new[] { "atan2", "Math.Atan2" })
        foreach (var negative in new[] { false, true })
        {
            var y = negative ? "-" + magnitude : magnitude;
            for (var i = 0; i < columns.Length; i++)
            {
                var source = $"{function}({y}, {columns[i]})";
                if (quartersOfPi[i] == 0)
                {
                    var actual = Number(source);
                    Assert.Equal(Decimal128.Zero, actual);
                    Assert.Equal(negative, Decimal128.IsNegative(actual));
                }
                else
                    AssertEvalApprox(source, (negative ? -KatPi : KatPi) * quartersOfPi[i] / 4, decimalPlaces: 32);
            }
            Assert.True(Decimal128.IsNaN(Number($"{function}({y}, sqrt(-1))")));
            Assert.True(Decimal128.IsNaN(Number($"{function}(sqrt(-1), {y})")));
        }
    }

    [Theory]
    [InlineData("log('bad', 1 / 0)")]
    [InlineData("Math.Log(-1, 'bad')")]
    public void Log_ArgumentTypeErrorsHaveNoCollectionItemDetail(string source)
    {
        var mismatch = Assert.IsType<EvalError.TypeMismatch>(Innermost(Eval(source).Error));
        Assert.Null(mismatch.NumericItem);
    }

    [Fact]
    public void DomainResults_RespectOperandAndControlErrors()
    {
        Assert.IsType<EvalError.DivByZero>(Innermost(Eval("log(-1, 1 / 0)").Error));
        Assert.IsType<EvalError.DivByZero>(Innermost(Eval("0 / 0").Error));
        Assert.IsType<EvalError.IllegalInEval>(Innermost(Eval("0 ^ -1").Error));
        Assert.IsType<EvalError.IllegalInEval>(Innermost(Eval("round(sqrt(-1), ln(0))").Error));
        Assert.Equal(Decimal128.One, Number("0 ^ 0"));
        Assert.Equal(Decimal128.One, Number("sqrt(-1) ^ 0"));
        Assert.Equal((Decimal128)3, Number("log(8, 2)"));
    }
}

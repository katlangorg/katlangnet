using System.Text.Json;

namespace KatLang.Formatting.PublicApi.Tests;

public class NumericItemPublicContractTests
{
    private const string ExampleProgram = "sum([10, 20, 'hello', 40])";
    private const string ExampleJson = """{"code":"TypeMismatch","builtin":"sum","itemIndex":2,"expectedKind":"Number","actualKind":"String"}""";

    [Fact]
    public void ProjectOnlyTheFiveFieldsFromThePublicError()
    {
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(ExampleProgram));
        var error = Assert.Single(failure.Errors);
        var mismatch = Assert.IsType<EvalError.TypeMismatch>(error.InnermostEvalError);
        var item = Assert.IsType<NumericItemDetail>(mismatch.NumericItem);
        var json = JsonSerializer.Serialize(new
        {
            code = error.Code.ToString(),
            builtin = item.Builtin.ToString(),
            itemIndex = item.ItemIndex,
            expectedKind = item.ExpectedKind.ToString(),
            actualKind = item.ActualKind.ToString()
        });
        Assert.Equal(ExampleJson, json);
        Assert.NotNull(error.Span);
        Assert.IsType<EvalError.WithContext>(error.Source);
        Assert.Same(mismatch, error.InnermostEvalError);
    }

    /// <summary>
    /// The guide (<c>docs/dotnet.md</c> § Identifying an invalid numeric collection item) shows this
    /// projection: its <c>c#</c> fence compiles in <c>HostApiContractTests</c>, and it claims this output.
    /// </summary>
    [Fact]
    public void GuideShowsThisProgramAndItsJson()
    {
        var guide = File.ReadAllText(Path.Combine(RepoRoot.Find(), "docs", "dotnet.md")).ReplaceLineEndings("\n");
        var start = guide.IndexOf("### Identifying an invalid numeric collection item\n", StringComparison.Ordinal);
        Assert.True(start >= 0, "The guide keeps its numeric item section.");
        var end = guide.IndexOf("\n### ", start, StringComparison.Ordinal);
        var section = end < 0 ? guide[start..] : guide[start..end];
        Assert.Contains($"```c#\nusing KatLang;\nusing System.Text.Json;\n\nvar run = KatLangEngine.Run(\"{ExampleProgram}\");\n", section, StringComparison.Ordinal);
        Assert.Contains($"```json\n{ExampleJson}\n```", section, StringComparison.Ordinal);
    }

    [Fact]
    public void RecordCopiesRetainValueDetailAndTheSingleMessagePattern()
    {
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("sum('hello')"));
        var error = Assert.Single(failure.Errors);
        var mismatch = Assert.IsType<EvalError.TypeMismatch>(error.InnermostEvalError);
        mismatch.Deconstruct(out var message);
        Assert.Equal(mismatch.Message, message);
        Assert.True(error.InnermostEvalError is EvalError.TypeMismatch(var text) && text == message);

        var copy = mismatch with { };
        Assert.Same(mismatch.NumericItem, copy.NumericItem);
        Assert.Equal(mismatch, copy);
        Assert.Equal(mismatch.GetHashCode(), copy.GetHashCode());
        Assert.Contains("NumericItem = NumericItemDetail", copy.ToString(), StringComparison.Ordinal);

        var generic = new EvalError.TypeMismatch(message) { Span = mismatch.Span };
        Assert.Null(generic.NumericItem);
        Assert.NotEqual(generic, mismatch);
        Assert.Contains("NumericItem = ", generic.ToString(), StringComparison.Ordinal);
        Assert.Contains(message, error.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void CompletingAndReadingTheFailureNeverRepeatsAnEffect()
    {
        var calls = 0;
        var options = new RunOptions
        {
            HostOperations = HostOperations.Create(HostOperation.Create("observe", (_, _) =>
            {
                calls++;
                return new Result.Str("bad");
            }))
        };
        var failure = Assert.IsType<RunResult.EvalFailure>(
            KatLangEngine.Run("sum([1, observe(), observe()])", options));
        Assert.Equal(2, calls);
        var error = Assert.Single(failure.Errors);
        for (var read = 0; read < 2; read++)
        {
            var mismatch = Assert.IsType<EvalError.TypeMismatch>(error.InnermostEvalError);
            Assert.True(mismatch.NumericItem is
                { Builtin: BuiltinId.sum, ItemIndex: 1, ExpectedKind: KatLangValueKind.Number, ActualKind: KatLangValueKind.String });
        }
        Assert.Equal(2, calls);
    }

    [Theory]
    [InlineData("sum([1, 'bad', 1 / 0])", KatLangErrorCode.DivisionByZero)]
    [InlineData("avg([])", KatLangErrorCode.IllegalInEval)]
    [InlineData("sum(1, 2)", KatLangErrorCode.ArityMismatch)]
    [InlineData("if(1, 2, 3)", KatLangErrorCode.TypeMismatch)]
    [InlineData("sum(x) = if(x, 2, 3)\nsum(1)", KatLangErrorCode.TypeMismatch)]
    [InlineData("Capture(meta op) = op\nF(a) = 0\nR = Capture(F(1 / 0))\nsum(R.Arguments)", KatLangErrorCode.TypeMismatch)]
    public async Task EarlierOrUnrelatedFailuresHaveNoItem(string source, KatLangErrorCode code)
    {
        foreach (var run in new[] { KatLangEngine.Run(source), await KatLangEngine.RunAsync(source) })
        {
            var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(run).Errors);
            Assert.Equal(code, error.Code);
            Assert.NotNull(error.InnermostEvalError);
            if (code == KatLangErrorCode.TypeMismatch)
                Assert.Null(Assert.IsType<EvalError.TypeMismatch>(error.InnermostEvalError).NumericItem);
            else
                Assert.IsNotType<EvalError.TypeMismatch>(error.InnermostEvalError);
        }
    }
}

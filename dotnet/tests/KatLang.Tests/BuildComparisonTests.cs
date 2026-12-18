using System.Text.Json;

namespace KatLang.Tests;

public sealed class BuildComparisonTests
{
    [Fact]
    public void RepeatedRunsAgreeAndAChangeNamesTheInputAndField()
    {
        const string ok = "1 + 2";
        const string error = "1 / 0";
        SourceProvenance.ParseValid(ok);
        SourceProvenance.ParseValid(error);
        var plan = new[]
        {
            ComparisonJob.Create("plain/sum", ok),
            ComparisonJob.Create("plain/error", error),
            ComparisonJob.Create("plain/recovery", "x = ("),
            ComparisonInputs.Forms("open", "open 'https://m.test/other.kat'\n1",
                ["wrapped"], TextWriter.Null).Single(),
        }.Select(job => JsonSerializer.Serialize(job)).ToArray();

        var before = Run(plan);
        var after = Run(plan);
        using var differences = new StringWriter();
        Assert.Equal(0, Compare(before, after));
        Assert.Empty(differences.ToString());

        var lines = after.Split(Environment.NewLine);
        var sum = JsonSerializer.Deserialize<Comparison.Row>(lines[1])!;
        Assert.Equal("1", sum.Fields["public.emittedCount"]);
        Assert.Equal("n1:3", sum.Fields["sync.value"]);
        var failure = JsonSerializer.Deserialize<Comparison.Row>(lines[2])!;
        Assert.Equal(nameof(EvalError.DivByZero), failure.Fields["async.error.type"]);
        Assert.Contains("diagnostic[0].code", JsonSerializer.Deserialize<Comparison.Row>(lines[3])!.Fields.Keys);
        Assert.Equal("2", JsonSerializer.Deserialize<Comparison.Row>(lines[4])!.Fields["publicAsync.fetches"]);

        sum.Fields["sync.value"] = "n1:4";
        lines[1] = JsonSerializer.Serialize(sum);
        Assert.Equal(1, Compare(before, string.Join(Environment.NewLine, lines)));
        using var diffDoc = JsonDocument.Parse(differences.ToString().Trim());
        Assert.Equal("plain/sum", diffDoc.RootElement.GetProperty("Id").GetString());
        Assert.Equal("sync.value", diffDoc.RootElement.GetProperty("field").GetString());
        Assert.Equal("n1:3", diffDoc.RootElement.GetProperty("before").GetString());
        Assert.Equal("n1:4", diffDoc.RootElement.GetProperty("after").GetString());

        int Compare(string a, string b) => Comparison.Compare(plan, new StringReader(a), new StringReader(b), differences);
    }

    [Fact]
    public void PartialOrMismatchedCoverageIsNotComparableEvenIfBothRunsAgree()
    {
        var job = ComparisonJob.Create("plain/one", SourceProvenance.ParseValid("1").Source);
        var plan = new[] { JsonSerializer.Serialize(job) };
        var complete = Run(plan);
        var truncated = complete[..complete.IndexOf("complete 1", StringComparison.Ordinal)];
        Assert.Throws<InvalidDataException>(() => Compare(complete, truncated));
        Assert.Throws<InvalidDataException>(() => Compare(truncated, truncated));
        Assert.Throws<InvalidDataException>(() => Compare(complete, complete + "extra"));
        var lines = complete.Split(Environment.NewLine);
        var truncatedRow = string.Join(Environment.NewLine, [lines[0], lines[1][..20]]);
        Assert.Throws<InvalidDataException>(() => Compare(complete, truncatedRow));
        var differentSchema = string.Join(Environment.NewLine, ["OtherCounter:Int32", .. lines[1..]]);
        Assert.Throws<InvalidDataException>(() => Compare(differentSchema, complete));
        var changed = Run([JsonSerializer.Serialize(ComparisonJob.Create(job.Id, SourceProvenance.ParseValid("2").Source))]);
        Assert.Throws<InvalidDataException>(() => Compare(complete, changed));
        Assert.Throws<InvalidDataException>(() => Compare(changed, changed));

        int Compare(string a, string b) => Comparison.Compare(plan, new StringReader(a), new StringReader(b), TextWriter.Null);
    }

    [Fact]
    public void FormsRecordOmissionsAndHandleLeadingCommentsAndOversizedSource()
    {
        using var omissions = new StringWriter();
        var plainJobs = ComparisonInputs.Forms("plain-only", SourceProvenance.ParseValid("1").Source,
            ["module"], omissions).ToArray();
        Assert.Empty(plainJobs);
        using (var omissionDoc = JsonDocument.Parse(omissions.ToString().Trim()))
        {
            Assert.Equal("plain-only", omissionDoc.RootElement.GetProperty("id").GetString());
            Assert.Contains("module:", omissionDoc.RootElement.GetProperty("reason").GetString());
        }

        var commentOpen = ComparisonInputs.Forms("comment-open", "# lead\nopen 'https://m.test/other.kat'\n1",
            ["wrapped"], TextWriter.Null).Single();
        Assert.Contains("open 'https://m.test/lib.kat',  'https://m.test/other.kat'", commentOpen.Source);

        using var oversizedOmissions = new StringWriter();
        var oversized = new string('1', SourceProcessingLimits.MaxSupportedSourceLength + 1);
        var oversizedJobs = ComparisonInputs.Forms("oversized", oversized,
            ["plain", "module", "wrapped"], oversizedOmissions).ToArray();
        Assert.Equal(["plain/oversized", "wrapped/oversized"], oversizedJobs.Select(static j => j.Id));
        Assert.Contains("MaxSupportedSourceLength", oversizedOmissions.ToString());
    }

    private static string Run(string[] plan)
    {
        using var writer = new StringWriter();
        Comparison.Run(plan, writer);
        return writer.ToString();
    }
}

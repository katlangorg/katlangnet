using System.Globalization;
using KatLang.Tests;

CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
ThreadPool.SetMinThreads(256, 256);
try
{
    var output = args[1];
    var plan = Path.Combine(output, "jobs.jsonl");
    string Report(string side) => Path.Combine(output, side + ".jsonl");
    switch (args[0])
    {
        case "plan":
            using (var jobs = File.CreateText(plan))
            using (var omissions = File.CreateText(Report("omissions")))
                ComparisonInputs.Write(args[2], args[3..], jobs, omissions);
            return 0;
        case "run":
            using (var results = File.CreateText(Report(args[2])))
                Comparison.Run(File.ReadLines(plan), results);
            return 0;
        case "compare":
            using (var before = File.OpenText(Report("before")))
            using (var after = File.OpenText(Report("after")))
            using (var differences = File.CreateText(Report("differences")))
            {
                var changes = Comparison.Compare(File.ReadLines(plan), before, after, differences);
                Console.WriteLine($"{changes} field differences");
                return changes > 0 ? 1 : 0;
            }
        default: throw new ArgumentException(args[0]);
    }
}
catch (Exception error)
{
    Console.Error.WriteLine(error);
    return 2;
}

using System.Text.Json;

namespace KatLang.Tests;

internal static class Comparison
{
    internal sealed record Row(string Id, string InputHash, Dictionary<string, string> Fields);

    // Keep only one batch live. Worker completion order never determines file order.
    internal static void Run(IEnumerable<string> plan, TextWriter output)
    {
        output.WriteLine(Measurement.Schema);
        var count = 0;
        foreach (var batch in plan.Chunk(1024))
        {
            var results = new string[batch.Length];
            var next = -1;
            Exception? failure = null;
            void Work()
            {
                int i;
                while (Volatile.Read(ref failure) is null && (i = Interlocked.Increment(ref next)) < batch.Length)
                {
                    ComparisonJob? job = null;
                    try
                    {
                        job = JsonSerializer.Deserialize<ComparisonJob>(batch[i])!;
                        var fields = new Measurement().Observe(job);
                        results[i] = JsonSerializer.Serialize(new Row(job.Id, Measurement.Hash(batch[i]), fields));
                    }
                    catch (Exception ex)
                    {
                        Interlocked.CompareExchange(ref failure, new InvalidDataException(job?.Id ?? $"Job {count + i}", ex), null);
                    }
                }
            }

            var workers = new Thread[Math.Min(Math.Min(Environment.ProcessorCount, 8), batch.Length)];
            for (var i = 0; i < workers.Length; i++)
            {
                workers[i] = new Thread(Work, 64 * 1024 * 1024);
                workers[i].Start();
            }
            foreach (var worker in workers) worker.Join();
            if (failure != null) throw failure;
            foreach (var row in results) output.WriteLine(row);
            count += results.Length;
        }

        output.WriteLine($"complete {count}");
    }

    // A nonzero process exit is refused by the launcher before this check. Also require both
    // completed streams to match the independent plan, even if they ended at the same row.
    internal static int Compare(IEnumerable<string> plan, TextReader before, TextReader after, TextWriter differences)
    {
        if (before.ReadLine() != Measurement.Schema || after.ReadLine() != Measurement.Schema)
            throw new InvalidDataException("Missing or incompatible budget counter schema.");

        var seen = new HashSet<string>(StringComparer.Ordinal);
        var changes = 0;
        foreach (var line in plan)
        {
            ComparisonJob job;
            try
            {
                job = JsonSerializer.Deserialize<ComparisonJob>(line)
                    ?? throw new InvalidDataException("Invalid plan entry.");
            }
            catch (JsonException ex)
            {
                throw new InvalidDataException("Invalid plan entry.", ex);
            }

            if (job.Id is null) throw new InvalidDataException("Invalid plan entry.");
            if (!seen.Add(job.Id)) throw new InvalidDataException($"Duplicate job {job.Id}");
            var hash = Measurement.Hash(line);
            var left = Read(before);
            var right = Read(after);
            foreach (var field in left.Keys.Union(right.Keys).OrderBy(static f => f, StringComparer.Ordinal))
            {
                if (left.GetValueOrDefault(field) == right.GetValueOrDefault(field)) continue;
                differences.WriteLine(JsonSerializer.Serialize(new
                {
                    job.Id, field, before = left.GetValueOrDefault(field), after = right.GetValueOrDefault(field),
                }));
                changes++;
            }

            Dictionary<string, string> Read(TextReader reader)
            {
                var raw = reader.ReadLine();
                if (raw != null && raw.StartsWith('{'))
                {
                    Row? row;
                    try
                    {
                        row = JsonSerializer.Deserialize<Row>(raw);
                    }
                    catch (JsonException ex)
                    {
                        throw new InvalidDataException($"Incomplete or different input at {job.Id}", ex);
                    }

                    if (row is { Fields: not null } && row.Id == job.Id && row.InputHash == hash
                        && row.Fields.ContainsKey("parse.hasErrors"))
                        return row.Fields;
                }

                throw new InvalidDataException($"Incomplete or different input at {job.Id}");
            }
        }

        foreach (var reader in new[] { before, after })
            if (seen.Count == 0 || reader.ReadLine() != $"complete {seen.Count}" || reader.ReadLine() != null)
                throw new InvalidDataException($"Expected exactly {seen.Count} completed jobs.");

        return changes;
    }
}

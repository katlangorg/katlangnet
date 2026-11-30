// The limits experiment's check on the UNMODIFIED library: each argument is a directory holding main.kat and its
// modules (name.kat for load('https://modules.example/name.kat')), written by the probe's limits-export command.
// Only the public API is used: KatLangEngine.RunAsync with a downloader that reads the directory. One line per
// program: the kind of result, and for a failure every error's code and message.
using KatLang;

long? bytes = args is ["--bytes", var envelope, ..] ? long.Parse(envelope) : null;
foreach (var folder in bytes.HasValue ? args[2..] : args)
{
    var source = File.ReadAllText(Path.Combine(folder, "main.kat"));
    var options = new RunOptions
    {
        AllowedHosts = ["modules.example"],
        SourceProcessingLimits = bytes is { } value ? new() { MaxStaticStructureBytes = value } : null,
        DownloadCode = (url, _) => ValueTask.FromResult(File.ReadAllText(Path.Combine(folder, Path.GetFileName(new Uri(url).AbsolutePath)))),
    };
    static string Errors(IReadOnlyList<KatLangError> errors)
        => string.Join(" | ", errors.Select(static error => $"{error.Code} at {(error.Span is { } span ? span.ToString() : "no position")}: {error.Message}"));
    var result = await KatLangEngine.RunAsync(source, options);
    Console.WriteLine(Path.GetFileName(Path.TrimEndingDirectorySeparator(folder)) + ": " + result switch
    {
        RunResult.Success success => "Success " + success.ToDisplayString().ReplaceLineEndings(" "),
        RunResult.EvalFailure failure => "EvalFailure " + Errors(failure.Errors),
        RunResult.ParseFailure failure => "ParseFailure " + Errors(failure.Errors),
        _ => result.GetType().Name,
    });
}

namespace KatLang.Tests.Infrastructure;

/// <summary>
/// PowerShell 7 (<c>pwsh</c>) for the tests that launch it: the one place a test looks for it. The repository's scripts
/// run under PowerShell 7, and a test that runs one (<see cref="LeanMutationRunnerCaseLabelTests"/>) cannot check
/// anything without it, so a missing <c>pwsh</c> fails such a test and never skips it. The executable is the first of:
/// <list type="number">
/// <item><see cref="OverrideVariable"/>, the full path of the executable;</item>
/// <item>the first <c>PATH</c> directory that holds it;</item>
/// <item>the first of the standard installation folders (<see cref="StandardFolders"/>) that holds it.</item>
/// </list>
/// When none has it, the failure names all three ways. A shell without <c>pwsh</c> on <c>PATH</c> (Git Bash on Windows,
/// for example) sets the override for the <c>dotnet test</c> process (docs/testing-and-validation.md, § Commands).
/// </summary>
internal static class PowerShell7
{
    /// <summary>The environment variable that names the PowerShell 7 executable by its full path.</summary>
    public const string OverrideVariable = "KATLANG_PWSH";

    private static readonly Lazy<string> s_executable = new(() => Resolve(
        Environment.GetEnvironmentVariable(OverrideVariable),
        Environment.GetEnvironmentVariable("PATH"),
        StandardFolders()));

    /// <summary>
    /// The full path of the PowerShell 7 executable, resolved once per test process. Throws, naming the three ways, when
    /// no way finds it.
    /// </summary>
    public static string Executable => s_executable.Value;

    /// <summary>The executable's file name on this platform.</summary>
    public static string FileName => OperatingSystem.IsWindows() ? "pwsh.exe" : "pwsh";

    /// <summary>
    /// The folders that PowerShell 7's own installers and package managers install the executable into, in the order
    /// they are searched after <c>PATH</c>. On Windows these are the stable and preview installs in Program Files, the
    /// Microsoft Store's app alias folder and the folder of .NET global tools. On Linux and macOS they are the package
    /// folders and the link folders their packages fill, the snap and Homebrew folders and the folder of .NET global tools.
    /// A folder whose base the system does not report (no user profile, for example) is left out.
    /// </summary>
    public static IReadOnlyList<string> StandardFolders()
    {
        var home = Environment.GetFolderPath(Environment.SpecialFolder.UserProfile);
        string[] folders;
        if (OperatingSystem.IsWindows())
        {
            var programFiles = Environment.GetFolderPath(Environment.SpecialFolder.ProgramFiles);
            var localApplicationData = Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData);
            folders =
            [
                Path.Combine(programFiles, "PowerShell", "7"),
                Path.Combine(programFiles, "PowerShell", "7-preview"),
                Path.Combine(localApplicationData, "Microsoft", "WindowsApps"),
                Path.Combine(home, ".dotnet", "tools"),
            ];
        }
        else
        {
            folders =
            [
                "/opt/microsoft/powershell/7",
                "/usr/local/microsoft/powershell/7",
                "/usr/bin",
                "/usr/local/bin",
                "/snap/bin",
                "/opt/homebrew/bin",
                Path.Combine(home, ".dotnet", "tools"),
            ];
        }

        return [.. folders.Where(static folder => Path.IsPathFullyQualified(folder))];
    }

    /// <summary>
    /// The resolution itself, over the given override value, <c>PATH</c> value and standard folders (see the class
    /// summary). A blank override counts as unset. Returns a full path or throws <see cref="InvalidOperationException"/>.
    /// </summary>
    internal static string Resolve(string? overrideValue, string? path, IReadOnlyList<string> standardFolders)
    {
        var named = overrideValue?.Trim().Trim('"');
        if (!string.IsNullOrEmpty(named) && Path.IsPathFullyQualified(named) && IsExecutableFile(named))
            return Path.GetFullPath(named);

        foreach (var directory in (path ?? "").Split(Path.PathSeparator, StringSplitOptions.RemoveEmptyEntries))
        {
            if (Find(directory.Trim().Trim('"')) is { } onPath)
                return onPath;
        }

        foreach (var folder in standardFolders)
        {
            if (Find(folder) is { } installed)
                return installed;
        }

        var overrideStatus = string.IsNullOrWhiteSpace(overrideValue) ? "unset" : overrideValue;
        throw new InvalidOperationException(
            $"PowerShell 7 ({FileName}) was not found. Checked {OverrideVariable} ({overrideStatus}), PATH, " +
            $"and the standard installation folders ({string.Join("; ", standardFolders)}). " +
            $"Set {OverrideVariable} to the full path of {FileName} or install PowerShell 7.");
    }

    private static string? Find(string directory)
    {
        if (directory.Length == 0)
            return null;

        try
        {
            var candidate = Path.Combine(directory, FileName);
            return IsExecutableFile(candidate) ? Path.GetFullPath(candidate) : null;
        }
        catch (ArgumentException)
        {
            return null;
        }
    }

    private static bool IsExecutableFile(string path)
    {
        if (!File.Exists(path))
            return false;
        if (OperatingSystem.IsWindows())
            return true;

        const UnixFileMode execute = UnixFileMode.UserExecute | UnixFileMode.GroupExecute | UnixFileMode.OtherExecute;
        return (File.GetUnixFileMode(path) & execute) != 0;
    }
}

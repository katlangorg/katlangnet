namespace KatLang.Tests.Infrastructure;

/// <summary>
/// How <see cref="PowerShell7"/> finds PowerShell 7, over scratch folders that each hold an empty file named like the
/// executable or nothing. The override comes first, then the <c>PATH</c> directories in order, then the standard
/// installation folders in order. With none of the three, the failure names each way.
/// </summary>
public class PowerShell7Tests
{
    [Fact]
    public void TheOverride_ComesBeforePath_AndPathBeforeTheStandardFolders()
    {
        using var folders = new ScratchFolders("override", "empty", "path", "standard");
        var overridden = folders.Executable("override");
        var onPath = folders.Executable("path");
        var installed = folders.Executable("standard");
        var path = folders.PathValue("empty", "path");
        string[] standard = [folders["empty"], folders["standard"]];

        Assert.Equal(overridden, PowerShell7.Resolve(overridden, path, standard));
        Assert.Equal(onPath, PowerShell7.Resolve(null, path, standard));
        // A blank override is unset.
        Assert.Equal(onPath, PowerShell7.Resolve(" ", path, standard));
        Assert.Equal(installed, PowerShell7.Resolve(null, folders.PathValue("empty"), standard));
        Assert.Equal(installed, PowerShell7.Resolve(null, null, standard));
    }

    [Fact]
    public void PathDirectoriesAndStandardFolders_AreSearchedInTheirOwnOrder()
    {
        using var folders = new ScratchFolders("empty", "first", "second", "quoted");
        var first = folders.Executable("first");
        var second = folders.Executable("second");
        var quoted = folders.Executable("quoted");

        Assert.Equal(first, PowerShell7.Resolve(null, folders.PathValue("empty", "first", "second"), []));
        Assert.Equal(second, PowerShell7.Resolve(null, folders.PathValue("empty", "second", "first"), []));
        Assert.Equal(quoted, PowerShell7.Resolve(null, $"\"{folders["quoted"]}\"", []));
        Assert.Equal(second, PowerShell7.Resolve(null, folders.PathValue("empty"), [folders["empty"], folders["second"], folders["first"]]));
    }

    [Fact]
    public void AnOverrideThatNamesNoExecutable_FallsBackInOrder()
    {
        using var folders = new ScratchFolders("path", "standard");
        var onPath = folders.Executable("path");
        var installed = folders.Executable("standard");

        // A missing file, and the folder that holds the executable instead of the executable itself.
        foreach (var named in new[] { Path.Combine(folders["path"], "missing-" + PowerShell7.FileName), folders["path"] })
        {
            Assert.Equal(onPath, PowerShell7.Resolve(named, folders.PathValue("path"), [folders["standard"]]));
            Assert.Equal(installed, PowerShell7.Resolve(named, null, [folders["standard"]]));
        }

        if (!OperatingSystem.IsWindows())
        {
            File.SetUnixFileMode(onPath, UnixFileMode.UserRead);
            Assert.Equal(installed, PowerShell7.Resolve(onPath, folders.PathValue("path"), [folders["standard"]]));
        }
    }

    [Theory]
    [InlineData(null)]
    [InlineData("missing-tool")]
    public void WithoutPowerShell7_TheFailureNamesTheOverride_Path_AndEveryStandardFolder(string? named)
    {
        using var folders = new ScratchFolders("path", "first", "second");
        string[] standard = [folders["first"], folders["second"]];

        var missing = Assert.Throws<InvalidOperationException>(() => PowerShell7.Resolve(named, folders.PathValue("path"), standard));
        Assert.Contains($"PowerShell 7 ({PowerShell7.FileName}) was not found.", missing.Message, StringComparison.Ordinal);
        Assert.Contains($"{PowerShell7.OverrideVariable} ({named ?? "unset"})", missing.Message, StringComparison.Ordinal);
        Assert.Contains("PATH", missing.Message, StringComparison.Ordinal);
        Assert.Contains($"standard installation folders ({string.Join("; ", standard)})", missing.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void TheStandardFolders_AreDistinctFullPaths()
    {
        var folders = PowerShell7.StandardFolders();
        Assert.NotEmpty(folders);
        Assert.All(folders, folder => Assert.True(Path.IsPathFullyQualified(folder), folder));
        Assert.Equal(folders.Count, folders.Distinct(StringComparer.OrdinalIgnoreCase).Count());
    }

    // A scratch root with one empty folder per name.
    private sealed class ScratchFolders : IDisposable
    {
        private readonly string _root = Path.Combine(Path.GetTempPath(), $"katlang pwsh lookup {Guid.NewGuid():N}");

        public ScratchFolders(params string[] names)
        {
            foreach (var name in names)
                Directory.CreateDirectory(this[name]);
        }

        public string this[string name] => Path.Combine(_root, name);

        // Puts an empty file named like the executable into the folder and returns its full path.
        public string Executable(string name)
        {
            var file = Path.Combine(this[name], PowerShell7.FileName);
            File.WriteAllBytes(file, []);
            if (!OperatingSystem.IsWindows())
                File.SetUnixFileMode(file, UnixFileMode.UserRead | UnixFileMode.UserExecute);
            return file;
        }

        // A PATH value listing the folders in order.
        public string PathValue(params string[] names) => string.Join(Path.PathSeparator, names.Select(name => this[name]));

        public void Dispose()
        {
            try
            {
                Directory.Delete(_root, recursive: true);
            }
            catch (IOException)
            {
            }
            catch (UnauthorizedAccessException)
            {
            }
        }
    }
}

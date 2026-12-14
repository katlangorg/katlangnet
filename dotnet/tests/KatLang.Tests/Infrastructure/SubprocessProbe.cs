using System.Diagnostics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.ExceptionServices;
using Xunit;
using Xunit.Abstractions;

namespace KatLang.TestInfrastructure;

/// <summary>
/// Fresh-process probe execution using the test assembly's dependencies and runtime settings.
/// Only named methods run: no VSTest startup, discovery, retries or elapsed-time deadline.
/// Shared as source with the CLI tests, like the GC-isolated allocation helper.
/// </summary>
internal static class SubprocessProbe
{
    public static ProcessStartInfo StartInfo(Type type, string method)
        => StartInfo(type.Assembly, [type.FullName + "." + method]);

    public static ProcessStartInfo StartInfo(Assembly assembly, IReadOnlyList<string> methods)
    {
        ArgumentNullException.ThrowIfNull(assembly);
        return StartInfo(assembly.Location, methods);
    }

    public static ProcessStartInfo StartInfo(string assemblyPath, IReadOnlyList<string> methods)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(assemblyPath);
        ArgumentNullException.ThrowIfNull(methods);
        if (methods.Count == 0)
            throw new ArgumentException("At least one probe must be named.", nameof(methods));

        var start = new ProcessStartInfo("dotnet")
        {
            UseShellExecute = false,
            CreateNoWindow = true,
            RedirectStandardOutput = true,
            RedirectStandardError = true,
        };
        start.ArgumentList.Add("exec");
        start.ArgumentList.Add("--runtimeconfig");
        start.ArgumentList.Add(Path.ChangeExtension(assemblyPath, ".runtimeconfig.json"));
        start.ArgumentList.Add("--depsfile");
        start.ArgumentList.Add(Path.ChangeExtension(assemblyPath, ".deps.json"));
        start.ArgumentList.Add(typeof(global::KatLang.TestProbeHost.Program).Assembly.Location);
        start.ArgumentList.Add(assemblyPath);
        foreach (var method in methods)
            start.ArgumentList.Add(method);
        start.Environment["DOTNET_NOLOGO"] = "1";
        return start;
    }

    /// <summary>The standard-output line that reports a failed probe: the prefix, the probe's name, then ": " and the failure's first line.</summary>
    public const string FailurePrefix = "PROBE FAIL ";

    /// <summary>
    /// Called only by the probe executable, after the parent's environment is installed. Every name is
    /// resolved before any probe runs. Then every probe runs, in the given order, even after an earlier one
    /// failed: each failure is reported at once (<see cref="FailurePrefix"/>), and once every probe has run
    /// the one failure is rethrown, or several are thrown together. So one failing probe cannot hide the
    /// ones after it, as one failing measurement of the GC-isolated child hid 19 others on 2026-12-13.
    /// </summary>
    public static async Task ExecuteAsync(string[] methods)
    {
        if (methods.Length == 0 || methods.Distinct(StringComparer.Ordinal).Count() != methods.Length)
            throw new ArgumentException("Probe names must be nonempty and unique.", nameof(methods));

        var assembly = typeof(SubprocessProbe).Assembly;
        var probes = methods.Select(name => (Name: name, Method: Resolve(assembly, name))).ToArray();
        // Every probe starts in this host's own execution context. A probe can leave an AsyncLocal entry behind
        // even when it restores the value (a disposed test seam writes `false` back, it does not remove the
        // entry), and every AsyncLocal write of a later evaluation copies the whole map: 16 more bytes per write
        // for each extra entry. One such entry, left by a table-dispatch test, added 16 to 48 bytes per element or
        // call to every workload measured after it in the GC-isolated child (2026-12-13).
        var hostContext = ExecutionContext.Capture() ?? throw new InvalidOperationException("Probe hosts must not suppress the execution-context flow.");
        var failures = new List<(string Name, ExceptionDispatchInfo Failure)>();
        foreach (var (name, method) in probes)
        {
            ExecutionContext.Restore(hostContext);
            Console.WriteLine($"PROBE START {name}");
            // The probe runs in this method's own frame, as it always has: stack probes see no extra frame.
            try
            {
                var instance = method.IsStatic ? null : CreateInstance(method.DeclaringType!);
                try
                {
                    if (instance is IAsyncLifetime lifetime)
                        await lifetime.InitializeAsync();
                    object? result;
                    try { result = method.Invoke(instance, null); }
                    catch (TargetInvocationException exception) when (exception.InnerException is not null)
                    {
                        ExceptionDispatchInfo.Capture(exception.InnerException).Throw();
                        throw;
                    }
                    if (result is Task task) await task;
                    else if (result is ValueTask valueTask) await valueTask;
                }
                finally
                {
                    if (instance is IAsyncLifetime lifetime) await lifetime.DisposeAsync();
                    if (instance is IAsyncDisposable asyncDisposable) await asyncDisposable.DisposeAsync();
                    else if (instance is IDisposable disposable) disposable.Dispose();
                }
            }
            catch (Exception exception)
            {
                failures.Add((name, ExceptionDispatchInfo.Capture(exception)));
                var firstLine = exception.Message.Split('\n', 2)[0].TrimEnd('\r');
                Console.WriteLine($"{FailurePrefix}{name}: {exception.GetType().Name}: {firstLine}");
                continue;
            }
            Console.WriteLine($"PROBE PASS {name}");
        }

        if (failures.Count == 1)
            failures[0].Failure.Throw();
        if (failures.Count > 1)
        {
            throw new AggregateException(
                $"{failures.Count} of {probes.Length} probes failed: {string.Join(", ", failures.Select(failure => failure.Name))}.",
                failures.Select(failure => failure.Failure.SourceException));
        }
    }

    private static MethodInfo Resolve(Assembly assembly, string name)
    {
        var separator = name.LastIndexOf('.');
        if (separator < 1)
            throw new ArgumentException($"Invalid probe name: {name}");
        var type = assembly.GetType(name[..separator], throwOnError: true)!;
        var method = type.GetMethod(name[(separator + 1)..], BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly)
            ?? throw new MissingMethodException(type.FullName, name[(separator + 1)..]);
        if (method.GetParameters().Length != 0 || method.ContainsGenericParameters
            || (method.ReturnType != typeof(void) && method.ReturnType != typeof(Task) && method.ReturnType != typeof(ValueTask))
            || (method.ReturnType == typeof(void) && method.IsDefined(typeof(AsyncStateMachineAttribute))))
            throw new InvalidOperationException($"Probe must be a parameterless void, Task or ValueTask method: {name}");
        return method;
    }

    internal static object CreateInstance(Type type)
    {
        if (type.GetConstructor(Type.EmptyTypes) is { } plain)
            return plain.Invoke(null);
        if (type.GetConstructor([typeof(ITestOutputHelper)]) is { } withOutput)
            return withOutput.Invoke([new ConsoleOutput()]);
        throw new InvalidOperationException($"Probe class requires an unsupported fixture: {type.FullName}");
    }

    private sealed class ConsoleOutput : ITestOutputHelper
    {
        public void WriteLine(string message) => Console.WriteLine(message);
        public void WriteLine(string format, params object[] args) => Console.WriteLine(format, args);
    }
}

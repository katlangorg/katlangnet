# Loading modules for malformed source · December 2026

**The owner chose F-B on 2026-12-20.** [RUN-04](../constitution/constitution.md#law-run-04) closes the fetch question for execution and analysis. On 2026-12-21 the owner decided section 2, combining D-B text with structured origin. Callers keep the same code and import-site span, but the message changes. The alternatives and their costs below use `main` at `5b433a23`, including Q-62 (`057c66be`) and distinct-closure splice accounting (`3517aac1`).

## 1. Should an invalid root fetch modules?

```katlang
M = load('https://modules.example/good.kat')
X = [1)
M.Value + Probe()
```

**Decision and verification.** The root's own lexer and parser decide whether module downloads can start. Any error, including `ReservedLoadBinding` or an error omitted from the bounded diagnostic list, prevents every request. Warnings alone permit downloads. A later loader or elaboration error cannot reverse the decision for independent imports. The [shared front end](language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules) still checks directive form and target admission. A skipped eager import leaves the directive in the provisional tree without a new diagnostic. This withholds the elaboration passes' diagnostics. With only deferred imports the ordinary eager checks still run. Cancellation that would occur only inside the skipped downloader disappears. Source-processing cancellation still applies.

The [public host fixture](../../dotnet/tests/KatLang.Tests/MalformedSourceLoadingDecisionTests.cs) and [CLI fixture](../../dotnet/tests/KatLang.CLI.Tests/CliApplicationTests.cs) confirmed the baseline again at `75154ab9`. The CLI uses `M.Value` as its last row and enables loading.

| Operation | Requests before F-B | Requests with F-B | After correcting the bracket |
| --- | ---: | ---: | --- |
| `Parser.ParseAsync` | 1 | 0 | 1, resolves `M.Value` |
| `KatLangEngine.RunAsync` | 1 | 0 | 1, returns `11` and calls `Probe()` once |
| CLI `run`, `eval`, `check` | 1 each | 0 each | 1 each, both executions print `10` and the check succeeds |

Both async APIs retain `UnexpectedToken` at 2:7–2:8. The engine returns `ParseFailure` before `Probe()`. Each CLI operation fails at 2:7 without output. With a URL `open`, the malformed document's `Value` changes from a resolved `PropertyReference` to a `DeferredModuleReference` without a property. A fresh parse after repair restores the property. Reintroducing the typo removes it again.

### Historical baseline and alternatives at `5b433a23`

With a deterministic in-memory downloader serving `public Value = 10` followed by the row `Value`, `Parser.ParseAsync` and `KatLangEngine.RunAsync` each request `good.kat` once. Each reports only `UnexpectedToken` at 2:7–2:8. The run returns `ParseFailure` before evaluation, with zero calls to the host operation `Probe()`. Replacing the broken declaration with `load(x) = x + 1` gives `ReservedLoadBinding` and still fetches the valid directive. A lexical error and a directive inside an unclosed group also leave eager loading enabled. [Q-62 rule](language-rules/ownership-and-lookup.md#the-load-directive-and-a-bare-load-mod-07-res-06-x-36--q-62)

Root parse diagnostics come first. The loader then visits the recovered tree, checking admission, cache and budgets as usual. Within an ordinary body it visits opens, properties and then output rows. A later property's malformed import can therefore be fetched and reported before an earlier output block's missing import. When `chain.kat` imports `good.kat`, `typo.kat` is malformed and `absent.kat` is missing, four successive properties importing `chain`, `typo`, `good` and `absent` request **chain → good → typo → absent**. After the root error come `InvalidLoadedSource` and `LoadFetchFailed`. The separate `good` site uses the cache. [Loading rule](language-rules/evaluator-and-hosting.md#source-loading-and-deferred-modules)

| Control | Observation |
| --- | --- |
| Aggregate source limit | Two sites importing the same `chain.kat` request chain and good once each. The admitting limit is the root length plus twice the combined module lengths in UTF-16 units. One unit less adds `AggregateSourceLengthExceeded` at the second site, after the root error. |
| Other limits | Individual module length, module count and cumulative nesting can also report after the root syntax error. With `MaxDiagnosticCount = 1`, the fetch still happens and a second error produces the overflow marker. |
| Elaboration and warnings | With the eager modules available, elaboration can report further errors. A module warning follows the root error in the parse. A run's `ParseFailure` exposes the error entries. |
| Cancellation | Cancelling the configured token during an eager download throws `OperationCanceledException` with that token from either async surface. |
| Synchronous parse and run | Without a downloader, both report the syntax error followed by `LoadElaborationUnavailable` at the directive. Configuring a downloader makes both throw `InvalidOperationException` before parsing. Neither calls it. |

| Fetch choice | Compatibility cost |
| --- | --- |
| **F-A · Keep baseline behavior** | A recoverably malformed document can contact allowed hosts and spend the loading budgets. Editors retain the available module members and diagnostics. |
| **F-B · Suppress downloads on both async surfaces (selected)** | The prototype keeps the loader walk and silently refuses a cache miss after target admission and cycle checks. The host sees no module requests on this root. Checks inside the skipped fetch path and diagnostics that require the module disappear. A missing eager module makes ordinary elaboration diagnostics provisional and withholds them. In the editor, `Value` from `open 'https://modules.example/good.kat'` becomes a `DeferredModuleReference` without a property. A document with only branch-local loads still gets its ordinary eager checks. **10 existing test cases changed** in the measured classes. |
| **F-C · Suppress only on runs** | `RunAsync` and async evaluation conveniences avoid the module requests. `Parser.ParseAsync` still loads for editors and `katlang check`. With loading enabled, CLI `run` and `eval` follow the run policy. A parse and a run can then report different errors for the same malformed root. **5 existing cases changed.** |
| **F-D · Give the host a switch** | Default F-A preserves existing behavior. Opting in incurs F-B's costs. This adds a public `RunOptions` member, a public API baseline change and host documentation. |

The F-B costs include the STR-03 valid-import case, module warning delivery, declaration-marker recovery, stray-closer recovery and diagnostic-budget tests. F-C affects the run-side stray-closer and budget cases. Suppressing only directives “near” an error has no reliable implementation in the current recovery tree. An unclosed group can consume a later directive.

## 2. What should the module diagnostic contain?

**Decided 2026-12-21.** The owner chose structured origin, option (c), combining D-B and D-D under [MOD-11](../constitution/constitution.md#law-mod-11). Both public surfaces now identify the innermost canonical URL. The summary includes the first reported error and the related location carries its message and available span, even when the diagnostic list is full. An [elaboration error](module-elaboration-origin-assessment-2026-12.md) names the URL alone. Classification, primary position, count and order stay as recorded below.

### Historical observations and alternatives

```katlang
M = load('https://modules.example/typo.kat')
Probe()
```

Let `typo.kat` contain the following text, ending immediately after the final `A`.

```katlang
public A = 1
public B = 2
public C = (1, 2
A
```

Parsing that text directly reports `UnexpectedToken` at **4:2** with “Expected ')' but found end of input.” Importing it makes one request and reports one **`InvalidLoadedSource` at 1:5–1:45 in the root** on both async surfaces. The message names the URL and suggests checking that it points to a KatLang file. It omits the module error and position. The run returns `ParseFailure` before `Probe()`. With `open 'https://modules.example/typo.kat'`, the span covers the URL literal at 1:6–1:40. End positions are exclusive. [Coordinate-space rule](language-rules/evaluator-and-hosting.md#one-coordinate-space-per-result)

| Module or import | Public result |
| --- | --- |
| Several ordinary syntax errors | One summary per failed parse. A malformed module skips its own imports. Another site can retry the failed URL. A nested failure names the inner URL at the outermost root directive. |
| `@` on line 1, `public load = 5` on line 2, then `1` | Direct parsing reports `UnexpectedCharacter` at 1:1, then `ReservedLoadBinding` at 2:8. The import summary selects `ReservedLoadBinding`. Its span is the root import site and its **message** names module line 2, column 8. |
| Excessive nesting or HTML | The nesting refusal keeps `ModuleNestingTooDeep` and also names a reserved declaration the parser reached. An HTML response gets a specific hint under `InvalidLoadedSource`. |
| Module parses, then fails elaboration | `F() = missing` yields `UndeclaredIdentifier`. For the direct holder above, the span is on `M`. This message has neither the module URL nor its position. See the [elaboration-origin assessment](module-elaboration-origin-assessment-2026-12.md). |

A deferred import shows where evaluation starts.

```katlang
F(0) = 42
F(n) = {
  M = load('https://modules.example/typo.kat')
  M.Value + n
}
Probe() + F(1)
```

`ParseAsync` makes zero requests and reports no diagnostics. `RunAsync` calls `Probe()` once, selects the second clause, requests `typo.kat` once and returns `EvalFailure`. Its `InvalidLoadedSource` has the call context `while evaluating call to F` and the branch's import-site span **3:7–3:47**. With `F(0)`, the run returns **43** after one probe and zero requests. A root syntax error prevents either branch from running. A selected branch retains the eager Q-62 and nesting codes, and cancellation during its download throws the configured token.

| Diagnostic choice | Compatibility cost |
| --- | --- |
| **D-A · Keep current behavior** | Existing codes, messages and spans stay stable. Users must retrieve and parse an ordinarily malformed module to locate its error. |
| **D-B · Add the first error to the summary text** | Keep the code, count and primary span. Add the module line, column and parser message. Preserve the existing HTML, structural and Q-62 cases. Hosts matching the message see a change. **No existing case failed in the tested classes.** |
| **D-C · Return the first error's own code** | The example becomes `UnexpectedToken` at the root import, with module 4:2 in the message. Hosts dispatching on `InvalidLoadedSource` lose that classification for ordinary malformed source. **14 existing cases changed** with Q-62 precedence retained. Choosing the first error even ahead of a reserved declaration changes the mixed Q-62 control too. |
| **D-D · Add a related module location** | Keep the primary span in the caller and add a separately identified module URL and span to `Diagnostic` and `KatLangError`. Editors can navigate without parsing text. This requires a public API, mapping and coordinate-contract change. No prototype was measured. |

For D-B or D-C, “first” means first **reported**. The lexer reports before the parser. Retain the first actual error when reported, independently of `MaxDiagnosticCount`. A bounded list can contain a warning followed only by an overflow marker. Bound and escape the URL and quoted diagnostic so long input leaves room for the module position.

## Evidence

[Public-surface tests](../../dotnet/tests/KatLang.Tests/MalformedSourceLoadingDecisionTests.cs) use a fresh in-memory downloader per parse and run. The separate prototype measurements used a scratch export of `5b433a23`. Its fast-tier census identified 29 test methods processing an erroneous root with a downloader and 39 methods observing a failed module parse. The focused comparisons had a 4,243-case passing baseline. F-B, F-C and D-B changed 10, 5 and 0 existing cases respectively. D-C changed 13 existing cases there. A full core fast-tier run found one more in a suspended downloader, bringing D-C to 14. With the original 51 investigation cases included, that run had 33 failures across 63,789 cases: 14 existing cases, 14 investigation cases and the same five failures seen in the instrumented baseline. The prototype diagnostics read the stored list, so the comparisons do not establish behavior under truncation.

KatLangWeb's playground uses `Parser.ParseAsync` with a downloader for editor analysis (source inspection at `c3de080`). The editor classification above was measured through KatLang's public semantic model. Local probe output, prototype patches, case counts and test logs are under `artifacts/validation/malformed-source-loading-decision-2026-12/`. The counts above describe the original prototypes. The implemented F-B rule uses the reported error state even under truncation.

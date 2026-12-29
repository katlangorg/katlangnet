# Source syntax and recovery

Both `katlang::eval` and the workspace CLI enter
[`katlang_kernel::run`](katlang-kernel/src/lib.rs). It calls
[`parser::parse`](katlang-kernel/src/parser.rs) before [semantic checks and
admission](ELABORATION.md). They precede any consideration of the
[execution fragment](FRAGMENT.md). The parser sees the complete source
except for an input refused by the length guard.
The same kernel entry accepts UTF-16 test vectors, including unpaired
surrogates. The public library accepts Rust `&str`, which can represent
every Unicode scalar and no unpaired UTF-16 surrogate.

| Worksheet | Syntax result | Next stage |
| --- | --- | --- |
| `F(a) = a\nF(())` | One explicit binder, one call, one empty argument value | Returns `()` |
| `F(a) = a\nF(()*)` | Same call with a spread argument | Arity error, minimum 1 and actual 0 |
| `1 + 2 * 3` | Addition with multiplication on the right | Implementation limit for evaluation |
| `([)` | An unexpected `)` and a missing `]` at the same site, a recovered list and the parenthesis closed | Syntax refusal before evaluation |
| `F() = typo` | A written empty parameter list and an unresolved identifier | `UndeclaredIdentifier` during name checking |

In these examples `\n` stands for LF. The
[portable closer case](../conformance/features/scope-and-syntax.json)
`owed-closer-recovery-keeps-later-declarations` also checks the scope that
receives the following declaration. A rejected double-quoted run can
produce a recovery literal. Its fault flag prevents its use as a URL.
`eval` and the CLI have no downloader. The [module API](katlang/src/modules.rs)
accepts a finite response table and records eligible requests. Root syntax
errors prevent acquisition on both paths.

## Text and limits

A [span](katlang-kernel/src/source.rs) is a half-open range of UTF-16
code units. An absent span differs from the empty range at EOF. The
adapter never uses a UTF-16 offset as a Rust string index. A
supplementary scalar occupies two code units and two columns. The
middle of a surrogate pair has no UTF-8 byte offset. Columns start
at one. Only LF advances the line and resets the column. CR consumes
a unit without changing the column. In particular, column equality
cannot establish that a minus or a star touches the next token.

| Limit | Unit and effect |
| --- | --- |
| 2,097,152 | Source units. Beyond this limit the kernel refuses before lexing. The library collects at most one extra unit and counts the entire rejected input for the displayed length. |
| 8,192 native or 384 reference | Weighted active nesting. The reference profile models the C# parser budget. The native profile admits all 2,046 pairs of redundant parentheses around `true` at the M2 boundary. |
| 256 | Expression chain depth. Independent of active nesting. |
| 640 | Weighted path through the finished raw tree. The first path over the limit refuses the tree. |
| 1,000 | Maximum diagnostic prefix. The kernel accepts zero as well. A C# bag requires a positive capacity. The overflow marker is additional and has no location. |
| 4,096 | Execution fragment length after front-end checks and admission. |

The scanner reports all lexical failures before syntax reports. The
[diagnostic sink](katlang-kernel/src/diagnostics.rs) counts errors even
when they fall beyond the retained prefix. It also tracks the four
host refusals over the whole history. [Host.reports](proofs/Proofs/Host.lean)
proves that the capacity affects neither these flags nor the verdict.
A missing root has exactly one such flag. A retained root has none.
The verdict distinguishes a clean parse, malformed input and a host
refusal. It does not extrapolate to parsing under a larger budget.
A warning can coexist with
a successful parse. Only an error prevents admission. A recovered tree
can still produce later reports. The public API preserves the two
unambiguous single-error M2 refusals as `Outcome::ParseError`. Other
front-end failures use ordered notices in `Outcome::SyntaxErrors`,
including retained warnings. The CLI renders errors in diagnostic order
and escapes terminal control characters. The raw comparison includes
warnings, their order relative to errors and the overflow marker.

M3 retained warnings in the raw document. A clean public run returned
only the outcome and publication, so it could lose every warning. Even
on a blocked run, an error past the cap could leave a public caller
with only a truncation marker for the error. The internal limit bits
and error count still recorded the reason and controlled the gate.

M4 also returns retained warnings on a clean front end through
`Observation::warnings`, including when execution is unsupported. In a
combined front-end rejection the capped list can still omit the precise
host reason. The internal counters include dropped reports. A marker
reports truncation and cannot recover their payloads. The [module
API](katlang/src/modules.rs) distinguishes cancellation, static limits,
a provisional program, front-end errors and admission failures.

## Which decisions are covered

Read the [syntax rules](../docs/design/language-rules/syntax.md),
[ownership rules](../docs/design/language-rules/ownership-and-lookup.md),
[patterns, clauses and counts](../docs/design/language-rules/sequences-lists-and-calls.md),
[numerics, budgets and source loading](../docs/design/language-rules/evaluator-and-hosting.md)
and [grammar](../KatLang.ebnf) together. The table maps the production
[modules](katlang-kernel/src) to their [declarative counterparts](proofs/Relations).
Proof names are in [`Proofs`](proofs/Proofs) under `RustM3` unless qualified.
The formal ledger records the claims, their assumptions and their limits.

| Decision | Production path | Independent relation and check |
| --- | --- | --- |
| Units, comments, whitespace, LF and CR, source positions and attachment | `source`, `lexer::tokenize` | `Lex.Spells` accounts for the complete partition including skipped units. `Location.atOffset` scans a prefix. See `Lex.tokenize`, `Location.source_positions`, `adjacency` and `byte_boundary`. |
| Letter and digit categories, underscore, ordinal names, ten keywords and contextual `meta` | `unicode`, `lexer`, `catalog`, `parser/patterns` | `Lex.classify` and `Grammar.identifierPattern`. Check the full unit table and the cases in `LexerTests`, `EbnfLexicalSyncTests` and `Utf16LexerContractTests`. |
| Raw strings, rejected double quotes, unterminated runs, bad units and operators including paired punctuation | `lexer` | `Lex.TokenAt`, `Lex.Document`, `Lex.unique`. See `string-single-quoted-text-is-raw` and `string-double-quote-run-ends-with-its-line`. |
| Number separators, fraction, lowercase exponent, rollback and Decimal128 admission | `lexer`, `decimal::convert` | `Decimal.literal`, `Decimal.conversion` and `Decimal.equality`. Check rollback and Q-56, including extremely negative exponents. |
| Physical lines, declaration barrier, commas, semicolons and four star roles | `layout`, `reader` | `Layout.Role`, `Layout.spread` and `Layout.continues`. The grammar receives the classification proved by `Layout.prepared`. A detached line-final star needs an operand and cannot swallow a declaration. |
| Atoms, parentheses, blocks, captures, lists and prefix or suffix Grace | `parser/grammar`, `raw::Tree::group` | `Operands` and `Attributes`. Keep the group extent and a name’s own token. Eliminate a group only for one non-spread slot without members. Compare grouped-name and singleton-pattern tests. |
| Prefix minus, power, product, sum, one comparison tier, `not`, `and`, `xor`, `or` | `parser/expression` | `Infix` relates each tier and the first operand plus comparison links. Check `first-program`, `a < b <= c`, `(a < b) <= c` and `not x > 3`. |
| Calls, dot receivers, selectors, retired colon, postfix spread | `parser/grammar`, `parser/expression` | `Operands` preserves an absent argument list, a written empty one and a spread receiver. See `same-line-call-arguments-need-comma`. |
| Root, braces, declarations, `public`, marked output, `open` and reserved `load` | `parser/declarations` and its `opens` module | `Grammar.scope`, `Grammar.openRule` and `Grammar.normalized`. Normalize all targets before checking receivers. Retain the pre-repair term for diagnostics. |
| Written heads, structural patterns, literals, singleton rejection, collectors, `meta` and repeated names | `parser/patterns`, `parser/signatures` | `PatternGrammar` and `Families`. Check `F = x`, `F() = x`, `F(()) = x` and `F([]) = x`. |
| Same-name families, visibility, eligibility, duplicate and unreachable heads | `catalog`, `parser/declarations/groups` | `Grammar.Group.data`, `Grammar.signature` and `Clauses.fromSource`. The complete head group determines the tag. A duplicate cannot become the first catch-all. |
| Deconstruction names, markers, positions and warnings | `parser/declarations/assignments`, `parser/counts` | `Grammar.assignmentRule`, `Grammar.certain`, `Grammar.predictedCount` and `Driver.capturedCount`. Use the original written count only when established. See `DeconstructionCountMismatchWarningTests`. |
| Missing operands, skipped bad units, stray, wrong and owed closers | `reader`, `recovery`, `parser::Parser::drive` | `Attributes`, `Operands` and `Recovery.expect`. Preserving an enclosing closer allows the owner to advance the cursor. See `Witness.closerAndRefusal`. |
| Source, active weights, chains, structural paths, retained prefix and RUN-04 | `lexer`, `reader`, `parser/measure`, `diagnostics`, `elaboration` | `Grammar.weightedPaths`, `Depth.preflight`, `Retains` and `source_refusal`. Check [hostile inputs](katlang/tests/pressure.rs) in child processes. |
| Projection, limits and execution | `syntax::project`, `projection::published`, `elaboration::elaborate`, `evaluation::execute` | `Projection.exact_view`, `Fragment.preservation` and `RustM2.integrated` cover the projection. `Projection.classification`, `result_from_graph` and `integrated_observation` relate returned results to it. Compare the immutable supply through `RustM2.supply_binding`. |

### Tables, numbers and diagnostics

[`Unicode.py`](scripts/Unicode.py) takes Lu, Ll, Lt, Lm, Lo and Nd
boundaries from CPython 3.14 `unicodedata` 16.0.0. A digit can continue
an identifier. Whitespace has its own White_Space definition.
Supplementary letters are two non-letter UTF-16 units at this boundary.
Combining marks do not extend an identifier. Names compare ordinally.
The separate Cf ranges in the library are for terminal display.
Run `python -B scripts/Unicode.py` from `rust/` for a byte check.
Use `--write` only for intentional regeneration. The reference observer
also produces an independent .NET table for every one of the 65,536 units.
The Lean lookup proof is relative to the table. Unicode data provenance
and the library rendering table are external to that proof.

A number token keeps its source range and an index into a table of
unsigned magnitudes. Decimal digits outside the ASCII conversion alphabet
can join the lexical run and still cause a conversion diagnostic.
The [mathematical specification](proofs/Relations/Decimal.lean) reads all
digits and an unbounded exponent. It chooses the larger discard count
required by 34 significant digits and the minimum quantum. It rounds
once, nearest with ties to even. Quantum is stored with bias 6,176.
The largest stored quantum is 12,287. Excess exponent is absorbed into
the coefficient when it fits. A written zero may stay zero. A nonzero
rounded to zero or a result requiring infinity is a syntax error.
A refused token is marked and carries the recovery value.

These decisions affect token payloads and faults, numeric expression
and pattern nodes, the fault count for damaged heads, and clause keys.
A minus belongs to the pattern or unary expression. Match equivalence
uses the reduced magnitude and ignores the sign of zero. It never uses a
floating-point conversion. Diagnostic rendering can also mention a number
in a term. The library formatting and terminal escaping have native tests.
General numerical evaluation and user display settings remain outside M3.

## Reading the proofs

Start at [`Contract`](proofs/Relations/Contract.lean) and
[`SyntaxLanguage`](proofs/Relations/SyntaxLanguage.lean). A lexical
derivation fixes all tokens, all number records and the full lexical
history. A source page describes the significant tokens, earlier bad
units, line-local heads and marker roles. Each fact is proved
from the source. A finite derivation of
[`syntaxRules`](proofs/Relations/ScopeGrammar.lean) reads that page and
builds immutable [syntax](proofs/Relations/RawSyntax.lean) and a log.
A production can demand another derivation, retain an outer delimiter,
advance, substitute a bad unit or terminate at a limit. The rules have
no executor or fuel parameter.

* [`source_parser`](proofs/Proofs/WholeSource.lean) quantifies over
  every represented input slice, every capacity and both profiles.
  The extracted `parser.parse` returns `.ok d` and `Spec` relates the
  actual document to the derivation. This includes the overlength case,
  where lexing never begins. [`Storage.Reads`](proofs/Relations/Storage.lean)
  checks arena edges against the appropriate table. Unreachable scratch
  entries and allocation order are unobservable. [`ReportOf`](proofs/Relations/Messages.lean)
  also checks references kept only for a diagnostic.
* The partition and grammar results are unique. `source_complete` goes
  from any derivation back to a real parser return. `source_acceptance`
  and `source_rejection` cover clean roots and blocking errors. The
  finished root requires EOF and balanced parser obligations. A stopped
  derivation has a blocking error. `source_refusal` follows a rejection
  through `katlang_kernel.run` with no evaluator work.
* `Clauses.fromSource` follows a path through the actual root, including
  nested scopes, to a clause family. It determines the tag for all heads.
  The connection to the live `KatLang.Algorithm.elaborateClauseGroup`
  then assumes the stated [branch correspondence](proofs/Relations/Clauses.lean).
  The core needs translated bodies and representable patterns. Recovery
  holes, meta binders and nonintegral numbers have no such pattern
  observation. In the [clause witnesses](proofs/Proofs/ClauseWitness.lean)
  the row is always `()`, so its core body is explicit. `F()=()` has no
  parameter, `F(())=()` has one empty sequence pattern, and `F('')=()`
  has an empty-string pattern. The first two produce ordinary algorithms
  and the last produces a conditional one. See [M4 lowering](ELABORATION.md).
* `Provenance.report_positions` justifies lookup of both boundaries
  of every diagnostic, even a dropped diagnostic. `Location.at_eof`
  distinguishes absence from an empty EOF location. [`byte_map`](proofs/Proofs/Bytes.lean)
  proves the UTF-8 byte mapping in both directions. An in-bounds prefix
  of an admitted document has an offset exactly when it is a complete
  scalar expansion, even if a later unit is malformed. Native `str`
  conversion, binary search, formatting, I/O and terminal rendering are
  tested adapter operations.
* [`Origin.origins`](proofs/Proofs/LiteralOrigin.lean) connects every
  reachable string expression or pattern to its quoted source range and
  every numeric reference to an actual table entry. It maps expression and
  identifier spans, declaration and pattern sites, and the marker spans
  carried by these nodes. `Origin.recovered` proves that any recovered string in
  the tree forces refusal, even under a synthetic load and after the
  diagnostic prefix has filled.
* `Fragment.preservation` is quantified over the original
  [M2 judgment](proofs/Relations/Fragment.lean). It establishes the
  actual parser image used by `RustM2.integrated`. The
  [claim map](proofs/M2-claims.tsv) includes all 34 binder and 390 source
  claims. The old `ExactDomain` says a report implies a
  derivation in the original grammar. `Fragment.retired_dichotomy`
  refutes it with a source that is too long to scan.
* [`RunCoverage`](proofs/Relations/TotalExecution.lean) covers every slice
  for parsing and the historical projection. The projected answer
  excludes `Limit::Invariant`. The two [boundary
  witnesses](proofs/Proofs/ProjectionWitness.lean) concern that projection.
  `# c\n()` lies outside the original grammar and projects to an execution.
  `[]+[]*[]` parses cleanly and projects to a limit.
* For every returned M4 delivery the [return cases](proofs/Relations/Reports.lean)
  distinguish a raw error, a later refusal on clean syntax, admission
  failure, an implementation limit and execution. [`result_from_graph`
  and `integrated_observation`](proofs/Proofs/M4/Handoff.lean) recover
  admission, the row gate, the executable projection and the original
  in-domain correspondence for an actual report. Existence of every
  integrated return requires the additional safety arguments described
  in the [M4 proof boundary](ELABORATION.md#proof-boundary).

### Why recovery terminates

The proof follows the loop that pops the next Rust action and pushes
its continuations. Each finite segment preserves the active suffix of
the same work stack. A call to a child protects the caller's arena
slots. Completing a scope seals the new slots. No proof input supplies
an arbitrary arena containing the desired answer.

The significant-token index and the last consumed bad unit give a
bounded measure of progress. Another field records which exit delimiter
the caller owns. Leaving a closer to its owner unwinds a frame. A
nonterminal row that continues at the same nesting level must advance
the measure. Prefix runs, name lookahead, summaries, preflight and the
written-count traversal each have a separate finite suffix or
structurally decreasing work measure. A diagnostic may contribute to
the error count even after the retained prefix fills.

The inequalities in `Driver.Allows` and `Driver.Paid` pay for storage,
pending actions and structural visits from source progress. These
inequalities use the smaller supported `usize` width. They are proof
bounds, independent of the runtime cutoffs. `Safety.paidRoot` uses the
actual source length to bound a projected argument vector. Each argument
can generate at most two events during supply formation and two on
demand. One extra event covers the root body.

The proof concerns the sequential Aeneas model. It assumes the pinned
translation, standard-library models, target widths and enough host
memory for allocations. The audit checks the transitive dependencies
and the generated code. It also walks the source judgements, including
inductive constructor premises. Among the definitions declared by the
extractor they may refer only to width aliases and the two Unicode tables.
The vocabulary uses the generated data types. The grammar must define
its own decisions. The proof gives no certified allocation size in bytes,
native stack reserve, compiler correctness or wall-clock bound.
[Isolated pressure tests](katlang/tests/pressure.rs) exercise native
construction, diagnostics, formatting and destruction on small stacks.

## Comparing the raw stage

Use PowerShell 7 from `rust/` on Windows with the pinned Rust toolchain,
the repository .NET SDK, Git and CPython 3.14. Write to a new directory
outside the checkout. The paths in the example are local. Use the same
source files for every command. With a reviewed M2 manifest available,
append `--m2 $pathToM2Manifest` to the first Python call to reproduce an
M2-relative ID. Without it the new manifest identifies the current
inputs with each old digest equal to its current digest.

```powershell
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$out = (New-Item -ItemType Directory -Path (Join-Path $env:TEMP (New-Guid))).FullName
$manifest = Join-Path $out 'manifest.tsv'
python -B ./scripts/syntax/Evidence.py $manifest
python -B ./scripts/syntax/Compare.py "$out/raw" $manifest
python -B ./scripts/syntax/Execution.py "$out/public" $manifest
python -B ./scripts/syntax/Evidence.py $manifest --check
```

[Evidence.py](scripts/syntax/Evidence.py) extracts the repaired Git revision
`3db93d45` under each external output directory. It checks 1,872 files
byte for byte against that revision. For the remaining file, the .NET
solution, it derives the expected bytes by inserting the four Rust observer
project entries into the pinned solution. The audit checks the resulting
solution hash independently. The reference inventory records the actual
hash of every file. The drivers check the observer sources against the
candidate and build the projects in the isolated tree. The merged
[comparison](ELABORATION.md#comparing-the-stages) uses a separate inventory
and reports additions independently.

[Compare.py](scripts/syntax/Compare.py) runs the full portable set,
generated including hostile inputs (seed `0x4B61744C616E67`) and the
[listed C# suites](scripts/syntax/Suites.txt). The suite adapter uses
Roslyn to harvest literal occurrences and bind additional constant
concatenations and interpolations within each file. IDs ending in
`bound-N` identify these additional expressions. Non-program strings
such as messages are also parser inputs. Evidence of
running the C# assertions comes from the .NET test phase. The unit table
is built independently by the .NET observer and compared against the
Rust classifier. Tagged arrays carry unpaired UTF-16 units verbatim,
including in suggestions that quote a detached spread operand. The
[reviewed rejection IDs](katlang/tests/conformance/raw-rejections.txt)
are shared with the execution floor. For each of these cases the raw
check requires the specified error code and any prescribed fragment.
A later elaboration code is recorded separately.

Each comparison writes `observations.json`. It counts each token kind,
structural tag, diagnostic code and phase/severity pair with a source ID
on both sides. A missing tag fails the comparison. This inventory measures
visible outcomes. Several grammar errors can share one code. Separate
warning runs check the exact prefix, the severity of the overflow marker
and the blocking state when the first error precedes or follows the cap.

The [reference reader](scripts/syntax/Reference/Program.cs) calls
`Lexer.Tokenize` and internal `Parser.ParseSyntax`. The latter runs
the lexer itself, so only its bag supplies the ordered diagnostic
comparison. There is no module loading. The
[Rust observer](katlang/tests/raw/observer.rs) consumes the production
document in the reference nesting profile. Both use a flat sequence
of tagged records with explicit child counts. Offsets and source units
recover exact lexemes. The canonical order includes opens, declarations,
branches, arguments, selectors, patterns, comparison links and rows.
C# assignment helpers must have ordered indices and the same receiver.
Rust-only fields including both Grace runs, the grouping extent of a
name and recovery provenance are checked before projecting the common
view. A missing root, an empty body and a recovered placeholder stay
distinct.

The three directories `portable`, `generated` and `suites` retain the
inputs, both observations, a result per ID, all differences and a
summary. The raw verdict and the later corpus outcome are separate
fields. For instance a clean parse whose case expects a later name
resolution error contributes once to the raw clean count.

[Execution.py](scripts/syntax/Execution.py) checks the ordered M2 inputs
and their fingerprints, then the added witnesses. It records library
observations and process triples from the actual CLI binaries. One
extra worksheet, `open "here"\n2`, has the same raw refusal on both
sides. The public pipelines must additionally report
`LoadElaborationUnavailable` in the later
[front-end pipeline](../dotnet/src/KatLang/FrontEndPipeline.cs).
The two M3 disagreements belong to the immutable M3 packet. The live
check requires both ordered diagnostics at the same span and zero
disagreements on 4,348 library pairs, 97 CLI pairs and 19 extra inputs
through both consumers. The portable execution
grade, including unsupported work, is a [separate check](README.md).

### Original Q-56 comparison

The original reference at `572356ded0acf1957603f9c0c3dfc720b422ef79`
reports overflow for `1.0e-1000000000`. Q-56 classifies a written
nonzero magnitude rounding to zero as underflow. The upstream repair in
`3db93d45781636cf946cc66d0ab10f64eb14dc04` changed the C# lexer and one
test suite. Use the paired check on that base after the raw run above.
It needs the original Git object locally. The first call deliberately
returns a nonzero strict comparison result. Check both the exit and
the independent audit.

```powershell
$PSNativeCommandUseErrorActionPreference = $false
python -B ./scripts/syntax/Historical.py "$out/original" "$out/raw"
$strict = $LASTEXITCODE
$PSNativeCommandUseErrorActionPreference = $true
if ($strict -ne 1) { throw "Unexpected original comparison exit $strict" }
python -B ./scripts/syntax/Audit.py "$out/original" "$out/raw"
python -B ./scripts/syntax/Evidence.py $manifest --check
```

[Historical.py](scripts/syntax/Historical.py) materializes the pinned
reference under the external output path and runs the same C# observer.
A source and budget match links each observation to a native record.
Only the changed suite may have relabelled or newly added entries.
[Audit.py](scripts/syntax/Audit.py) verifies the full evidence and
isolates the two known numeric diagnostic differences. It checks the
underflow decision with integer bounds and a separate decimal context.
A changed witness, a different field or another mismatch fails the audit.
The original red result remains visible alongside the strict comparison
with the repaired reference.

The original measurement covered 34,508 inputs, with first-report
differences at `noise/4101` and `1.0e-1000000000`. The repaired run
covered 34,549 inputs. Only the repaired comparison measured the 41
additional literal occurrences. Separate M4 native tests pin
`5.0e-6177` and `0.00_5_0e-6_174`. Both denote exactly half of the
least positive subnormal. Rounding to nearest with ties to even gives
zero, so the nonzero spelling gets `InvalidNumberLiteral`. The neighbor
`6e-6177` rounds up and is accepted. These tests do not extend either
historical inventory.

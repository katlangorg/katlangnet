# KatLang Rust style guide

This guide is for anyone who writes or reviews Rust code for KatLang's first Rust implementation. Its goals, in priority order:

1. The code behaves exactly as KatLang specifies.
2. It is idiomatic, maintainable Rust.
3. Selected functions stay within reach of Aeneas proofs against `lean/KatLang.lean`.

It never decides language semantics, and it leaves formatting to rustfmt.

Every rule has an ID and a level:

- **Required** rules hold without exception. To change one, change this guide in a reviewed change.
- **Default** rules hold unless there is a local reason. Write the reason where the exception is, as `#[expect(lint, reason = "…")]` or a `// Why:` comment, so a reviewer can judge it.

Important rules also say where they apply, what failure they prevent and how they are checked. The tool facts below were checked on 2026-12-21 against katlangnet `572356de`, Rust 1.100.1 with Clippy 0.1.100, and Aeneas `6aaefc2b`. Recheck them when one of these changes.

## Checklist

Before opening or approving a change, check that:

1. The change names the rule sections and conformance case IDs it implements or could break (C1).
2. Behavior comes from the sources in authority order. A conflict between sources goes to the owner (A1).
3. A full dispatch over a closed hierarchy lists every variant; `_` appears only as a documented semantic default or in parser token lookahead. No enum variant is glob-imported (M1, M2).
4. Expected absence is an `Option`, and a committed parse reports into the diagnostic sink. Evaluation failures are `EvalError`s in demand order, and only unreachable states panic (E1–E5).
5. No `.ok()`, `let _ =`, `unwrap_or…` or `if let Ok` drops a diagnostic or an evaluation error (E2, E3).
6. A change to iteration, cloning, sorting or caching keeps demand order, evaluation counts, the first error and cache publications, and named cases show it (O3–O5).
7. Identity follows the rules that define it: stable IDs, never addresses or names alone, and a structural hash only indexes candidates (O1).
8. Numbers keep their Decimal128 representation. KatLang equality, representation identity and each of the three orderings are separate, named functions (N1).
9. Integer conversions and arithmetic on sizes are checked, and columns count UTF-16 code units (N2–N4).
10. Recursion cannot overflow the stack: trees are depth-checked before recursive walks, and program recursion meets an evaluation-depth budget and a stack-headroom check (O6).
11. `cargo fmt --all --check` and `cargo clippy --workspace --all-targets -- -D warnings` pass (T1).
12. Functions selected for verification follow § 9.

## 1. Authority

**A1 (Required). Semantics come from the sources, never from this guide or from what is convenient in Rust.** The [Constitution's authority order](../docs/constitution/constitution.md#authority) decides, strongest first:

1. `lean/KatLang.lean`, for every construct it models.
2. Accepted owner decisions in `AGENTS.md` and `docs/design/language-rules/` (start from the [routing table](../docs/design/language-rules/README.md)).
3. [`SEMANTIC-ALIGNMENT.md`](../dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md) for change classification, and the [formal correspondence ledger](../docs/design/formal-correspondence-ledger.md) for proof status.
4. The Constitution itself.

The C# implementation in `dotnet/src/KatLang/` shows one working design and decides nothing. Use it to explore behavior, for example with `katlang eval "<source>"` ([docs/cli.md](../docs/cli.md)); when it disagrees with the corpus or with Lean, report the disagreement instead of copying it. The expectations in [`conformance/`](../conformance/README.md) are written by hand: never regenerate them from Rust output.

- Where: every decision with an observable effect.
- Prevents: an implementation shortcut becoming language behavior.
- Check: review. When the sources disagree, or Lean is ambiguous about the behavior at hand, stop and ask the owner, as `AGENTS.md` requires.

This guide does not restate the language: read the rule section before implementing it.

## 2. What tools check

**T1 (Required). Code is formatted by rustfmt and passes rustc and Clippy with warnings denied.** rustfmt's default style implements the [Rust Style Guide](https://doc.rust-lang.org/style-guide/); keep it. Write a lint exception as `#[expect(lint, reason = "…")]` on the narrowest item or statement: an `#[expect]` that stops firing raises `unfulfilled_lint_expectations`, so stale exceptions surface. Use `#[allow(lint, reason = "…")]` only where a lint may legitimately not fire, such as `dead_code` on an item that only some features or targets use, or the test-code allowance below.

- Check: `cargo fmt --all --check` and `cargo clippy --workspace --all-targets -- -D warnings`, which cover every member whatever the default members are.

Enable the lints below in `[workspace.lints]` once the workspace exists, and opt each member crate in with `[lints] workspace = true`, the verification kernel included (§ 9.2). Enable `restriction` and `pedantic` lints one by one, never as whole groups: restriction lints conflict by design (`blanket_clippy_restriction_lints` warns against enabling that group).

| Lint | Group | Catches | Rule |
| --- | --- | --- | --- |
| `unsafe_code = "forbid"` (rustc) | — | any `unsafe` | S5 |
| `wildcard_enum_match_arm` | restriction | `_`, or a catch-all binding such as `other =>`, covering two or more variants | M1 |
| `match_wildcard_for_single_variants` | pedantic | `_`, or a catch-all binding, covering exactly one variant | M1 |
| `enum_glob_use` | pedantic | `use Expr::*` | M2 |
| `wildcard_imports` | pedantic | other glob imports (`use super::*` in a test module is allowed) | S4 |
| `unused_result_ok`, `let_underscore_must_use` | restriction | `x.ok();` and `let _ = x;` on a `Result` | E2, E3 |
| `map_err_ignore` | restriction | `map_err(\|_\| …)`, which drops the cause | E3 |
| `unwrap_used`, `panic`, `todo`, `unimplemented`, `dbg_macro` | restriction | panics outside tests; leftover `todo!`, `unimplemented!` and `dbg!` | E5 |
| `indexing_slicing` | restriction | `v[i]` on slices, arrays and `Vec`, not through a type's own `Index` impl (review those) | E5 |
| `cast_possible_truncation`, `cast_sign_loss`, `cast_possible_wrap` | pedantic | lossy `as` casts | N2 |
| `arithmetic_side_effects` (only in modules that compute sizes, counts and budgets) | restriction | unchecked `+`, `-`, `*` and negation, and `/` or `%` by a divisor that may be zero | N3 |
| `string_slice` (only in the lexer) | restriction | `&s[a..b]` on a `str` | N4 |
| `allow_attributes_without_reason` | restriction | an `#[allow]` or `#[expect]` without a reason | T1 |
| `missing_errors_doc`, `missing_panics_doc` (only in the host-API crate) | pedantic | public functions without `# Errors` or `# Panics` | S4 |

Enable a lint marked "only in" with an inner attribute where it applies, such as `#![warn(clippy::arithmetic_side_effects)]` at the top of a module, not in `[workspace.lints]`. In `clippy.toml`, set `allow-unwrap-in-tests`, `allow-indexing-slicing-in-tests` and `allow-panic-in-tests` to `true`. They cover `#[test]` functions and `#[cfg(test)]` modules only, so a file under `tests/` whose helpers unwrap starts with `#![allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::panic, reason = "test code")]`.

The lints cannot see what matters most here: when something is evaluated, which error comes first, what is cached and what a `_` arm means. Review and conformance cases check those (§ 8).

## 3. Structure and interfaces

**S1 (Default). Split crates along semantic boundaries, not by size.** Make a module its own crate only when:

- the compiler must enforce a dependency direction that the language rules require: the parser and front end never depend on the evaluator, and editor tooling reads elaborated results and never evaluates;
- the code needs its own dependencies or toolchain, as the CLI or a verification kernel (§ 9.2) does; or
- it is released on its own, as the host API will be.

Otherwise use modules. Exception: a measured build-time problem.

- Prevents: layers that reach into each other, and a crate graph nobody needs yet.
- Check: review of `Cargo.toml` dependencies. Each crate's `//!` doc states its boundary.

**S2 (Required). One decision has one owner.** Where a rule names the one implementation of a decision, such as the owner walk, supply formation, exposure classification or declaration comparison, the Rust code has one function for it, and other layers call that function. Editor tooling is not normative, and the evaluator never calls it.

- Prevents: two layers that select different declarations for the same name.
- Check: review; tests that compare the layers.

**S3 (Default). Keep interfaces small and types precise.**

- An item is private unless it must be `pub(crate)`, and `pub` only if it belongs to the crate's interface; a type with invariants keeps its fields private behind a validating constructor (C-STRUCT-PRIVATE, C-VALIDATE in the [Rust API Guidelines](https://rust-lang.github.io/api-guidelines/checklist.html)). Elaboration passes stay internal: publish an entry point that parses and elaborates, never a single pass.
- Use a newtype where mixing two values is a plausible bug: IDs from different arenas, byte offsets and UTF-16 columns, lines and columns (C-NEWTYPE). A type alias does not create a distinct type, and an integer that nobody could confuse needs no wrapper.
- Closed sets are enums: syntax trees, patterns, values, errors and evaluation plans. A trait is justified where a host or a test supplies the behavior, such as host operations, module download or cancellation, and never only to organize code. An argument that chooses a behavior is an enum, not a `bool` (C-CUSTOM-TYPE): `Demand::Value` and `Demand::Callable` say what `true` cannot.
- Prefer the plainest design that keeps the boundaries: functions and enums before traits and generics, and a new dependency only with a stated reason. Do not generate semantic code with macros: a generated `match` hides its arms from review.
- Start with a synchronous evaluator, like the C# design's oracle. A wait inside a run, such as downloading a module for a deferred branch, goes through a host trait whose sync or async shape is a host-API decision ([§ Async evaluation and host operations](../docs/design/language-rules/evaluator-and-hosting.md#async-evaluation-and-host-operations)). Never `block_on` an async host call inside a run: it deadlocks or panics under the host's runtime. C#'s synchronous entry points refuse a downloader instead.

**S4 (Default). Name and document in KatLang's terms.** Follow Rust naming (C-CASE, C-CONV), and take domain words from the rule documents: *collecting parameter* (never *variadic* or *rest*), *spread marker*, *capture*, *need cell*, *declaration identity*. Do not reuse prelude names: KatLang's value type is `Value`, not `Result`. Do not glob-import, except `use super::*;` in a test module. Each module's `//!` doc links the rule section it implements, and a public function documents its errors and panics (C-FAILURE).

**S5 (Required). Write safe Rust only.** Every crate forbids `unsafe_code`. An exception needs a crate of its own, a `// SAFETY:` comment on each block and a change to this guide.

- Prevents: undefined behavior in an interpreter that runs untrusted programs. Safe Rust is also a precondition for extraction, though not a guarantee of it (§ 9.2).
- Check: the compiler.

## 4. Matching closed hierarchies

KatLang's token kinds, syntax nodes, core expressions, patterns, values, evaluation errors and plans are closed: each consumer must decide what every variant means. The C# counterpart of this section is [§ Traversal exhaustiveness](../docs/design/language-rules/evaluator-and-hosting.md#traversal-exhaustiveness).

**M1 (Required). A full dispatch lists every variant.**

- Where: every `match` whose answer must be reconsidered when a variant is added. That covers evaluation, elaboration, walkers, printers, encoders, equality, hashing and predicates that classify the whole hierarchy.
- Rule: no `_` arm and no catch-all binding, with two exceptions:
  - A semantic default, where the rule section says that every other variant behaves alike.
  - Token lookahead in the parser, where a new token kind is unexpected until a production accepts it: `match kind { … _ => self.unexpected() }` is idiomatic there.

  Either exception carries `#[expect(clippy::wildcard_enum_match_arm, reason = "…")]`, or `clippy::match_wildcard_for_single_variants` when the `_` covers one variant (better: name that variant), with the rule or "token lookahead" as the reason. Put it on the narrowest statement that holds the match (`let value = match … ;`), on a small function that holds only such matches or, for lookahead, on a module that holds only lookahead. On the arm it is reported unfulfilled and the lint still fires; on a larger function it would also excuse wildcards added later. Two default style lints suggest rewrites that hide a wildcard from these lints: `single_match` turns a two-arm match whose `_` arm is empty into `if let`, and `match_like_matches_macro` turns a match that returns `true` or `false` into `matches!`. Take such a rewrite only for a test that the next bullet allows; on a documented exception, expect that lint as well.
- Use `if let`, `let … else` and `matches!` only for a test whose answer cannot change when a variant is added, such as "is this node a spread?" or the parser's `self.at(TokenKind::Comma)`. Clippy does not report wildcards inside `matches!`.
- Prevents: a new variant silently taking another variant's meaning.
- Check: `wildcard_enum_match_arm` and `match_wildcard_for_single_variants`. Clippy reads only the top-level arms of a match on the enum itself, so review wildcards in tuple and nested patterns, such as `match (left, right) { …, _ => … }`, and `if let` or `matches!` used to classify.

Illustrative (abridged):

```rust
// Wrong: a new `Expr` variant compiles and is evaluated as a call.
match expr {
    Expr::Num(n) => Ok(Value::Number(*n)),
    _ => eval_call(expr, run),
}

// Right: adding a variant stops the build here.
match expr {
    Expr::Num(n) => Ok(Value::Number(*n)),
    Expr::Call { .. } => eval_call(expr, run),
    Expr::Capture { .. } => eval_capture(expr, run),
    // ...one arm for each remaining variant
}
```

**M2 (Required). Name variants by path.** Write `Expr::Call`, or `Self::Call` inside `impl Expr`. Never write `use Expr::*`: once variants are glob-imported, a misspelled or removed unit variant compiles as a catch-all binding. Rustc then gives only warnings, such as `non_snake_case` and `unused_variables`, and M1's lints catch the binding only at the top level of a match.

- Check: `enum_glob_use`, and `-D warnings`.

**M3 (Default). Walkers and comparisons name every field.** Where each field matters, as in traversals, depth checks, declaration comparison, equality and hashing, destructure without `..` and write `span: _` for a field that is deliberately ignored. The ONE DECLARATION RULE, for example, compares a whole occurrence.

- Prevents: a new child field skipped by a traversal or a comparison.
- Check: review that walkers and comparisons contain no `..`; after that, the compiler rejects a pattern that omits a field.

**M4 (Required). A new variant is a cross-layer change.** Fix every `match` the compiler reports. Then check what it cannot report: `if let` and `matches!` classifications, the reasons on semantic-default arms, and conformance cases for the new form. A construct new to the language changes Lean first (A1); porting a construct that Lean already models needs no Lean change.

- Check: the compiler for full dispatches; for the rest, review every `if let`, `let … else`, `matches!` and semantic-default arm over the enum. Find them through the references to its variants, `Self::` paths included, and read each consumer function.

**M5 (Default). Use `#[non_exhaustive]` only on growing host-facing types.** Use it on a public type whose contract says members will be added and whose users can treat an unknown member generically: error-code and diagnostic-code enums, option structs, public error structs. C#'s `KatLangErrorCode`, for example, keeps its numbers stable and appends new members, so its Rust counterpart is a `#[non_exhaustive]` enum with explicit discriminants.

Never put it on a closed hierarchy that another crate of the workspace matches. Inside the defining crate the attribute has no effect, but every other crate must keep a `_` arm in each `match`, even after listing every variant. A variant added later then compiles into that arm: rustc cannot report it on stable ([`non_exhaustive_omitted_patterns`](https://github.com/rust-lang/rust/issues/89554) is unstable), and only `wildcard_enum_match_arm` flags the arm, in crates that enable it. Whether a public syntax tree that hosts build should be non-exhaustive is a decision for the host API design.

## 5. Absence, diagnostics, errors and panics

| Situation | Rust shape | KatLang example |
| --- | --- | --- |
| Expected absence | `Option<T>` | A name not declared at this level, so the owner walk continues. A missing source location. |
| A parse probe before commitment | `Option` or `bool`; consumes nothing, reports nothing | Does this line start a declaration head? |
| An error in a committed production | A diagnostic in the parse's sink, and a recovered node | `F(1, )` reports `UnexpectedToken` once, at the `)`, and later declarations stay where they were written (`owed-closer-recovery-keeps-later-declarations`). |
| An evaluation error | `Err(EvalError)` with a structured payload | `F(x) = x` called as `F(1 / 0, 2)` fails with `arity`, counts `[1, 2]` (`need-wrong-arity-precedes-cell-demand`). |
| A terminal failure | Ends the run: a resource-limit `EvalError`, a required deferred compilation failure, or cancellation, which is never an error value at the public boundary (E4) | A step, depth or collection limit; a source error in a deferred module branch that the run selects; cancellation. |
| A broken invariant | A panic | An ID that does not belong to its arena. |

**E1 (Required). `Option` means expected absence.** If a caller would need to know *why* something is missing, it is an error. A lookup or projection that can both miss and fail returns `Result<Option<T>, EvalError>`, and a failure is never read as absence. A missing location is `None`, never a default span; a zero-width span is a real position, such as the end of input.

- Prevents: a lost reason, and a diagnostic that points at the start of the file.
- Check: review of every `Option` return and of every place that makes a span.

**E2 (Required). A committed parse reports, and returns nothing to discard.** A parsing function either probes or commits. A probe looks ahead, consumes nothing and reports nothing. A committed production reports each error to the parse's diagnostic sink and returns a recovered node, so its caller has no `Result` to drop. Nothing that carries a diagnostic goes through `.ok()`, `.ok()?`, `unwrap_or…`, `if let Ok` or `let _ =`.

A diagnostic carries a stable code, an optional span (a whole-document limit such as `SourceLengthExceeded` has none) and a payload, and its message uses KatLang terms. A warning never blocks evaluation and an error always does: a recovered tree serves diagnostics and tooling, never the evaluator.

- Prevents: a production that fails after committing, is turned into "no expression" by `.ok()`, and loses its diagnostic, so that later errors appear in the wrong place or not at all.
- Check: the function's type (a committed production returns a node, not a `Result`). `unused_result_ok` and `let_underscore_must_use` catch `x.ok();` and `let _ = x;`, but not `.ok()?`, `unwrap_or(…)` or an `if let Ok(…)` whose `else` drops the error, so review those. `ParseError` cases compare the diagnostic code and a message fragment.

Illustrative:

```rust
// A probe: looks ahead only.
fn at_declaration_head(&self) -> bool { /* ... */ }

// Committed: reports, recovers, and leaves the caller nothing to drop.
fn finish_call(&mut self, callee: Expr) -> Expr {
    let arguments = self.call_arguments();
    // The one closer rule reports into the sink and decides which closer
    // this call consumes (syntax.md § Delimiters).
    self.expect_closer(TokenKind::CloseParen);
    Expr::call(callee, arguments)
}
```

**E3 (Required). Evaluation errors are structured, and their order is semantics.** `EvalError` is a closed enum whose payload holds what the corpus compares: category, names and counts. Demand order decides which error comes first:

- `F(x, y) = y + x` called as `F(1 / 0, 'a' + 1)` fails with `type`, because `y` is demanded first (`need-demand-order-decides-the-first-failure`).
- Explicit spreads are opened while the supply is formed, before arity is checked: `F(x) = 7` called as `F(9, (1 / 0)*)` fails with `div0` (`need-explicit-spread-precedes-arity`). In an argument or selector supply, a single-star spread of a retained collector, and a spread whose last star opens an argument view, are the exception: they pass the original cells on without demanding them (`collector-alias-keeps-known-slice`). In a value position, such as `[A*]`, spreading a collector demands its items' values, and spreading an argument view is refused (`decon-argument-view-leaves-spread-and-plain-uses-unchanged`).
- Arity is checked before any ordinary argument is demanded (`need-wrong-arity-precedes-cell-demand`).
- A clause family tries its next clause only after a mismatch. A failure while inspecting an argument is the call's failure, never a non-match: with `Lit([0, *rest]) = rest` and `Lit(other) = 'other'`, `Lit([1 / 0, 2])` fails with `div0` (`family-nested-collector-fallback-and-demand`).

Propagate with `?` in evaluation order. Do not validate everything first, collect several errors or reorder operands, and keep the cause when converting an error.

- Check: `EvalError` cases compare `expectedErrorCategory` and `expectedErrorPayload`.

**E4 (Required). Terminal failures stay terminal.** Resource limits, cancellation and a required deferred compilation failure end the run ([§ Budgets and cancellation](../docs/design/language-rules/evaluator-and-hosting.md#budgets-and-cancellation), [§ Required source information](../docs/design/language-rules/call-by-need.md#required-source-information)). A compilation failure keeps its original diagnostics and stays a non-resource error. Nothing absorbs, replaces or defers a terminal failure: no forwarding, arity verdict, earlier ordinary failure or consumer choice. Make terminality a method or a separate type, so that code that chooses which error to report decides it explicitly. Inside the run, cancellation may travel as a terminal marker; at the public boundary it is not an evaluation error and has no error code, and it reaches the host as the host's own cancellation (the C# engine rethrows the original `OperationCanceledException`).

- Prevents: a limit or a cancellation hidden behind an ordinary error, or work that continues after it.
- Check: review of every `Err` handler that does not propagate.

**E5 (Required). Panic only on states that no source text and no host input can reach.** Host-built syntax trees are input: their defects are KatLang errors, such as `IllegalInEval` or a depth limit, not panics. An index that comes from a program is read with `get` and reported: `[10, 20][-1]` fails with `index` (`hunt-selection-negative-index-is-bad-index`), and `[10, 20][true]` with `type` (`hunt-selection-boolean-selector-is-type`).

Outside tests, do not call `unwrap()`. An invariant panic names its invariant: `.expect("invariant: admission validated the parameter list")`, or `unreachable!("invariant: …")` in a match arm. Never use `catch_unwind` to implement behavior: a host may build with `panic = "abort"`. Integer overflow panics in debug builds and wraps in release builds (N3), `RefCell` double borrows and re-entrant cell initialization panic (O4), and a stack overflow aborts the process (O6).

- Check: `unwrap_used`, `indexing_slicing` and `panic`; review of each `expect` message; tests with hostile input.

## 6. Ownership, evaluation order and identity

**O1 (Required). Identity follows the rules that define it, never addresses or names alone.** Declarations, scopes, need cells and activations have stable IDs. Each kind of identity has its own definition, implemented once (S2), for example:

- Declaration identity follows [THE ONE DECLARATION RULE](../docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache): two written declarations are two identities however equal their bodies, a list rebuilt with the same contents is the same declaration, and an elaboration that changes a written body gets an identity of its own, shared with every elaboration of that declaration it agrees with, as the declaration comparison decides (Lean `declarationDifference?`).
- Callable identity is the declaration, its declaring scope and compatible activations (Lean `sameRepeatedCallableIdentity`); `open` counts its providers by it.
- A property-cache key holds the owner, the property's name and algorithm, and a binding context: for an exported property its owning invocation, or none, which makes the entry run-wide; for a local-only one the retained declaring binding context or, on an unactivated declaring chain, the access context and value environment (Lean `zeroArgPropertyCacheKey`).

Never key on an address (`Rc::ptr_eq`, `Rc::as_ptr`) or on a name alone. A structural hash may index candidates, but two candidates with the same hash are still compared.

- Prevents: a cache that splits one declaration into two entries, merges two into one, or shares one entry between two members.
- Check: review; the cases with `expectedCachePublications`.

**O2 (Default). Borrow to read, own to store, and share only what the semantics share.** Take `&T`, `&[T]` and `&str` parameters. Keep the elaborated program in arenas addressed by IDs, not in an `Rc` graph. It is immutable except for a deferred branch's body, which is materialized when a run selects it: add such bodies to an append-only arena with the same ID type, read through borrows that end before evaluation (O4), so evaluation never needs `&mut` access to the program. Runtime objects that the rules share for a dynamic lifetime, such as a supplied computation's one need cell or a returned callable's captured activation, live in a run-owned store addressed by IDs, or behind `Rc`. An `Rc` cycle is never freed, so a callable that captures the activation holding it leaks. A run-owned store frees everything with the run, but in a long loop memory should follow the activations the run can still reach, not the number of calls (C# partitions its run-scoped stores by binding context; see the storage-lifetime rules in [§ Zero-argument property cache](../docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache)). Use `Arc` only for values that cross threads, and write `Rc::clone(&cell)` so that sharing is visible.

- Check: review of every `Rc` that can point back to its owner; a memory test over a long loop.

**O3 (Required). A refactor keeps when, how often and in which order things are evaluated.** Demand order, evaluation counts, the first error and cache publications are observable. These idiomatic rewrites change them:

| Rewrite | What changes | Case and expected result |
| --- | --- | --- |
| Evaluate arguments with `args.iter().map(eval).collect()` before binding | Ordinary arguments run before explicit spreads, before the arity check, and even when never demanded | `hunt-need-spread-formed-before-ordinary-cells`: `F(*xs) = xs` called as `F(tick(), (tick(), tick())*)` gives `L[3, 1, 2]`; eager evaluation gives `L[1, 2, 3]`. `need-unused-ordinary-argument`: `F(x) = 10` called as `F(1 / 0)` gives `10`, not `div0`. |
| Evaluate a comparison chain pair by pair with `windows(2)` and `all` | Stops at the first false link and evaluates middle operands twice | `comparison-chain-is-eager-after-false`: `3 < 2 < true` fails with `type`. `hunt-comparison-chain-operands-once`: `S[true, 5]`, not `S[true, 7]`. |
| Copy an unevaluated argument instead of sharing its cell | Each copy runs the computation | `tick-argument-is-one-lazy-computation`: `S[7, 2, 2]`; with a copy for each read, `S[7, 3, 3]`. |
| Leave a lazy iterator where the rules complete a list | Items run late, out of order, repeatedly or not at all | `list-completes-in-written-order-and-shares`: `S[S[3, 1, 3], 1, 4]`. |
| Replace `sort_by` with `sort_unstable_by` in `order` | Equal numbers with different representations may change places | `order-is-stable`: `order((1.0, 1, 1.00))` gives `L[1.0, 1, 1.00]`. |
| Compute `avg` as `.sum()` and a division | Each step rounds | `avg-is-the-correctly-rounded-exact-mean`: `avg((1, 1e34, -1e34))` is `0.3333333333333333333333333333333333`; a running sum gives `0`. |
| Iterate a `HashMap` or `HashSet` where order is visible | The order changes between processes | Keep written order in a `Vec` or an insertion-ordered map; use a `BTreeMap` only where key order is the specified order. |
| Publish a property with `OnceCell::get_or_init` | Re-entrant evaluation panics | `hunt-cache-reentrant-explicit-call-inside-owner`: `A = tick() + if(tick() < 3, A(), 0)` read as `A, A` gives `S[4, 4]`. |

- Check: the named cases; review of any change to argument formation, collection stages, operators, loops or caches.

**O4 (Required). Interior mutability never spans evaluation.** Keep each `RefCell` borrow within one step that cannot evaluate KatLang code: holding it across evaluation panics when evaluation re-enters. Do not use `OnceCell::get_or_init` or `LazyCell` for anything that evaluation can re-enter, because re-entrant initialization panics. Model a property entry as explicit states, so that the cache rules are visible in the code: only the outermost successful qualifying evaluation publishes, a re-entrant read evaluates on its own while the entry is empty, and failures are never stored ([§ Zero-argument property cache](../docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache)). Which invocations qualify is part of the rule: an explicit zero-argument call can establish an empty entry (`hunt-cache-explicit-call-owns-empty-key`), and a callback invocation establishes none (`callback-invocation-establishes-no-cache-entry`). A need cell is a different machine: it is evaluated at most once and keeps its outcome, failure included ([call-by-need.md](../docs/design/language-rules/call-by-need.md)). Do not merge the two into one generic memo type.

- Check: review; the property-cache and call-by-need cases.

**O5 (Required). Run state is not `Clone`.** The `tick()` counter, the random stream, budgets, need cells, caches and the run store belong to one run. Never derive `Clone` or `Copy` for them: a copy repeats effects or splits memoized state without any error.

- Check: review of derives; the `tick()`, random and cache cases.

**O6 (Required). Recursion cannot overflow the stack.** In Rust a stack overflow aborts the process, with no error value and no unwinding.

- Trees: the parser keeps a live nesting limit, because it cannot check a tree it is still building. Every tree that the front end publishes or a host submits passes an iterative depth check before any recursive walk ([§ Structural depth and parser budgets](../docs/design/language-rules/evaluator-and-hosting.md#structural-depth-and-parser-budgets)).
- Programs: no tree bounds a program's own recursion, such as `F(n) = if(n == 0, 0, F(n - 1) + 1)`. Evaluation depth is a run budget that each invocation and each argument evaluation enters (a loop round charges a step instead), and stack headroom is checked too, on a thread with a known stack size or through an explicit stack. Running out is a terminal error (in C#, `EvaluationDepthExceeded` or `EvaluationStackExhausted`), never an abort ([§ Limits observe a run](../docs/design/language-rules/evaluator-and-hosting.md#limits-observe-a-run-host-stack-headroom-is-not-semantic)).
- Hidden recursion: derived `Clone`, `PartialEq`, `Hash` and `Debug`, and dropping a `Box`-linked tree, recurse too; arenas avoid recursive drops. A front-end walk over shared subtrees memoizes by node identity within one semantic context, such as a value or a callee position, so that a shared subtree is walked once per context, not once per path ([§ Shared-DAG guarantee](../docs/design/language-rules/evaluator-and-hosting.md#shared-dag-guarantee)). Evaluation never does: each occurrence of a shared expression runs as if it were a separate copy, charges included ([RUN-01](../docs/constitution/constitution.md#law-run-01)).

- Check: tests with deep nesting, deep recursion and shared subtrees; review of derives on recursive types.

## 7. Numbers, text and positions

**N1 (Required). Numbers are Decimal128 values whose representation is data.** A runtime number is an IEEE 754 decimal128 value, never held in a binary floating-point or other decimal type. Its quantum, the sign of a zero and the sign and payload of a NaN survive every operation that passes a value on. [§ Numerics](../docs/design/language-rules/evaluator-and-hosting.md#numerics) keeps these apart:

- Value: KatLang `==` (`1 == 1.0`, `0 == -0`, NaN equal to NaN) is the one "same value" relation of `==`, `contains`, `distinct`, numeric literal patterns, duplicate clause heads and repeated names whose occurrences are values; occurrences that are callables compare identity instead, and a callable beside a value is incompatible (`TypeMismatch`, or a non-match in a clause family). A repeated name keeps the first occurrence with its exact representation (`repeated-name-keeps-first-equally-rich-representative`).
- Representation: declaration comparison compares all 128 bits, so `1` and `1.0` differ there.
- Order: three relations. The ordering operators follow IEEE, so every comparison with NaN is false ([CMP-05](../docs/constitution/constitution.md#law-cmp-05)). `order` and `orderDesc` sort by a stable total preorder: NaN first ascending and last descending, equal values in input order ([COLL-06](../docs/constitution/constitution.md#law-coll-06), `nan-equality-vs-ordering`). `min` and `max` follow IEEE `minimum` and `maximum` (`min-max-signed-zero`: `S[-0, -0, 0, 0]`).
- Presentation: KatLang produces its own number text; it never comes from a library's `Display`.

So the number type implements none of `PartialEq`, `Eq`, `Hash`, `PartialOrd` and `Ord`. With any of them, a derive on a type that holds numbers, such as `Expr` or `Value`, would silently pick one relation: a derived declaration comparison would merge `A = 1` and `A = 1.0`, which THE ONE DECLARATION RULE keeps apart, and a parser test could not see a lost quantum. Give the number named methods instead, such as `value_eq`, `same_representation` and one per ordering, and key collections through newtypes such as `ByValue` and `ByRepr` whose `Hash` agrees with their `Eq`: `ByValue` hashes a canonical form, so every NaN, both zeros and every quantum of one value hash alike. Tests compare values through their raw text, as the corpus's `expectedRaw` does, or through `ByRepr`. Sort only with the total preorder: an inconsistent comparator, such as IEEE comparison with NaN, can make `sort_by` panic. Arithmetic overflow gives signed infinity (`overflow-produces-infinity`), while a literal that rounds to infinity, or a nonzero literal that rounds to zero, is a source error.

Which decimal128 implementation to use is an open dependency decision, and any choice must pass `decimal-values-and-formatting.json` and `decimal-arithmetic.json`. Lean models numbers as `Int`, so most of these cases and probes carry Lean exclusions and have no Lean oracle.

- Check: the compiler rejects a derive that needs equality or order on a number; the decimal cases; review of every conversion.

**N2 (Required). Conversions are explicit and checked.** Indexes and counts arrive as Decimal128 values, and each operation owns its rule. A selection reports `index` or `type` (E5). A count is validated before it is used. For `take` and `skip`, a non-number is `type`, and a fraction, NaN or an infinity is `illegalInEval`, as in `take([1, 2], 1.5)` (a probe in `evaluation-errors.json`); only then does the count saturate at 0 and at the length ([COLL-08](../docs/constitution/constitution.md#law-coll-08)). `repeat` rejects a negative count with `illegalInEval` (a probe in `loop-steps.json`). Narrow to a Rust integer only after the operation's validation and saturation, and never with a lossy `as` cast. Between Rust integer types, use `TryFrom` and handle the failure.

- Check: the cast lints; the selection and collection cases.

**N3 (Required). Arithmetic on quantities that programs or hosts control is checked.** Sizes, counts and budgets can come from program values or host limits; an offset into the source text cannot overflow `usize`. Overflow panics only when overflow checks are on. Release profiles turn them off, and only the workspace root's profile applies, so a library cannot rely on them. Use `checked_*` operations and map a failure to the rule's error or limit, such as `CollectionSizeLimitExceeded`.

- Check: `arithmetic_side_effects` in modules that compute sizes, counts and budgets.

**N4 (Required). Source text is measured and classified in UTF-16 code units.** Lines and columns are 1-based. A column counts UTF-16 code units, so a character outside the Basic Multilingual Plane takes two columns; `\n` ends a line and `\r` advances nothing ([§ Explicit value-type source locations](../docs/design/language-rules/evaluator-and-hosting.md#explicit-value-type-source-locations)). Source length limits count UTF-16 code units too. Rust strings are UTF-8, so:

- Compute columns with `char::len_utf16`, never from byte or `char` counts. Keep byte offsets (for slicing) and UTF-16 columns (for reporting) in separate newtypes, and slice a `&str` only at character boundaries (`str::get`).
- Decide attachment, such as that of a unary `-` or a spread marker, by source offsets, never by line and column: a `\r` changes no column but still separates two tokens.
- Classify identifier characters as [SYN-01](../docs/constitution/constitution.md#law-syn-01) does: by Unicode general category (letters Lu, Ll, Lt, Lm and Lo; digits Nd), one UTF-16 code unit at a time, so that no character outside the Basic Multilingual Plane is an identifier character. `char::is_alphabetic` and `char::is_numeric` test other properties and accept such characters. Compare names as exact text, without normalization, and record the Unicode version of the tables you use.
- A `&str` cannot hold an unpaired surrogate. How the host API receives such UTF-16 text is a decision for its design.

Check: `string_slice` in the lexer; unit tests with characters outside the Basic Multilingual Plane, with a `\r` between two tokens, and with letters that `char::is_alphabetic` accepts but SYN-01 rejects.

## 8. Conformance and review

**C1 (Required). A behavior-sensitive change names its evidence.** The change description lists the rule sections and the conformance case IDs that the change implements or could break. By default, the code that decides the behavior cites them too, for example `// conformance: argument-demand/hunt-need-spread-formed-before-ordinary-cells`. If no case pins the behavior, add one to the canonical corpus in a reviewed diff, with a hand-written expectation. Where the standalone corpus cannot express the behavior, as with host-only behavior, a malformed host-built tree or the structure of a recovered tree, write a focused implementation test instead. Report as passed only checks that exist and ran, and name the relevant checks that did not run; the table at the end of this section lists what is not built yet.

**C2 (Required). Compare structured outcomes.** A Rust runner meets every obligation in [`conformance/README.md`](../conformance/README.md): `expectedRaw` and `expectedEmittedCount` for `Evaluates`, the error category and payload for `EvalError`, and the diagnostic code and any message fragment for `ParseError`. Display text alone is never the comparison. Obligations that are easy to miss:

- Every case and every probe runs as a fresh program with the default settings, so loading is off. Only a `displayChecks` entry carries host settings, and every entry renders the same completed result.
- An `EvalError` case compares the innermost error, and for `type` an omitted payload requires that there is none.
- Every probe runs against its neutral expectation (`ok raw=… n=…` or `err <category>`).
- `expectedCachePublications` checks each count and their total, even when the run ends in an error, so the evaluator needs a test-only hook that counts publications for each binding.

**C3 (Required). A Lean exclusion is not a Rust exclusion.** A `leanExclusionReason`, on a case or on a single probe, marks a limit of the Lean model, such as Decimal128 numerics, native Math functions or a lexical rule, and `ParseError` cases have no Lean comparison at all. The Rust runner runs all of them, and a parent case's exclusion never exempts its probes.

| Available now | Not built yet |
| --- | --- |
| rustfmt, rustc and Clippy | A Rust conformance runner |
| The corpus in `conformance/features/` | Differential testing of Rust against C# on generated programs |
| The C# engine and the `katlang` CLI as a reference | Charon and Aeneas extraction in CI |
| The .NET corpus runners and the Lean `#guard` checks, which validate the corpus and the model (run them only when asked, as `AGENTS.md` requires) | A proof package (§ 9.3) |

## 9. Verification (specialized)

Read this section only for functions selected for verification; everywhere else §§ 1–8 apply unchanged. A selected function lives in a kernel crate, and its callers outside the kernel stay ordinary idiomatic Rust.

### 9.1 What each step establishes

| Step | Establishes | Does not establish |
| --- | --- | --- |
| `rustc` | Well-typed, borrow-checked Rust | Anything about KatLang |
| Charon | The crate is in Charon's supported subset; its MIR is translated to LLBC | Correctness |
| Aeneas | A pure Lean model of each function in Aeneas's `Result` monad: `ok`, `fail` for a panic or an overflowing plain operation, `div` for divergence | Agreement with KatLang. External functions are only declared, and their hand-written models are trusted. |
| Lean checks the generated files | The model is well-formed Lean | Any property of the model |
| Conformance runs | Agreement on finitely many programs, end to end | Any other input |
| A correspondence theorem | For every input that meets its preconditions, the model computes what the KatLang Lean definition computes, under a stated representation mapping | The code outside the theorem (the front end and the callers) and the trusted base: rustc's MIR, Charon, Aeneas, the Lean kernel and any hand-written models |

The [ledger](../docs/design/formal-correspondence-ledger.md) records no machine-checked bridge from any C# source to any Lean term. A theorem about an extracted Rust model would relate two Lean definitions, the generated model and the KatLang definition, and would reach the Rust source only through the trusted translation by Charon and Aeneas (K9).

### 9.2 Rules for selected functions

The documented limitations come from the Aeneas README and `documentation/` at `6aaefc2b`. The models are those of that revision: the builtin tables in `src/extract/` and the `rust_fun`, `rust_type` and `rust_trait` declarations of the Lean library in `backends/lean`.

| Rule | Level | Basis | Alternative | Revisit when |
| --- | --- | --- | --- | --- |
| K1. No `unsafe`, threads, atomics, `Arc`, locks or `async` | Required | Documented: Aeneas does not support unsafe code or concurrent code. Its documentation does not mention `async`, so treat it as unsupported | Verify a safe sequential function; test a faster or parallel version outside the kernel against it | Aeneas documents support |
| K2. The kernel crate has no dependencies and calls only standard-library items that Aeneas models, such as `Vec`, slices, `Option`, `Result`, `for` loops over a range or a slice's `iter()`, and adapters such as `enumerate` and `take`. `Rc`, `RefCell` and `Cell` have no models, `String` and `str` almost none, and neither do the iterator methods `all`, `any`, `fold`, `filter`, `sum` and `count` | Required | Documented: an unmodeled function becomes an external declaration whose model is written by hand and trusted; Aeneas's test `Issue1043IteratorMethods` shows one as an `axiom` | Pass plain data in, such as slices of enums and `usize`, and adapt types in the caller; write an explicit loop instead of an unmodeled iterator method | The model library adds the item |
| K3. No `return` inside a nested loop, and no `break` or `continue` to an outer loop | Required | Documented limitation | One helper function per loop, returning an enum | Aeneas documents support |
| K4. Never instantiate a generic type or function with a `&mut` reference, including `Self` through a trait implementation | Required | Documented: `id(&mut x)` is unsupported | Concrete-typed helpers, or return the new value | Aeneas documents support |
| K5. Keep traits, closures and trait objects out of the kernel | Default | Proof simplicity: Aeneas translates only part of them; its closure tests leave a mutably capturing closure and a generic one commented out | Plain enums and slices; names stay outside, since a count check needs parameter kinds, not names | A concrete proof needs one of them |
| K6. Every panic is a proof obligation: plain arithmetic stays provably in range, every divisor of a plain `/` or `%` is provably nonzero, every index is provably in bounds, and every `checked_*` result is matched | Required | Documented: a plain operation that overflows becomes `fail`; the library models division by zero and an out-of-bounds index as `fail` (`divisionByZero`, `arrayOutOfBounds`), and `checked_add` through `checked_rem` with `Option` | Preconditions that bound the operands, divisors and indexes | — |
| K7. Termination is part of every claim | Required | Loops and recursion can diverge (`div`) in the model | Loops with an obvious decreasing measure, extracted with `-loops-to-rec`, which the Aeneas documentation recommends for proofs | Aeneas's default loop translation gains full proof support |
| K8. Generated Lean is regenerated, never edited, and stays apart from hand-written models and proofs and out of `lean/` | Required | Generated files switch linters off with `set_option linter.… false`, which [`scripts/check-lean-linters.ps1`](../scripts/check-lean-linters.ps1) rejects in `lean/` | — | — |

A theorem that concludes `= ok r` therefore also shows that, on the inputs it covers, the function does not panic, overflow or divide by zero in a plain operation, index out of bounds or diverge. An overflow that a `checked_*` operation reports is ordinary control flow: the theorem must state the result the function returns in that branch. It says nothing about other inputs.

**K9 (Required). Every theorem names its trusted base.** A hand-written model of an external function is a trusted assumption: review it like an axiom, and list it with every theorem that depends on it. Record each theorem's exact statement and trusted base in the [ledger](../docs/design/formal-correspondence-ledger.md), and never claim more.

**K10 (Required). The kernel keeps the workspace lints.** Prefer `get` and the iterator adapters that K2 lists. Where a selected function must index directly, as a `while` loop over a slice may, put `#[expect(clippy::indexing_slicing, reason = "…")]` on that function only once a theorem shows every index in bounds for every input its callers can pass, with any remaining precondition enforced by a constructor or checked by the callers, and name the theorem in the reason; until then, use `get` and `checked_*`, which Aeneas models. Follow a Clippy suggestion whose code uses only modeled items, such as a `for` loop over `iter().enumerate()`. Where Clippy suggests an iterator method that has no model, such as `find` for `manual_find`, keep the loop and expect the lint on that function, citing K2. A modeled iterator can still cost proof work: at the pinned revision a slice iterator's `next` has no `step` specification (its `next_back` has one), so a proof over a `for` loop on `iter()` first needs that lemma. In the kernel, a plain operation that a theorem proves in range satisfies N3; where `arithmetic_side_effects` is on, expect it on that function as for indexing, naming the theorem.

Aeneas's own tests extract `Box`-recursive enums, matches over them and generic functions without `&mut`; confirm that the kernel's actual types extract at the pinned versions before depending on them. Aeneas's `Usize` has the platform's width (`System.Platform.numBits`), so a theorem must not assume 64 bits.

### 9.3 Toolchains and a future proof package

| | KatLang (`lean/`) | Aeneas `6aaefc2b` |
| --- | --- | --- |
| Lean | `leanprover/lean4:v4.35.0` | `leanprover/lean4:v4.36.0` (`backends/lean/lean-toolchain`) |
| Lake dependencies | None | Mathlib `v4.36.0` and its dependencies |
| Rust | — | Charon at the pinned `bea3fcc2`, whose `rust-toolchain` names `nightly-2026-11-25` with `rustc-dev`, `llvm-tools`, `rust-src` and `miri` |

The Lean versions differ, and whether `lean/KatLang.lean` builds with `v4.36.0` is unknown: do not assume it does.

**K11 (Required). `lean/` stays independent of any proof package.** It keeps its own toolchain, no dependencies and its own validation:

- Never add `require aeneas`, or any other dependency, to `lean/lakefile.lean`: Lake builds a workspace with the root package's toolchain, `lake update` may move that toolchain toward the dependencies' toolchains, and Mathlib would join KatLang's build.
- Never require the working `lean/` by path: Lake writes a path dependency's build output into that directory's `.lake/build`, and a different toolchain would overwrite `lean/`'s build.
- Never copy `KatLang.lean` into a proof package.

A future proof package should work like this:

- A separate Lake package outside `lean/` takes its `lean-toolchain` from Aeneas's `backends/lean`. It requires Aeneas (`subDir = "backends/lean"`) and KatLang (subdirectory `lean`) from git at pinned commits, so Lake builds both inside the package's own `.lake/packages`.
- The package keeps generated code, hand-written external models and proofs in three separate directories. It records the Rust nightly, Charon, Aeneas, KatLang and Lean versions it was checked with, and upgrades them together, regenerating the code and checking the proofs again.
- The kernel crate builds with both the workspace's stable toolchain and Charon's nightly.
- First, build KatLang's Lean library with the Aeneas toolchain in a throwaway package. If it fails, choose between an owner-approved upgrade of KatLang's toolchain, with full Lean validation, and an Aeneas commit whose toolchain matches KatLang's.

### 9.4 What Lean specifies, and what a parser proof would need

Lean starts at the core syntax tree: it has no lexer, parser, source positions, diagnostic list or loader (`SEMANTIC-ALIGNMENT.md`: "Lean consumes core ASTs and does not parse source"), and a loaded module appears in it only as one declaration wired under the prelude. Over that tree it does specify several front-end decisions, from owner selection (`selectOwnedDeclaration`), clause grouping, forwarding, lifting and the signature, `meta` and duplicate-name checks to exposure (`deriveExposure`), never-passing reads (`neverPassingReads`) and declaration comparison (`declarationDifference?`). The signature-completion kernel in `lean/KatLangArityLaws/` is a separate reference model, not the authority.

A parser proof would first need:

1. A formal lexical and line grammar: tokens and Unicode `White_Space`, THE CANONICAL NEWLINE RULE with attachment by exact adjacency, commas and same-line items, the roles of `*`, precedence and comparison chains, delimiters and grouping.
2. A Lean relation from source text to raw syntax, and from raw syntax, through the elaboration steps that Lean does not model, to the core syntax tree that those decisions read.
3. A specification of rejection: which inputs produce which diagnostic code at which UTF-16 span, and how recovery continues.
4. A model of module loading.

Until then, parser evidence is finite: the corpus's evaluating and `ParseError` cases, and focused tests of tree shape, recovery and spans. Differential testing against C# is not built yet (§ 8).

### 9.5 Example of a future claim: `acceptsItemCount`

`KatLang.CallableSignature.acceptsItemCount` in `lean/KatLang.lean` takes a signature and a `Nat` count. With a collecting parameter, it accepts any count of at least the number of non-collecting parameters, `meta` parameters included. Without one, it accepts exactly the number of parameters. Lean's evaluator does not call it: it checks arity with `needAcceptsCardinality` and `needMinimumSuppliedSlots` (through `cardinalityGate`), and `binder_minimum_is_the_signature_minimum` in `lean/KatLangArityLaws.lean` proves that, with at most one collector, the binder's minimum equals `ParameterPattern.minimumSuppliedSlots`.

The claim, in plain English: a kernel function receives a signature's parameter kinds as a slice and a count as a `usize`. Take any slice that represents a valid signature, meaning one with at most one collecting parameter (the only part of Lean's `validationError?` that can bear on counting), and any `usize` count. The extracted function returns `ok b`, never `fail` or `div`. Here `b` is Lean's `acceptsItemCount` for any signature with those kinds (normal, collecting and `meta` mapped to `.normal`, `.collecting` and `.metaRef`) and for the count's value as a `Nat`. So a fixed signature accepts exactly its parameter count, and a collecting one accepts every count of at least its non-collecting parameters.

In Aeneas's library such a claim is stated as a `spec` postcondition (`Aeneas/Std/WP.lean`). Its `Slice` type carries the bound `length ≤ Usize.max` (`Slice.property`, `Aeneas/Std/SliceDef.lean`), so a `usize` counter that steps once per parameter cannot overflow.

Such a theorem would leave these unproved:

- that the front end derives the right kinds from source, through inference, lifting and `meta`;
- that callers apply the check where and when the language checks arity: after the supply is formed and before any ordinary argument is demanded (`need-explicit-spread-precedes-arity`, `need-wrong-arity-precedes-cell-demand`);
- the counting of supplied items, spreads included, and the `ArityMismatch` payload;
- structural parameter patterns, which KatLang's binder judges level by level in Lean and C# alike (`G((a, b), *rest)`), and which a flat slice of kinds cannot express;
- agreement with Lean's evaluator: no lemma yet connects `acceptsItemCount` to `needAcceptsCardinality`;
- counts above `usize::MAX`;
- the trusted base: rustc's MIR, Charon, Aeneas, the Lean kernel and the hand-written mapping from Rust kinds to Lean's.

# Reading the KatLang Semantic Constitution

Use these fourteen principles for a first prediction. Follow the links for the deciding laws and qualifications. See the [Constitution](constitution.md), its [order of authority](constitution.md#authority) and the [law index](constitution-summary.md).

## What does an expression supply?

**Kinds of value.** Numbers, strings, Booleans, sequences, lists and call references are [immutable](constitution.md#law-val-01). KatLang never converts between kinds implicitly. Check [where Lean's integers and C#'s Decimal128 agree](constitution.md#law-formal-04).

**Collections and equality.** A [sequence of one](constitution.md#law-val-03) is its item. A [list](constitution.md#law-seq-01) keeps its boundary at every length. So `(7) == 7` is true and `[7] == 7` is false. [Equality](constitution.md#law-cmp-03) compares completed values by kind and structure, using identity for call references and their views.

**Counting supplied items.** After elaboration, each [unspread slot](constitution.md#law-sup-01) supplies one item, even `()`. For `Add(x, y) = x + y`, `Add((1, 2))` supplies one pair and raises [`ArityMismatch`](constitution.md#law-call-04). In `Add((1, 2)*)` the [spread](constitution.md#law-sup-02) opens one level, supplying two numbers. [Capture](constitution.md#law-sup-06) returns a lone item directly. [Collecting](constitution.md#law-var-01) keeps it in a list. A body with [no output rows](constitution.md#law-val-05) has no value. Rows supplying zero items give `()`.

## Which binding does a name select?

**Finding a name.** Search [owning scopes](constitution.md#law-res-01) through the prelude, then [opened providers](constitution.md#law-res-02). Consider [implicit parameters](constitution.md#law-res-04) only if both searches miss. Overlap causes [ambiguity](constitution.md#law-res-03) only when lookup reaches multiple providers at one level. A [declared member](constitution.md#law-dot-01) wins ordinary dot lookup. [Denied access](constitution.md#law-res-08) ends the search.

**Declarations and calls.** A scope sees [all its declarations together](constitution.md#law-res-10), with [one definition at most per name](constitution.md#law-prop-01). A clause family counts as one. A user callable's [identity](constitution.md#law-alg-07) includes its declaration and every activation on its declaring chain. Calls with equal arguments have distinct local bindings.

## What runs, and what is shared?

**Using a binding.** A [consumer](constitution.md#law-alg-10) can pass a binding along, read its value, project its callable identity, invoke it or [capture a written call](constitution.md#law-cr-2) with `meta`. [Projection](constitution.md#law-need-06) may evaluate a receiver without demanding the projected argument's value.

**Argument cells.** A [suspended argument](constitution.md#law-need-01) runs on first value demand. Its cell [remembers the outcome](constitution.md#law-need-02). Passing a parameter whole preserves that cell. With `F(*xs) = xs.count`, `F(1 / 0)` gives `1`. The [collector](constitution.md#law-need-07) knows how many cells it holds without reading their values. With `[xs].count` instead, the call raises `DivisionByZero`. An ignored list argument can stay unevaluated. [Building the list](constitution.md#law-seq-02) completes its items in order.

**Calls.** A [direct call](constitution.md#law-need-05) resolves its callee and forms the supply before checking the count and inspecting patterns. Spreads into argument or selector slots can transfer retained cells. An [argument view](constitution.md#law-cr-10) can [spread only there](constitution.md#law-cr-11). Callbacks and loop steps use ordinary binding. A [clause family](constitution.md#law-pat-07) continues on mismatch and stops on failure.

**Property reads and fresh calls.** Reads share [one entry per binding and owning call](constitution.md#law-prop-08), or per run when no call owns it. With `A = tick()`, `A(), A, A(), A` gives `1, 1, 2, 1`. Each [call runs afresh](constitution.md#law-prop-06). The first [fills the empty entry](constitution.md#law-prop-09) that both reads reuse. Callbacks and loop steps never fill their callee's entry. An empty call through a [value-only runtime alias](constitution.md#law-fwd-04) reads its cell.

**Failures.** A lookup miss can be an intermediate answer. A demanded expression yields a [value or failure](constitution.md#law-val-10). The [first failure raised](constitution.md#law-run-07) ends the run without partial output. Earlier host effects stand.

**Evaluation order.** Effects follow [serial execution](constitution.md#law-run-08). Each [ordinary output row](constitution.md#law-val-07) finishes before the next, and each [collection stage](constitution.md#law-coll-04) before downstream use. [`reduce`](constitution.md#law-ho-02) completes the collection, evaluates its initial value once, then runs the steps in order. Empty input returns that value without projecting the reducer. A [`while` round](constitution.md#law-loop-06) looks for its flag first.

## What does the front end decide?

**Inference and forwarding.** A [written parameter list](constitution.md#law-par-04) closes its level. [Lifting a reference into a call](constitution.md#law-par-07) in a formula depends on its role, signature and available inputs. [Forwarding](constitution.md#law-fwd-02) finds parameters by name. Written calls supply positions. Only inferring levels can gain inputs. Added forwarding parameters never capture written names.

**When checks happen.** [Initial errors](constitution.md#law-run-04) block evaluation even in unused code. A [branch owning a load](constitution.md#law-mod-10) can defer acquisition and some checks until selection. A blocked lift in a closed formula leaves a [bare demand](constitution.md#law-need-05) that fails only when reached. A [missing root input](constitution.md#law-par-03) can prevent entry to a row.

**Parsing.** Tokens, physical lines and adjacency decide the parse without runtime values or signatures. Check [`load` and contextual `meta`](constitution.md#law-syn-13) alongside the [grouping rule](constitution.md#law-syn-06).

---

> **Transparency check.** Under identical conditions, would another supported C# route change observable behavior? Check [the exceptions](constitution.md#law-run-01), [name resolution](constitution.md#law-res-09) and [the origin of a value](constitution.md#law-val-09).

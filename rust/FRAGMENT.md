# Verified execution fragment

The following [KatLang](../KatLang.ebnf) subset defines the preserved
`RustM2.Input` execution contract. Every worksheet passes through the
[full source parser](SYNTAX.md) and [program analysis](ELABORATION.md).
The executable projection reads the admitted program. More spellings
can reach the same projection outside this sufficient grammar. The
library uses the same parser for all of them.

```ebnf
program   = breaks, ( literal | declaration, line, call ), breaks ;
declaration = name, "(", [ parameter, { ",", parameter } ], ")", "=", body ;
parameter = [ "*" ], name ;
body      = literal | name | "(", body, ")" ;
call      = name, "(", [ argument, { ",", argument } ], ")" ;
argument  = leaf, [ "*" ] ;
leaf      = literal | name, "(", ")" | "(", leaf, ")" ;
literal   = "true" | "false" | "(", ")" | "(", literal, ")" ;
line      = LF, breaks ;
breaks    = { LF } ;
```

The alternatives for grouping overlap harmlessly. Only a single non-spread
expression can be grouped. The one root call itself has no enclosing group.
The body name must be a parameter. Each call names the one declaration.
No root row needs an input. An empty written parameter list is closed. Names
are distinct within a head, are compared exactly and may shadow prelude names.
A name starts with an ASCII letter or underscore, followed by those characters
or ASCII digits. Names exclude `true`, `false`, `div`, `mod`, `and`, `or`,
`xor`, `not`, `public`, `open` and the module directive `load`. A parameter
can have the same name as its declaration. The declaration itself cannot be
either root display setting (`MinDecimalPlaces` or `MaxDecimalPlaces`).

* Up to 4,096 UTF-16 code units per source keeps the memory for tokens,
  argument cells, materialized lists and evidence bounded. ASCII names avoid a
  dependency on Unicode identifier tables. Between tokens allow Unicode
  White_Space except LF, which separates the two forms and permits blank lines.
  Only LF changes the line. CR has width zero but still breaks attachment.
  Columns start at one. Spans use zero-based, half-open UTF-16 offsets,
  including CR. The [C# parser's stack budget](../docs/design/language-rules/evaluator-and-hosting.md#structural-depth-and-parser-budgets)
  of 384 weighted levels applies in reference comparisons. The native
  parser uses 8,192 weighted levels with explicit frames. For example, 2,046 pairs
  around `true` fit the fragment length bound exactly.
* The prefix collect marker touches its name. At most one parameter collects.
  The postfix spread marker touches its leaf. An empty sequence or empty list
  opens to zero positions. A Boolean opens to one ready position. A bare
  empty sequence supplies one cell.
* One declaration and one row isolate ordinary user invocation from
  inference, forwarding, modules, overloaded heads and general recursion.
  Nested applications are leaf calls with no written arguments. They exercise
  failure, suspension and fresh zero-supply publication without recursive
  syntax trees or recursive evaluation. Grouping and list traversal are iterative.
  The root call is ungrouped so its blame span is exactly the written call.
  Each declaration and call occupies one physical line. This avoids
  inferring continuation at a line break. A reference to a parameter
  demands its original binding. There is only
  one consumer per invocation, so no supplied computation can be demanded twice.
  The front end accepts repeated binders, structural heads, clause families
  and multiple body rows subject to their own rules. Running these programs
  requires a more general store.
* Two malformed families belong to this contract. On an otherwise admitted
  worksheet, a comma after the last argument reports `UnexpectedToken` at
  the closing parenthesis. Two or more collecting parameters (otherwise
  distinct names) report one `InvalidCollectingBinding` on the
  declaration name. Neither evaluates a recovered tree.

## Beyond the guarantee

All syntax errors, including errors inside pending constructs, reach the
diagnostic path before the execution bound. For example, `1 2` fails syntax
and `1 + 2` needs the numeric evaluator. Even with no retained diagnostic,
a nonzero error count blocks execution. A syntax warning alone allows
the next stage.

The supported projection accepts more source spellings than
`RustM2.Input`. For example, a comment before `()`, redundant parentheses
around the root call, a Unicode name such as `Ä`, or a call before its
declaration can now produce the same worksheet. A fluent spread such as
`Collect(*items) = items` followed by `()*.Collect` also reaches the binder.
[`View`](proofs/Relations/Projection.lean) describes the raw shape.
[`published`](katlang-kernel/src/projection.rs) also checks the resolved
references and reconstructs the executable worksheet from the admitted
body. Length, name and binding restrictions still apply. Inference and
module preparation have their own [observations](ELABORATION.md).
Evaluation of numbers, operators, strings, modules and list expressions
remains outside the fragment.

## Supply and observations

An ordinary call forms spreads left to right and checks the resulting count
before entering a body. Arity refusal records the minimum, actual count,
callee and call frames at the failing call. The [diagnostic name](../dotnet/src/KatLang/ExprNameRenderer.cs)
for a callee longer than 512 UTF-16 units is its first 512 units followed
by `…`. Parameter spelling, name resolution and publications keep the full
names. For an accepted head, the fixed
prefix and suffix retain their positions. The collector gets the middle in
order. A constant body needs no ordinary arguments. The first failing demand
ends the run. Successful zero-supply calls may publish the one root property
once per run. A later explicit invocation is fresh. Failure retains earlier
publications.

Success emits one value. Booleans render as `true` or `false`, the empty
sequence as `()` (raw `S[]`), and a collector as an exact list, including
`[]` and `[()]` (raw `L[]` and `L[S[]]`). The CLI writes one terminated
line to stdout on success, or a diagnostic to stderr on failure. Exit status
is 0 or 1 respectively. An implementation limit is explicitly labelled and
is never a KatLang error or a conformance pass.

# CoreArityAlgebra — extracted arity algebra (paper artifact)

`CoreArityAlgebra.lean` is a small, self-contained Lean 4 model that isolates
KatLang's **arity** core for a scientific paper. `CoreArityAlgebraProofs.lean`
imports those definitions and proves the small laws and executable checks. These
files are an *extraction* from the authoritative model in
[`KatLang.lean`](./KatLang.lean), not a replacement: the definitions file does
**not** `import KatLang`, so it cannot affect the real model, and it omits
everything that is not about arity (parser, evaluator, arithmetic, properties,
implicit parameters, loops, builtins, strings, and unrelated error modes).

> **History.** This document follows the extraction as it evolves. The reference
> to `arity-algebra-2026-07-13` in the note at `fa381aef` described the earlier
> sequence-only model. To follow a paper citation, read the definitions and
> proofs at the revision the paper cites.
>
> * At `ecd1b740` (2026-07-13), collecting went through `captureVariadic := capture`.
>   A singleton segment collapsed to its item.
> * `ab7d2f5d` (2026-07-18) introduced `collect := Val.list`. Collecting bindings
>   have produced exact immutable lists since then.
> * At `dada1b6e` (2026-09-21), a collector opened one level when its entire
>   segment was a single unspread sequence argument.
> * `702e7d77` (2026-09-23) removed that rule. Each argument without a spread
>   is one supplied item, whatever its value.

## The one idea

KatLang arity uses **one temporary item-supply discipline and two
receiver-purpose materializations**. `capture` reifies a supply as a canonical
stored value, `collect` preserves it as an exact list for collecting
bindings, and `spread` exposes one stored boundary as a supply:

```text
capture : Supply → Value      -- ordinary value/output capture (normalizing)
collect : Supply → ListValue  -- collecting binding (exact)
spread  : Value → Supply      -- the spread marker `e*` (one boundary)
```

The responsibilities never mix: ordinary value/output boundaries go through
`capture`, collecting bindings go through `collect`, and the spread marker is `spread`.
Grouping preserves one value boundary, spread opens one boundary, and a collecting binding
collects the resulting slots into an exact list.

`collect : Supply → ListValue` is the *conceptual* typed signature; executable
Lean gives `collect` the codomain `Val` and always constructs the result with
the `Val.list` constructor, with the refined result kind established by
theorem (`collect_is_list`) rather than by a separate top-level `ListValue`
type.

The value model carries two stored collection kinds over one supply type:

```lean
inductive Val
  | atom : Int → Val
  | seq  : List Val → Val      -- the sequence value: one value, grouped arity
  | list : List Val → Val      -- the exact list value: no normalization
abbrev Supply := List Val      -- many slots (the ungrouped, multi-output context)
```

* `Supply` is *many slots* (output slots / supplied argument slots).
* `Val.seq` is the raw *one value* constructor that groups arity structure;
  `capture` / `normalize` perform sequence normalization at ordinary value boundaries.
* `Val.list` is *one value* that stores its elements exactly.

| role                                    | operator                         |
| --------------------------------------- | -------------------------------- |
| many slots → one sequence value         | `Val.seq : Supply → Val` (the raw constructor) |
| partial projection of a sequence value's stored items | `sequenceItems? : Val → Option Supply` |
| partial projection of a list value's stored elements | `listItems? : Val → Option Supply` |
| shared openable-structure projection    | `structureItems? : Val → Option Supply` |
| the total item view (surface spread)      | `items  : Val → Supply`          |
| recursively collapse singleton sequence groups | `normalize : Val → Val`   |
| ordinary value capture                  | `capture : Supply → Val`         |
| the canonical-supply invariant          | `canonicalSupply : Supply → Prop` |
| collecting-binding collection              | `collect : Supply → Val` (always `Val.list`) |
| deconstruction-specific lone-structure opening of a supply | `openLoneStructure : Supply → Supply` |
| the one supply shape that opening rewrites | `loneStructure : Supply → Bool` |
| front / collecting / back binding kernel      | `bindPats : List Pat → Supply → Option Env` |
| call parameter binding (binds the supply as it is — values stay values) | `bindArgs : List Pat → Supply → Option Env` (the shared `bindPats` itself) |
| callback binding (the ordinary call binder) | `bindCallback : List Pat → List Val → Option Env` (`bindArgs`) |
| assignment deconstruction binding (opens a lone structure) | `bindDeconstruct : List Pat → Supply → Option Env` |

Several of these operations look superficially similar but are semantically
distinct, and the paper's terminology keeps them apart:

| Operation           | Domain          | Purpose                                    |
| ------------------- | --------------- | ------------------------------------------ |
| `structureItems?`   | value → supply? | openable-structure view (sequence OR list opens; atoms do not) |
| `items`             | value → supply  | total item view underlying surface spread (`structureItems?` with a one-item scalar fallback — `structureItems?_getD_eq_items`) |
| `normalize`         | value → value   | persistent-value normalization (sequence singletons erase; list boundaries never do) |
| `capture`           | supply → value  | ordinary value capture, `normalize ∘ Val.seq` |
| `collect`           | supply → value  | exact segment collection, always a `Val.list` |
| `openLoneStructure` | supply → supply | deconstruction-specific supply preparation (opens a lone sequence OR list) |

## The receiver split

The two binding receivers are the same front/collecting/back kernel (`bindPats`)
with different supply preparation — and the call receiver has none:

```lean
def bindArgs        (ps : List Pat) (xs : Supply)     := bindPats ps xs
def bindCallback    (ps : List Pat) (args : List Val) := bindArgs ps args
def bindDeconstruct (ps : List Pat) (xs : Supply)     := bindPats ps (openLoneStructure xs)
```

**Values stay values** (September 2026; this supersedes the collector
supply-boundary law and its `CallSupply` / `Origin` / `collectorSupply` /
`fuseCollectorSegment` call-supply preparation, which are deleted). A call's
supply holds ONE item per non-spread argument — whatever its value: an atom, a
sequence, a list, `()`, `[]` — plus the immediate items of each explicitly
spread operand (`items`), and `bindArgs` binds that supply AS IT IS: fixed
captures take one item unchanged, and a collector collects exactly its
allocated items. So `Coll((1, 2))` binds `[(1, 2)]`, `Coll(())` binds `[()]`,
`Coll(((1, 2), 3))` binds `[((1, 2), 3)]`, `Coll((1, 2), 3)` binds
`[(1, 2), 3]`, `Coll([1, 2])` binds `[[1, 2]]`, and only the spread supplies
`Coll((1, 2)*)` and `Coll([1, 2]*)` bind `[1, 2]` (`Coll([(1, 2)]*)` binds
`[(1, 2)]`: a spread-produced item is never reopened). Fixed positions are
allocated first and the collector collects the rest: `F(x, *rest)` on
`F(1, (2, 3))` binds `rest = [(2, 3)]`, on `F(1, (2, 3), 4)` it binds
`rest = [(2, 3), 4]`, and a lone sequence against a fixed position stays one
value (`Add((1, 2))` is an arity error, `Id((1, 2))` binds the pair). The
algebra's collector theorems (all in `CoreArityAlgebraProofs.lean`, namespace
`CoreArityAlgebra`, stated over `bindArgs`) are the general forms
`collector_lone_argument_is_one_item` / `collector_spread_argument_is_its_items` /
`bindArgs_lone_collecting` and `forwarding_resupplies_the_collected_supply`
(`spread(collect(S)) = S` through a lone collector), with the decided concrete checks
`collector_lone_sequence_is_one_item`, `collector_lone_list_is_one_item`,
`collector_lone_empty_values_are_one_item`, `collector_many_items_are_exact`,
`collector_spread_supply_is_collected`, `collector_spread_opening_is_one_level`, the
`collector_*_segment_*_is_exact` allocation instances and
`collector_lone_middle_is_exact_and_spread_opens`. (`KatLangArityLaws.lean` has the
production allocation laws `lone_collector_collects_every_supplied_cell` /
`lone_collecting_head_allocates_one_collector_over_its_supply`; the algebra theorems reach
production through `algebra_binder_is_the_production_allocation`, as ALLOCATION, and through
`KatLang.BindingResults.binding_result`, as the binder's RESULT; see Faithfulness.)

**The callback law** is the same binder in the algebra: a callback operation supplies each
value it passes — a `map`/`filter` element, a `reduce` element and accumulator
— as ONE ordinary argument, so `map(xs, F)` is modelled by `bindCallback ps [e]`, which is
`bindArgs ps [e]` by definition, the direct call `F(e)` (`bindCallback_eq_bindArgs`,
`callback_element_is_one_ordinary_argument`). In production,
`evalUserCallbackCallCounted` reaches the ordinary `bindNeedPatterns` — a theorem about the
evaluator's bodies (`user_callback_installs`, `user_supply_binds`,
`KatLangArityLaws/EvaluatorInstallation.lean`). For distinct names and at most one collector,
the result for Ready cells of represented values is proved under [Faithfulness](#faithfulness).
The separate S5 correspondence compares two Ready supplies of the same concrete, non-lazy
counted values formed at any two heaps
(`ready_supplies_bind_correspondingly`, `KatLangArityLaws/SupplyCorrespondence.lean`; with no
channel premise at production, `production_ready_supplies_bind_correspondingly`,
`KatLangArityLaws/SupplyCorrespondenceProduction.lean`); a
suspended written argument and its Ready value correspond only under explicit channel premises
(a Ready cell has no CALLABLE identity and no META plan). A structured element is one
argument, so a two-fixed flat callee rejects it
(`callback_two_fixed_rejects_structured_element`: `map([(1, 2)], Add)` fails
like `Add((1, 2))`), and the reducer's accumulator is one argument beside the
element (`callback_accumulator_is_one_ordinary_argument` in the algebra). A production
`reduce` step invokes the reducer with two ready values. E-42 relates this fold to ordinary invocations.

Assignment deconstruction instead opens ONE lone sequence or lone list of the
whole supply (`loneStructure` characterizes exactly that supply shape). The
receiver theorems split the whole story on that predicate:

* `receivers_agree_outside_lone_structure` — on a supply with
  `loneStructure xs = false` the receivers are equal, so the entire asymmetry
  lives in the lone-structure case;
* `deconstruct_singleton_eq_args_items` — on a single-value supply the
  deconstruction receiver binds exactly what the call receiver binds on the
  value's immediate item view (the supply of the explicit spread `F(v*)`);
* `receivers_never_same_on_lone_structure`, with its
  `receivers_never_same_on_lone_seq` / `receivers_never_same_on_lone_list`
  instances — on a lone SEQUENCE or LIST the call receiver (which keeps the one
  supplied value) and the deconstruction receiver (which opens it) NEVER both
  succeed with the same environment, for ANY pattern list, the lone collecting
  pattern included. Shared *success* is the strongest correct claim — both
  receivers can fail identically (two fixed names vs a one-item payload), so
  plain Option inequality would be false;
* `lone_collecting_disagrees_on_lone_structure` — the lone-collecting instance,
  where both modes DO succeed, so even the Option values differ: a call
  collector collects the one argument (`rest = [A]`), while deconstruction
  opens it.

The grouped/spread relation at a single collecting parameter follows:
`variadic_collect_distinguishes_spread_seq` and
`variadic_collect_distinguishes_spread_list` (`F(A)` and `F(A*)` differ for
every stored structure, a sequence and a list alike), with the exact bound
values in `variadic_collect_value_grouped` (`rest = [A]`) and
`variadic_collect_value_spread` (`rest = [a₁, …]`).

The item-view equation is deliberately receiver-level. It is not an
unrestricted source rewrite from `x, y = A` to `x, y = A*`, because a
written assignment RHS is captured into one shared value before the
deconstruction receiver runs. For the minimal boundary-sensitive case
`A = [(1, 2)]`, bare `x, y = A` opens the list once and still sees one row, so
it fails arity; `x, y = A*` spreads that row into the capture boundary,
whose singleton normalization returns `(1, 2)`, and the receiver then opens
the row and succeeds. `deconstruct_spread_capture_can_open_further` pins this
counterexample in the extraction, while `CoreTests/CollectingBindings.lean`
(`deconSpreadCaptureCanOpenSingletonStructuredElementFurther`) and
`CollectingBindingTests.cs` pin the authoritative Lean/C# surface behavior.

The extraction's values are atoms, sequences and lists. An ARGUMENT VIEW
(`R.Arguments`, a call reference's lazy view) is outside it: since issue #207
the full model unpacks a view right-hand side into its argument positions in a
step BEFORE the binder (`EvalBody.unpackedHead`, laws in
`KatLangArityLaws/ArgumentViewUnpacking.lean`), by the same allocation
(`needLevelSources`) this algebra's `bindPats` extracts. Nothing below is a
statement about a view.

`openLoneStructure` models a common one-boundary transformation applied after
a receiver has selected one structured value: in the full model it appears as
the deconstruction receiver's opening (`(Result.structureItems? value).getD
[value]`, which is `Result.spreadItems`, inside the unpacking receiver
`ParameterPattern.unpacking`) and, with the
same one-boundary behaviour, as the collection builtins' POST-BINDING view of
the bound `collection` argument (`builtinCollectionItems`). The extraction
unifies the two as one operation; that does **not** mean assignment
deconstruction and collection builtins share one runtime call path.

## Round-trip laws

The three operations compose as partial inverses, each on its own documented
domain:

```text
spread ∘ collect = id  on supplies                    (items_collect)
collect ∘ spread = id  on exact list values           (collect_items_list)
capture ∘ spread = id  on canonical non-list values   (capture_items_of_canonical_non_list)
```

The `capture` restriction is real: spreading a list and re-CAPTURING converts
it to the sequence world (`capture_items_of_list` — `x = A*` with
`A = [1, 2, 3]` gives `(1, 2, 3)`), so the unrestricted claim would be false.
The first law is what makes collecting-parameter forwarding ordinary list spread:
`Forward(*items) = Target(items*)` re-supplies exactly the collected
items with no hidden raw-supply metadata.

## Repeated spread is capture-mediated composition

A spread expression produces a *supply*, not a value, so a second postfix
spread can never apply directly. The extraction contains no surface syntax;
it represents both surface spellings of repeated spread — the stacked marker
`value**` and the grouped `(value*)*` — by the same composition through the
ordinary capture boundary:

```text
value** ≡ (value*)*              -- the surface interpretation law
spread(capture(spread(value)))   -- the conceptual composition
```

written in the extraction as

```lean
items (capture (items value))
```

This is a *semantic arity-interpretation law*, not a parser theorem: the
extraction assigns one meaning to both spellings and proves exactly how that
meaning behaves. (Parse-time lowering of the stacked spelling lives in the
C# parser; the authoritative evaluator pins the same behavior end to end —
see Faithfulness below.)

The strongest law is general. Raw Lean supplies may contain noncanonical
sequence values, and `items_capture` is honest about their normalization:

```lean
items (capture xs) = match xs with
  | []          => []
  | [v]         => items (normalize v)
  | a :: b :: t => normalizeList (a :: b :: t)
```

— `normalizeList` normalizes each member; it does not concatenate the
members' `items` views. Canonical structure boundaries therefore stay
intact, although raw redundant singleton-sequence boundaries can collapse
during that member normalization. Observable runtime supplies satisfy
`canonicalSupply`, and opening a canonical value yields a canonical supply
(`canonicalSupply_items_of_canonical`), so the observable law is the exact
cardinality split (`items_capture_of_canonicalSupply`; value level
`repeated_spread_cardinality`):

| First spread contributes    | Capture then spread    |
| --------------------------- | ---------------------- |
| zero items                  | zero items             |
| exactly one item `v`        | `items v`              |
| two or more canonical items | the same items, intact |

```katlang
()**                 # contributes no items
[]**                 # contributes no items
[[7]]**              # contributes 7 — singleton capture re-opens one boundary
[7]**                # contributes 7 — scalar neutrality
[[1, 2], [3, 4]]**   # contributes the same two intact inner lists
[[1, 2], 3]**        # preserves the list and the scalar as two items
```

> **Repeated spread is ordinary composition through capture, not recursive
> flattening.** Only a LONE canonical structured item can open one further
> boundary — through singleton capture, which returns the item itself for
> the next spread to read. A canonical multi-item supply is a fixed point
> whose structured members are never opened:
> `repeated_spread_not_recursive_flattening` pins that
> `[[1, 2], [3, 4]]**` is **not** `1, 2, 3, 4`.

The theorem family in `CoreArityAlgebraProofs.lean`:

* `items_capture` — the general raw-supply law above;
* `items_capture_of_canonicalSupply` — the canonical cardinality split;
* `repeated_spread_cardinality` — the value-level interpretation of
  `value** ≡ (value*)*`;
* `repeated_spread_zero` — the zero-item fixed point (`()**`, `[]**`; by
  `items_eq_nil_iff` those are the only zero-item spreads), with no
  canonicality premise;
* `items_capture_singleton` / `items_capture_singleton_of_canonical` /
  `repeated_spread_singleton` — the singleton law, the ONE case that can
  expose another boundary (canonicality is needed for the lone item and
  follows from canonicality of the spread value), with
  `items_capture_singleton_atom` / `repeated_spread_singleton_atom` as
  premise-free scalar neutrality;
* `items_capture_fixed_point_of_non_singleton` /
  `repeated_spread_fixed_point_of_non_singleton` and the `…_of_multi`
  specializations — the non-singleton fixed points;
* `items_eq_singleton_self_iff_atom` and `repeated_spread_fixed_iff` — the
  complete characterization: repeated spread coincides with single spread
  iff the first spread is not a singleton or its lone item is an atom;
* `repeated_spread_multi_item_fixed_point`,
  `repeated_spread_mixed_supply_fixed_point`,
  `repeated_spread_not_recursive_flattening`, and
  `repeated_spread_mixed_not_recursive_flattening` — concrete pins mirroring
  the authoritative `stackedSpread*` guards (below).

Over the authoritative `Result` model, `KatLangArityLaws.lean` § Repeated spread
over the real model proves the same family for the TOTAL production helpers the
evaluator calls — `reopenSpreadItems` (one further layer, `spread(capture(items))`)
and `reopenSpreadLayers` (one step per extra written star):
`reopen_spread_opens_only_a_lone_item` (the cardinality split),
`reopen_spread_zero`, `reopen_spread_singleton`,
`reopen_spread_fixed_point_of_non_singleton`, `reopen_spread_fixed_iff` (the
algebra's lone atom generalized to the real model's non-structures) and
`reopen_spread_is_not_recursive_flattening`; `spreadItems_canonical_of_canonical`
is the real-model `canonicalSupply_items_of_canonical`; and the grouped spelling
`(value*)*` is linked through the shallow `combineOutputSlots` of its capture arm
(`grouped_spread_layer_is_reopen`, `stacked_spread_layer_is_grouped_layer`).
That the evaluator routes both spellings through those helpers and
evaluates the operand once is proved per route (`spread_installs`, `capture_arm`,
`rows_step`, `KatLangArityLaws/EvaluatorInstallation.lean`) and run on whole
programs by CoreTests `RepeatedSpread`. Since
CallReference S2 the evaluator opens through the checked `openSpreadItems`, which
is these helpers wherever no opening exposes an argument view
(`openSpreadItems_eq_reopen`), and the stacked star is the grouped recapture for
the checked opening as well, view refusal included
(`stacked_star_is_grouped_recapture`). Over evaluation itself, `value**` and
`(value*)*` agree at production for every operand expression and entry state:
the same final state, and the same value and count, the same semantic error, or
neither completes (`KatLangArityLaws/RepeatedSpreadProduction.lean`,
`repeated_spread_expression`; `repeated_spread_supply` and
`repeated_spread_formation` for argument supplies). That is a theorem about the
authoritative model, not about this algebra. It covers values, errors and states
only: C#'s grouped spelling materializes more items, so a resource limit can
separate them
(`CaptureSpreadReviewTests.StackedAndGroupedSpreadAgreeInValueButCanDifferUnderAResourceLimit`).

## Collecting binding collects an exact list

Python's `*rest` binds to a fresh `list`, a container type distinct from the
tuples / iterables it unpacks. KatLang makes the same receiver-purpose
distinction, with its own exact collection kind: every collecting binding —
deconstruction collecting bindings (`first, *mid, last = …`) and collecting parameters
(`F(*x) = …`) — materializes the assigned item supply through `collect`:

```lean
def collect (xs : Supply) : Val := Val.list xs
```

* zero assigned items → `[]` (a visible exact value, not the invisible `()`),
* one assigned item → `[item]` (never erased to the item),
* many assigned items → `[item₁, item₂, …]`.

`collect` deliberately does **not** normalize or flatten its input: it
preserves the exact number, order, value kinds, and boundaries of the
supplied values. Canonicality of the collected list is an *invariant of the
input* (`canonicalSupply`, below), not extra work inside `collect`.

The headline exactness laws in `CoreArityAlgebraProofs.lean`:

* `collect_is_list` — stable result kind and exact elements;
* `collect_length` — exact length;
* `collect_singleton` / `collect_singleton_seq` / `collect_singleton_list`
  with `collect_singleton_ne_item` — singleton preservation for EVERY value
  kind (`collect [v] = [v] ≠ v`), which keeps one remaining structured row
  distinct from the row's own elements (`first, *rest = 1, (2, 3)` binds
  `rest = [(2, 3)]`; `1, [2, 3]` binds `[[2, 3]]`; `1, ()` binds `[()]`;
  `1, []` binds `[[]]`);
* `items_collect` — the open/collect round trip;
* `collect_spread_concat_exact` / `collect_congr` — provenance independence:
  the result depends only on the assembled supply, never on which source
  structures were spread to produce it.

**The generic binding law.** `bindPats_collecting_split` and `bindPats_collect_exact`
establish segment collection for every single-collecting parameter list at once: for
collecting-free `front`/`back` and any supply `frontVals ++ mid ++ backVals` with
matching fixed lengths,

```lean
bindPats (front ++ Pat.collecting r :: back) (frontVals ++ mid ++ backVals)
  = some (bindFixed front frontVals ++ (r, collect mid) :: bindFixed back backVals)
```

— the fixed captures bind positionally from the front and the back, and the
single movable collecting binding collects exactly the middle supply, for empty, singleton,
and multiple middles and for leading/middle/trailing positions
(`bindPats_leading_collecting`, `bindPats_middle_collecting`, `bindPats_trailing_collecting`,
`bindPats_lone_collecting` are the shape instances). The environment is stated
structurally, so the algebra needs no name-uniqueness premise. KatLang excludes
repetitions involving a collector. For a repeated ordinary name, all arguments
must carry one callable identity or all must be value-only with equal counted
values. Production retains the first cell (NEED-04). The extraction omits this check.

The Lean algebra permits a lone collecting binding:
`bindArgs [Pat.collecting "x"] xs` is the single collecting parameter
`F(*items)`, and the lone-collecting assignment `*all = 1, 2, 3` reaches
the same shape through the deconstruction receiver (`bindDeconstruct`),
collecting the complete supply as one exact list. The generic law is stated
over `bindPats`, the shared kernel, and `bindArgs` IS that kernel, so the
collector's `mid` is always exactly the supplied items
(`bindArgs_lone_collecting`): one item per non-spread argument, a lone
sequence included (`collector_lone_argument_is_one_item`).

## Canonical values and the canonical-supply invariant

`Val.seq` is deliberately the *raw* constructor: the algebra needs it to state
section laws such as `sequenceItems? (Val.seq xs) = some xs` and to model
pre-normalization structure. Observable KatLang sequence values, by contrast,
are **canonical**: every construction/capture boundary that stores or returns a
newly built sequence value goes through `capture` / `normalize`. In the full
model, the spread expression's value, its reopening layers and the loop result
apply the deep `Result.normalize`, while output rows, the
written `.capture` arm, written-slot reification and selection combine with the
*shallow* singleton-erasing `combineOutputSlots`; the two agree exactly on
canonical items (`combineOutputSlots_eq_capture_iff_canonical` over `Result`), and the
combined items are canonical by a theorem of whole runs over the full model
(`runResult_canonical`, `production_canonical`, `KatLangArityLaws/CanonicalValuesProduction.lean`;
item internals are never renormalized). A literal-unwritable singleton orphan such as a stored `(5)` is
therefore never observable (`normalize_idempotent`, `orphanFree_normalize`,
`capture_canonical`, `capture_orphanFree`). Exact list values carry no orphan
rule at all: `[x]` is literal-writable, so `orphanFree` checks only their
elements. Equality stays ordinary structural equality; comparison does not
normalize its operands, and a list never equals a sequence value
(`list_ne_seq`).

The supply-level face of the same story is `canonicalSupply`
(`normalizeList xs = xs`, equivalently every member is a `normalize` fixed
point — `canonicalSupply_iff_forall`): the abstract `Supply` type admits raw
non-canonical members, but observable runtime supplies are canonical, and the
invariant is closed under the algebra's operations:

* `canonicalSupply_normalizeList` — normalization produces canonical supplies;
* `canonicalSupply_items_of_canonical` — opening a canonical value yields a
  canonical supply (`open` preserves the invariant);
* `normalize_collect_of_canonicalSupply` — collecting a canonical supply is
  already canonical, with `collect_orphanFree_of_elements` as the
  orphan-freedom face and `normalize_collect_items_of_canonical` as the
  end-to-end composition. This is the precise sense in which `collect` needs
  no normalization of its own — and the full model's `collectSegment` (and the C#
  collector cell's materialization) likewise store their supply unchanged.

## Zero-item spreads are neutral

`()` and `[]` are exactly the values whose spread contributes no items
(`items_eq_nil_iff`), and both materialization boundaries ignore such an
open wherever it is inserted:

* generic: `capture_zero_item_spread_neutral`, `collect_zero_item_spread_neutral`
  (over any `items v = []`);
* sequence instances: `capture_empty_spread_neutral`,
  `capture_atom_empty_spread` (`(n, ()*) == n`);
* list instances: `capture_empty_list_spread_neutral`,
  `capture_atom_empty_list_spread` (`(n, []*) == n`).

The unspread values stay visible one-item slots (`E(())` collects `[()]`,
`E([])` collects `[[]]`), while their spreads vanish (`E(()*)` and
`E([]*)` collect `[]`) — neutrality is a property of the *spread* supply,
never of the value itself.

## Faithfulness

**Proved correspondence (FORMAL-07, October 2026).** The ALLOCATION step of the
algebra's shared binder `bindPats` (hence `bindArgs` and `bindCallback`) is no longer only
cross-checked, under its guard: `KatLangArityLaws.lean`
(§ Model-C production binder laws) proves
`algebra_binder_is_the_production_allocation`, which states that
`bindPats ps xs` — hence `bindArgs` and `bindCallback`, which are it by
definition — equals the production Model-C allocation `needLevelSources`
read at algebra values (a fixed pattern its item, the collector `collect` of
its slice), and that it is defined exactly when the production cardinality
gate accepts and the level has at most one collector. The production binder
that consumes that allocation is a total definition of `KatLang.lean` since
the same change, so this is a theorem about the ALLOCATION step of the binder
the evaluator calls — not about the binder's result, which is the next paragraph. The algebra models no
repeated-name constraint (a `Pat` list may repeat a name, and `bindPats` then
binds every occurrence positionally, while the production binder compares the
occurrences, NEED-04, so on such a head `bindPats` success says nothing about
production success), no structural or literal pattern, and no VALUE demand. R5 connects
the total public `demandNeed` collector arm to `NeedDemand.materialize` by
`KatLang.NeedControl.Production.demand_specialization` and `collector_specialization`, and
proves its exact list construction with `collector_success` in
`KatLangArityLaws/NeedControl.lean`. Since R7 the `demandNeedRecursive` driver is a body of the total core;
`makeCollectionListResult = (collectSegment ·, 1)` is a theorem
(`make_collection_list_result_is_collect_segment`). `result_collect` in
`KatLangArityLaws/BindingValues.lean` proves that `collect` corresponds to `collectSegment`.
The proof excludes `bindDeconstruct`'s `openLoneStructure`. Production deconstruction is the
unpacking arm of `bindNeedOne` (`Result.spreadItems` of the demanded value),
cross-checked only.

**Binding results (Q-66 item 1, December 2026).** `KatLangArityLaws/BindingResults.lean` compares
what the two binders return, for every head of distinct names with at most one collector and every
supply length. `binding_result` states that `bindArgs ps xs = some env` if and only if the production
call side binds cells of those values and reading the returned addresses, through the evaluator's own
demand, gives the names and values of `env`. `binding_rejection` states that `bindArgs ps xs = none`
if and only if the production binder reports the arity mismatch, in the state it started from.
`KatLangArityLaws/BindingValues.lean` embeds `Val` into `Result` (`result`): the embedding is injective
and commutes with normalization, and a value is canonical here exactly when its image is canonical
there. For a repeated name the two results differ (`repeated_name_counterexample`), and the algebra
still has nothing for structural or literal patterns, callable identity or suspended arguments.
Row E-9 of `docs/design/formal-correspondence-ledger.md` holds the exact statements. The algebra stays a
model: the evaluator is the semantics.

Every other behaviour encoded as a theorem was cross-checked against the real
evaluator in `KatLang.lean`, including the subtle points (the C# names mentioned
below are historical: Model C deleted `CollectSegment`, `CreateCollectingCapture`,
`BuildCallArgumentInputs` and `collectVariadicCallItems`, and the Lean pre-Model-C Ready
binders were retired on 2026-10-12; production collectors materialize through
`makeCollectionListResult`, which is `(collectSegment ·, 1)` by
`make_collection_list_result_is_collect_segment`):

* `collect` is exact: a collecting parameter that collects exactly one item binds the
  one-element list (`H(x, *rest) = rest` on `H(1, 2)` gives `rest = [2]`),
  the empty segment is the empty list (`H(1)` gives `rest = []`), and
  two-or-more items stay `[…]`. In `KatLang.lean` the shared helper is
  `collectSegment` (reached through `makeCollectionListResult`); the C# collector cell
  (`Evaluator.CollectorCell`) materializes the same exact list (the former `CollectSegment` /
  `CreateCollectingCapture` were deleted with Model C).
* `bindArgs` consumes the call's supplied slots exactly, with no exception:
  `F(A)` is ONE argument, while `F(A*)` explicitly spreads `A` into its items
  before binding. A single stored sequence or list value against fixed
  parameters is therefore an arity error (`Add(A)` fails; `Id(A)` binds the
  value whole), and a single-collecting call distinguishes `F(A)`
  (`rest = [A]`) from `F(A*)` (`rest = [a₁, …]`) for a stored sequence and a
  stored list alike (`Coll(((1, 2), 3))` is `[((1, 2), 3)]`). In `KatLang.lean`
  every user-algorithm call, callbacks included (`evalUserCallbackCallCounted` feeds `readyNeed`
  cells to `evalNeedUserSupply`), and every clause-family attempt (`selectNeedFamilyBranch`,
  family mode) binds through the Model-C binder `bindNeedPatterns`; builtin callees bind by
  their argument roles instead. The binder's allocation `needLevelSources` is proved to be
  `bindPats` under its guard (`algebra_binder_is_the_production_allocation`), its result is compared
  with `bindArgs` in `binding_result`, and its collector
  cell materializes through `makeCollectionListResult = (collectSegment ·, 1)`.
* `bindDeconstruct` is `bindPats ∘ openLoneStructure`: assignment
  deconstruction is an unpacking receiver, so a single sequence- or
  list-valued right-hand side is opened and matched element-by-element.
  Receiver-level opening is exactly one boundary. A written RHS spread first
  passes through the ordinary shared-value capture boundary, so the surface
  bare/spread forms can differ on a singleton structured element as described
  above; the extraction does not hide that lower capture-boundary detail.
  This opening is deconstruction-specific — `bindArgs` (calls) does
  not open — so it does **not** leak into calls (`G(A)` keeps `A` as one
  argument).
* After the receiver-specific supply preparation, call and deconstruction collecting
  bindings share the SAME collection rule: both are `bindPats`, whose single
  collecting case materializes through `collect`
  (`bindArgs ps = bindPats ps`,
  `bindDeconstruct = bindPats ∘ openLoneStructure` — definitional in
  `CoreArityAlgebra.lean`). Only deconstruction prepares its supply: it opens
  a lone structure of either kind before any allocation, while a call binds
  its supply as it is.
* `structureItems?` mirrors the authoritative `Result.structureItems?`, and
  `openLoneStructure [v]` is definitionally
  `(structureItems? v).getD [v]`
  (`openLoneStructure_single_eq_structureItems?_getD`); the full model proves the analogous
  `Result` identity `(Result.structureItems? v).getD [v] = Result.spreadItems v`
  (`spreadItems_extends_structureItems`), the view its deconstruction receiver opens with.
* Repeated spread is capture-mediated: the authoritative evaluator applies
  each extra written star by re-capturing the previous star's supply
  (`Result.normalize ∘ Result.sequenceValue`) and re-spreading
  (`Result.spreadItems`) — exactly the extraction's
  `items (capture (items v))`, since `items` mirrors `Result.spreadItems`
  and `capture` is `normalize ∘ Val.seq`. The guards
  `stackedSpreadAgreesWithGroupedCompositionalForm`,
  `stackedSpreadMultiItemFixedPoint`, and
  `stackedSpreadMixedSupplyStaysUnopened` in `CoreTests/ListValues.lean` (CoreTests target) pin the same
  behavior end to end through the real spread evaluation path, including
  the direct `A**` = `(A*)*` equality on the multi-item fixed point. The
  re-capture-and-spread step is the total `reopenSpreadItems`, whose laws are
  theorems over `Result` (see the repeated-spread section above), and CoreTests
  `RepeatedSpread` checks every one-to-three-star spelling against it.

See the provenance table in the file header for the exact `KatLang.lean`
correspondences, and `KatLangArityLaws.lean` for the theorems over the real `Result` model
(value-level collection, round trips and canonicality of collected lists) and the FORMAL-07
Model-C production binder laws (allocation, cardinality gate, plain binding, and the production
collector laws). The binder's demand order (R3) is proved in the `KatLangArityLaws/`
submodules over an external boundary trace; this algebra models none of it (it has no
demand, no repeated-name constraint and no clause search).

## Build / validate

The definitions and checks are wired as isolated Lean library targets in
[`lakefile.lean`](./lakefile.lean):

```powershell
# from the lean/ directory
lake build CoreArityAlgebra
lake build CoreArityAlgebraProofs
```

It is also included in the repo-wide validation script:

```powershell
# from repo root
pwsh .\scripts\validate-all.ps1
```

The proof file contains no `sorry`, `admit`, `axiom`, or `native_decide`: every
check is closed by elementary tactics (`rfl`, `decide`, `simp`, `omega`, and
small structured case analyses).

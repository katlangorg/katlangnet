# Decimal128 Math domain audit · C73

**2026-12-20 · Option C.** Started on clean `main` at `27dea2fe8d6acaad7c49ab867099dcd1da2b2ca0` with .NET SDK 11.0.101 and Microsoft.NETCore.App 11.0.1 on Windows. V3 applies because the result of a numerical operation changes. [OP-07](../constitution/constitution.md#law-op-07) specifies domain results for every Decimal128 implementation. Approximation accuracy is a separate contract.

## Baseline method

Before production edits a temporary focused xUnit probe enumerated [BuiltinRegistry.MathMembers](../../dotnet/src/KatLang/BuiltinRegistry.cs). The inventory still has 14 unary and six binary functions plus one constant. Each case ran cleanly parsed KatLang through `Evaluator.RunFlat` for the qualified member and prelude alias. The probe compared invariant numeric text (including zero sign) or the innermost error type. It checked random intervals and integrality without comparing samples. For deterministic calls it also recorded raw Decimal128 results where a corresponding library operation exists and the controls fit.

- The 36 inputs comprised `0`, `-0`, `±0.00`, `1`, `1.00`, `-1`, `±2`, `8`, `±0.5`, `±2.50`, `±exp(20000)`, `sqrt(-1)`, both signs of the least subnormal and largest finite number, both neighbors of ±1, `1 - 1`, `1e-6176 / 10`, `1 + 1e-34`, `pi / 2`, `±20000`, `±1e34`, `1e34 + 10`, `6176` and `6177`. For each binary member the first 17 inputs crossed all 36 in both orders, giving 935 distinct pairs of source expressions.
- Of 6,115 member rows, 3,499 had independent checks for named domain outcomes, identities or controls. The rest supplied observations, with representative results reviewed below. There were no alias discrepancies or leaked host exceptions. A second 72-pair typed `Log` probe included both NaN signs and a signaling NaN. Another 24 source checks covered related operations and precedence.
- The [registry and domain tests](../../dotnet/tests/KatLang.Tests/MathDomainTests.cs) reconcile the signatures below with the runtime. [MathAliasEvaluationTests](../../dotnet/tests/KatLang.Tests/MathAliasEvaluationTests.cs) and [EvaluatorMathTests](../../dotnet/tests/KatLang.Tests/EvaluatorMathTests.cs) cover ordinary calls and argument order. The table gives representative **observations**. Only the requirements column and the cited laws determine conformance. Each row keeps the existing implementation unless marked **fix**.

## Member results

Here `N` means NaN, `∞` means positive infinity, and `±0` denotes separate trials.

| Math member | Prelude signature | Observed before the change | Required behavior and disposition | Evidence |
| --- | --- | --- | --- | --- |
| `Abs` | `abs(x)` | −2.50 → 2.50, −0 → 0, −∞ → ∞, N → N | Keep magnitude and quantum | [Aliases][aliases] |
| `Ceil` | `ceil(x)` | −0.5 → −0, 0.5 → 1, ±∞ and N unchanged | Keep rounding toward +∞ | [Math][math] |
| `Floor` | `floor(x)` | −0.5 → −1, 0.5 → 0, −0 → −0, ±∞ and N unchanged | Keep rounding toward −∞ | [Math][math] |
| `Round` | `round(value, digits)` | (−2.50, 0) → −3, (−0.00, 2) → −0.00, (N, 2) → N, (∞, N) fails | Keep ties away, nonnegative whole digits and large-count clamp | [Numerics][num] |
| `Sign` | `sign(x)` | ±0 → 0, ±∞ → ±1, N → N where raw Sign throws ArithmeticException | Keep NaN guard | [Domains][domains] |
| `Sqrt` | `sqrt(x)` | 1 → 1, −0 → −0, −1 and −∞ → N, ∞ → ∞ | Negative inputs give N | [Domains][domains] |
| `Exp` | `exp(x)` | ±0 → 1, 20000 and ∞ → ∞, −20000 and −∞ → 0 | Keep overflow and gradual underflow | [Numerics][num] |
| `Pow` | `pow(x, y)` | (−2, 2) → 4, (−2, 0.5) → N, (N, 0) → 1, (−0, −1) fails where raw Pow gives −∞ | Finite negative bases with finite non-integral exponents give N. Keep OP-09 identities, parity, certification and zero-base error | [Powers][num], [delegation][log] |
| `Ln` | `ln(x)` | 1 → 0, ±0 → −∞, −1 and −∞ → N | Keep zero pole and negative-domain N | [Logarithms][log] |
| `Lg` | `lg(x)` | 1e−6176 → −6176, ±0 → −∞, −1 and −∞ → N | Same domain as Ln | [Logarithms][log] |
| `Log` | `log(value, base)` | (8, 2) → 3, (1, 0.5) → −0, (1, ±0) → −0, (0, 0.5) → ∞ | **Fix** all nonpositive or unit bases to require N. Keep valid zero signs and poles | [Logarithms][log] |
| `Sin` | `sin(radians)` | ±0 → ±0, 1 → ≈0.84, ±∞ → N | Keep radians and sampled accuracy | [Numerics][num] |
| `Cos` | `cos(radians)` | ±0 → 1, 1 → ≈0.54, ±∞ → N | Keep radians and sampled accuracy | [Numerics][num] |
| `Tan` | `tan(radians)` | ±0 → ±0, π rounded then halved → ≈−1.79e33, ±∞ → N | Keep finite evaluation near a pole. A rounded angle misses the exact singularity | [Math][math] |
| `Asin` | `asin(x)` | −0 → −0, ±1 → ≈±π/2, outward neighbors and ±∞ → N | Outside [−1, 1] give N | [Endpoints][trig] |
| `Acos` | `acos(x)` | 1 → 0, −1 → ≈π, outward neighbors and ±∞ → N | Outside [−1, 1] give N | [Endpoints][trig] |
| `Atan` | `atan(x)` | ±0 → ±0, 1 → ≈π/4, ±∞ → ≈±π/2 | Keep radians and endpoint limits | [Math][math] |
| `Atan2` | `atan2(y, x)` | (±0, 0) → ±0, (±0, −0) → ≈±π, (∞, −∞) → ≈3π/4 | Require positive zero at (0, 0). Preserve other quadrants | [Domains][domains] |
| `Random` | `random(start, end)` | (−1, 1) in bounds, (0, −0), non-finite bounds and overflowing width fail | Keep RAND-03 finite checks before drawing | [Stream][random] |
| `RandomInt` | `randomInt(start, end)` | (−2, 2) whole in bounds, fractional, non-finite, reversed, equal or oversized bounds fail | Keep RAND-03 whole bounds within ±1e34 and no draw on rejection | [Stream][random] |
| `Pi` | `pi` | Both names give 3.141592653589793238462643383279503 | No input domain. Keep rounded 34-digit constant | [Aliases][aliases], [numerics][num] |

## Compatibility and dispatch

All 16 mismatches were the same defect. For a value equal to one and a base equal to zero the raw library returned `-0E-6176`. KatLang reduced this to `-0`. It now gives `NaN`. The trials included both zero signs, alternate quanta, cancellation, arithmetic underflow and rounding to one. Consequently `log(1, 0) == 0` changes from true to false and `log(1, 0) == sqrt(-1)` from false to true under CMP-05. Other nonpositive bases and representations of one already gave NaN in the sample. Valid `log(1, 0.5)` remains `-0` and `log(1, 2)` remains `0`.

**Source trace.** [ApplyMathNative](../../dotnet/src/KatLang/Evaluator.Expressions.cs) checks the base independently after both wrapper reads and type checks. It keeps existing NaNs (including their sign) and applies `CanonicalizeMathResult` once. The registry builds one native wrapper per function. The [async twin](../../dotnet/src/KatLang/Evaluator.Async.cs), opened names, aliases, dot fallback and callbacks reach it. [LoopExprPlan](../../dotnet/src/KatLang/Optimizations/Loops/LoopExprPlan.cs) falls back for native calls. Its power operator and the [ordinary operators](../../dotnet/src/KatLang/Evaluator.Loops.cs) use [EvalPow](../../dotnet/src/KatLang/Evaluator.cs), including [certified integer and near-one helpers](../../dotnet/src/KatLang/Decimal128Numerics.cs). No log folding path was found. [Demand tests](../../dotnet/tests/KatLang.Tests/ArgumentDemandOrderTests.cs) exercise six routes. An invalid first random bound stops the next read, and the [scripted stream tests][random] check no draw on rejection.

**Related observations.** `0 / 0`, `1 div -0` and `1 mod (1 - 1)` gave DivisionByZero. `0 ^ -1` gave IllegalInEval and `0 ^ 0` gave 1. Overflow of `±1e6144 * 10` kept its sign. [Collection operations](../../dotnet/src/KatLang/Evaluator.Builtins.cs) gave NaN for the sum of opposite infinities and infinity for the mean of infinity and zero. Both extrema propagated NaN and selected −0 for the minimum and 0 for the maximum of opposite zeros. Both sorts kept tied zeros in input order with NaN first ascending and last descending. `range(-0, 1.0)` yielded 0 and 1 while a NaN bound failed with IllegalInEval. These paths need no changes.

## Limits and portability

The base `+Infinity` lies outside the finite valid-base rule and the invalid-base family. Observed `log(1, exp(20000))` is `0`, while `log(2, exp(20000))` is `NaN`. A future decision could require NaN throughout or retain the one exception. Recommend retaining current behavior pending a separate decision. The three other signed-zero pairs of `atan2` follow the observed signed branches above. If specified further, prefer those quadrants over collapsing all four pairs to positive zero. Neither question changes C73. Approximation samples, platform NaN encodings and these extra conventions are outside the new guarantees.

Run [the shared JSON cases](../../conformance/features/decimal-arithmetic.json) `log-invalid-base-is-nan`, `logarithm-domain-and-zero-signs` and `math-domain-results` and all their probes as fresh programs under the [portable comparison rules](../../conformance/README.md). Classify NaN, check infinity and zero signs, compare structures, emitted counts and typed errors. No .NET oracle is needed. The exclusions apply only to Lean's integer model. Check valid approximations separately with independent high-precision references as in the [series tests][log].

[domains]: ../../dotnet/tests/KatLang.Tests/MathDomainTests.cs
[aliases]: ../../dotnet/tests/KatLang.Tests/MathAliasEvaluationTests.cs
[math]: ../../dotnet/tests/KatLang.Tests/EvaluatorMathTests.cs
[num]: ../../dotnet/tests/KatLang.Tests/Decimal128NumericsTests.cs
[log]: ../../dotnet/tests/KatLang.Tests/Decimal128NearOneLogarithmTests.cs
[trig]: ../../dotnet/tests/KatLang.Tests/Decimal128InverseTrigTests.cs
[random]: ../../dotnet/tests/KatLang.Tests/Randomness/SeededRandomnessTests.cs

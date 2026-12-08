# Route CP — `L-goldbach-kc-shift-lem44-zeta-sums` (Goldbach desk, 19 pts)

Date: 2026-12-08. Author: agent-76 (scout). Scratch: `work/goldbach/scratch_lem44/`.
Corpus: `work/goldbach/fp_full/formal-papers-main/PaperLib` (+ `work/goldbach/tc/TauCeti-…`).

Target (frozen, conjunction):

* **(1)** `∃ C₄ > 0, ∀ M ≥ 2, ∀ u v, M ≤ u ≤ v ≤ 2M, ∀ w, 1 ≤ |w| ≤ M → ‖∑ n∈Ioc ⌊u⌋ ⌊v⌋, n^{I w}‖ ≤ C₄·M/|w|`.
* **(2)** `∀ δ ∈ (0,1/2], ∃ x₀ ≥ 3, ∀ x ≥ x₀, ∀ M, x^δ ≤ M ≤ x, ∀ u v, M ≤ u ≤ v ≤ 2M, ∀ w, M ≤ |w| ≤ 5x² → ‖∑ n∈Ioc ⌊u⌋ ⌊v⌋, n^{I w}‖ ≤ M^{1−δ²/600}`.

Throughout `n^{I w} = exp(I w log n) = stdExp(w log n/(2π))`, because the corpus defines
`stdExp α = exp(2π i α)` (`PaperLib/NumberTheory/Analytic/FareyArcs/Defs.lean:207`).
All A, λ (exponent-pair parameters) below are therefore scaled by a harmless 2π / constants.

---

## 0. Verdicts (one line each)

| part | verdict |
|---|---|
| (1) | **PROVABLE from corpus.** Direct corollary of the first-derivative test. C₄ = 20 (even 14) works. Glue ≈ 150 lines, no new mathematics. |
| (2) | **PROVABLE from corpus only for δ ∈ [δ\*, 1/2] with δ\* ≈ 0.1443** (9 significant digits: 0.14426). For δ < δ\* **no exponent pair in the corpus works** and the needed large-frequency estimate is **missing from the corpus**. The statement itself is true and has huge numerical margin (truth: ‖S‖ ≲ √M). |
| vendoring | **No problem.** Cheapest route: **8 helper files, 0.33 MiB** (all PaperLib, no TauCeti!); with `DerivativeTest` for part (1): **11 files, 0.42 MiB**. Limits are 64 files / 8 MiB (+ 2 MiB main). Full BProcess-based route (only needed if the missing lemma is formalized later): 61 files / 1.41 MiB, or 64 files / 1.49 MiB together with `DerivativeTest` — still inside limits, but unnecessary for the reachable half. |

---

## 1. Part (1): provable — exact instantiation

Let `S = ∑ n ∈ Finset.Ioc ⌊u⌋ ⌊v⌋, (n:ℂ)^(I*w)`. Since `M ≥ 2`, `u ≥ M`, we have `n > u ≥ 2`,
hence every `n` in the range satisfies `n ≥ 3` (so `n ≠ 0`, `log n` is well defined and positive).

### 1.1 The phase bridge (cheap local lemma; do **not** import `DiscreteScaleInvariance`)

The corpus has `Complex.cpow_I_mul_logFreq`
(`PaperLib/Analysis/FunctionalEquation/DiscreteScaleInvariance.lean:546`), but that file lives in
`Analysis/FunctionalEquation` and is expensive to vendor. Prove it locally (it is the same 8 lines):

```lean
private lemma cpow_I_mul_eq_stdExp {n : ℕ} (hn : n ≠ 0) (w : ℝ) :
    (n : ℂ) ^ (Complex.I * (w : ℂ)) = stdExp (w * Real.log n / (2 * Real.pi)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn', ← Complex.ofReal_log (Nat.cast_nonneg n), stdExp_def]
  congr 1
  push_cast
  field_simp
  ring
```

(If Mathlib's `cpow_def_of_ne_zero` has the other argument order, use `mul_comm` first; the
dropped file proves exactly `(x:ℂ)^(I*ω) = cos(ω log x) + I sin(ω log x)` for `x > 0`.)

### 1.2 The test to cite

`CircleMethod.norm_sum_Icc_stdExp_le_first_deriv_abs`
(`PaperLib/NumberTheory/ExponentialSum/DerivativeTest.lean:213`):

```
{a b : ℤ} {f f' : ℝ → ℝ} {lam : ℝ}
(hlam0 : 0 < lam) (hlam_half : lam ≤ 1/2)
(hderiv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
(hmono : MonotoneOn f' (Icc a b) ∨ AntitoneOn f' (Icc a b))
(hrange : ∀ x ∈ Icc a b, lam ≤ |f' x| ∧ |f' x| ≤ 1 - lam)
⟹ ‖∑ n ∈ Icc a b, stdExp (f n)‖ ≤ 1 + 1/lam
```

(Equivalently one can use `CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau`,
`KusminLandau.lean:253`, with `k = 0`, `θ = λ`, after proving the ℕ-form of the test via MVT. That
drops the only file `DerivativeTest` adds — see §3; either is fine.)

### 1.3 Instantiation

```lean
-- a := (⌊u⌋₊ + 1 : ℤ), b := (⌊v⌋₊ : ℤ)   [convert Ioc to Icc: Finset.Ioc m N = Finset.Icc (m+1) N]
-- f x := w * Real.log x / (2 * Real.pi),   f' x := w / (2 * Real.pi * x)
-- lam := |w| / (4 * Real.pi * M)
```

Checks (all routine real/floor arithmetic):

* `1 ≤ |w| ≤ M` ⇒ `0 < λ` and `λ ≤ 1/(4π) ≤ 1/2`.
* `x ≤ ⌊v⌋ ≤ v ≤ 2M` ⇒ `|f' x| = |w|/(2π x) ≥ |w|/(4π M) = λ`.
* `x ≥ ⌊u⌋+1 > u ≥ M` ⇒ `|f' x| ≤ |w|/(2π M) ≤ 1/(2π) ≤ 1 − λ` (since `λ ≤ 1/(4π)` and
  `1/(2π) + 1/(4π) < 1`).
* `f' = (w/(2π))·x⁻¹` is monotone if `w ≥ 0` and antitone if `w ≤ 0` on `[1, ∞)`.
* `HasDerivAt (fun x ↦ w * Real.log x / (2π)) (w/(2πx)) x` for `x > 0` (`Real.hasDerivAt_log`).
* `Nat.floor` facts: `u ≥ M ≥ 2 ⇒ ⌊u⌋ ≥ 2`; `⌊v⌋ ≤ v ≤ 2M`; `⌊u⌋+1 > u`.

Then
`‖S‖ ≤ 1 + 1/λ = 1 + 4π·M/|w| ≤ (1+4π)·M/|w|`, since `M/|w| ≥ 1`.
**Take `C₄ = 20`** (or 14). Empty-range case (`⌊v⌋ < ⌊u⌋+1`) is trivial; `S = 0`.

No sign split is needed because the absolute-value form of the test handles `w < 0` (the bridge
lemma also holds for negative `w`: only `n > 0` is required).

Sanity check of the numerics: `sup_{1≤|w|≤M} |S|·|w|/M` is tiny (e.g. `M=1000`, `w=1`: ratio
≪ 1), consistent with C₄ = 14. There is **no hidden obstruction**: at `w ≈ M` the phase derivative
is `|f'| ≈ 1/(2π) < 1`, so no constructive-interference/stationary-phase problem arises.

---

## 2. Part (2): the crux is the range `w/M` unbounded. Partial verdict: δ ≥ 0.1443 only.

### 2.1 Reduction to an inequality on the exponent pair

Fix `δ ∈ (0, 1/2]` and take `B := u`, `h := v − u` (so the corpus exponent-pair estimate applies
**verbatim** to our range: `∑_{n∈Ioc ⌊B⌋ ⌊B+h⌋}` with `⌊u+h⌋ = ⌊v⌋`). For the phase
`g(x) = (w/(2π))·log x` (sign of `w` handled by conjugation) the monomial scale parameter is
`A = |g'(B)| = |w|/(2πB)`; the log-phase witness is `hasMonomialSmoothScaleOrder_log`
(`ExponentPairOrder.lean`, `s=1, A=B⁻¹`) scaled with `HasMonomialSmoothScaleOrder.const_mul`.

`CircleMethod.IsGKExponentPair.bound` (`ExponentPairOrder.lean:1074`) gives, for **any** corpus
pair `(κ,λ)` and any `ε > 0` tolerance,

```
‖S‖ ≤ C·(A^κ·B^λ + A⁻¹).
```

Now `A ≤ |w|/(2πM)`, `B ≤ v ≤ 2M`, `A⁻¹ = 2πB/|w| ≤ 4π` (because `|w| ≥ M`). Hence

```
‖S‖ ≤ C′·( (|w|/(2πM))^κ · (2M)^λ + 1 ) ≤ C″·|w|^κ·M^{λ−κ} + C″.
```

Using `x^δ ≤ M` (so `x ≤ M^{1/δ}`) and `|w| ≤ 5x²`:

```
‖S‖ ≤ C‴·M^{λ + κ(2/δ − 1)}.
```

**Therefore part (2) follows from a corpus exponent pair `(κ,λ)` with**

```
                 λ + κ·(2/δ − 1)  <  1 − δ²/600.          (★)
```

(For each fixed `δ` we may use a different pair; `x₀` then absorbs all constants.)

This is the whole crux the task description warned about: at `w ≍ M` an exponent pair gives
`M^κ(w/M)^λ = w^κ M^{λ−κ}`, but `w` is allowed to be as large as `5x² ≍ M^{2/δ}`, so the `w^κ`
factor must be paid for by `κ` being *small* relative to `δ`.

### 2.2 Which corpus pairs exist, and their exact coverage

Explicit pairs in the corpus:

| file | pairs |
|---|---|
| `ExponentPairOrder.lean` | `(0,1)`, `(1/2,1/2)` (= `isGKExponentPair_zero_one`, `_half_half`) |
| `AProcess.lean:973,981` | `(1/6,2/3)`, `(1/14,11/14)` |
| `BProcess.lean:1277–1310` | `(2/7,4/7)`, `(1/9,13/18)`, `(13/40,11/20)`, `(1/20,33/40)`, `(13/106,75/106)`, `(11/53,33/53)` |
| `BourgainExponentPair.lean:60` | `(13/84 + ε, 55/84 + ε)`, `0 < ε ≤ 29/84` |

Closure rules (`AProcess.lean:780`, `BProcess.lean:1267`):

```
A(κ,λ) = ( κ/(2κ+2), (κ+λ+1)/(2κ+2) ),     B(κ,λ) = (λ−1/2, κ+1/2)  [λ>1/2 or κ=1/2].
```

Key mechanism: with `r := (1−λ)/κ` one has **exactly** `r(A(κ,λ)) = r + 1` and
`κ(A(κ,λ)) ≈ κ/2`, while `B` *decreases* `r`. So the only way to make `κ` small for large
`R := 2/δ − 1` is iterating `A`: `(★) ⟺ κ_n·(n + r₀ − R) > δ²/600` where `n` is the number of
`A`-iterations. The deficit decays like `2^{−R}` as `δ → 0`, so a threshold is unavoidable.
(`IsGKExponentPair.pos_or_eq_one` proves `κ=0 ⇒ λ=1`, i.e. the trivial pair `(0,1)` is the only
`κ = 0` pair and it fails `(★)` for every `δ > 0` by exactly `δ²/600`.)

Exact computation (`scratch_lem44/threshold.py`, `pairs.py`; exact rationals, bisection):

* family `A^n(1/14,11/14)` (needs only `AProcess.lean`): **δ\* = 0.14426**
* family `A^n(1/20,33/40)` (needs `BProcess.lean`): **δ\* = 0.14328**
* exhaustive search over all words in `A,B` of length ≤ 12 (378 pairs): the A-iterates of the
  `(1/20,33/40)` family are best; no word does better. Bourgain's pair has
  `λ+3κ = 94/84 > 1` at `δ=1/2`, so it never helps here.

Sample table (family `A^n(1/14,11/14)`; compare with target `1 − δ²/600`):

| δ | n | κ_n | λ_n | exponent `λ_n+κ_n(2/δ−1)` | target `1−δ²/600` | ok |
|---|---|---|---|---|---|---|
| 0.50 | 1 | 1/30 = 0.033333 | 13/15 = 0.866667 | 0.966667 | 0.999583 | ✓ |
| 0.40 | 2 | 1/86 = 0.011628 | 161/172 = 0.936047 | 0.983871 | 0.999733 | ✓ |
| 0.30 | 4 | 1/350 = 0.002857 | 685/700 = 0.978571 | 0.994751 | 0.999850 | ✓ |
| 0.20 | 7 | 0.000355 | 0.996269 | 0.999511 | 0.999933 | ✓ |
| 0.16 | 10 | 8.88e−5 | 0.998890 | 0.999908 | 0.999957 | ✓ |
| 0.15 | 10 | 4.44e−5 | 0.999401 | 0.999948 | 0.999962 | ✓ |
| 0.146 | 11 | 2.22e−5 | 0.999678 | 0.999960 | 0.999964 | ✓ |
| **0.144** | — | — | — | **1.000000** | 0.999965 | ✗ |

**Verdict:** part (2) is provable from the corpus **iff `δ ≥ 0.14426…`** (for `δ` up to `1/2`).
For `δ < 0.14426` no exponent pair in the corpus (including all closure iterates and Bourgain's)
satisfies `(★)`; the requirement tends to `κ = 0, λ = 1` as `δ → 0` and `(0,1)` fails by exactly
the `δ²/600` slack.

### 2.3 The statement is nevertheless TRUE for small δ (so nothing is wrong with the frozen target)

Numeric check of `S(M,w) = ∑_{M<n≤2M} e^{i w log n}` (`scratch_lem44/limits.py`), relevant regime
`w ≥ M ≥ x^δ`:

| M | w | \|S\| | target `M^{1−δ²/600}` (at δ = 0.5) |
|---|---|---|---|
| 10⁵ | 10⁵ | 2.33 | 9.95·10⁴ |
| 10⁵ | 10⁶ | 399 | 9.95·10⁴ |
| 10⁵ | 10⁷ | 385 | 9.95·10⁴ |
| 10⁵ | 10¹⁵ (=M³) | 97 | 9.95·10⁴ |
| 10⁴ | 10¹² (=M³) | 37 | 9.99·10³ |

i.e. empirically `‖S‖ ≲ 1.3·√M` for **all** `w ≥ M`, uniformly up to `w/M` huge. `√M` is far
below `M^{1−ε}`. (This is the classical van der Corput B-transform/stationary-phase range: a log
phase with `w ≥ M²` has all its "stationary points" at `n = w/(2πk)`, and the transformed sum is
again of log type with dual parameters `(length w/M, frequency w)`.)

### 2.4 The missing theorem (exactly)

For `δ < 0.14426` one needs a bound that is **not of exponent-pair type**. The minimal missing
lemma (any exponent `1−η`, `η > 0`, or even `1/2 + η` suffices; `η = 0` is false):

```lean
-- Missing in PaperLib as an exported sum bound:
∃ C : ℝ, 0 < C ∧ ∀ (B w : ℝ) (h : ℝ), 1 ≤ B → 1 ≤ h → h ≤ B → B*B ≤ |w| →
  ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (w * Real.log n / (2 * Real.pi))‖ ≤ C * Real.sqrt B
```

What the corpus *does* have, and why it does not immediately close the gap:
`CircleMethod.norm_sum_Ioc_stdExp_sub_legendreDual_le` (`BProcess.lean:530`) is a full
quantitative B-process transformation: for 5th-order `s`-monomial phases with `g'(B) < 0`, it
replaces the sum by the weighted Legendre-dual sum with error
`O(√(B/A) + 1 + log(2A+2) + A⁻¹)`. For the log phase (`c = w/2π`, `A = c/B`) that error is
`O(√(2π)·B/√w)`, which is `O(√M)` in the regime `w ≥ M²` — **good**. But the dual sum is again a
log-phase sum (the B-process has log phases as a fixed point: dual parameters are
`length A = c/B`, `frequency c`), and there is **no exported estimate closing the recursion**.
No other file in `PaperLib/NumberTheory/ExponentialSum/` gives a `M^{1−η}` bound for
`∑ n^{iw}` with `w ≫ M²` (checked: KthDerivative, HigherDeriv, HigherDerivativeTest, VanDerCorput,
WeylInequality, WeylDifferencing, ReciprocalPhase, LegendreDualPhase, StationaryPhase* — all are
either exponent-pair A-process estimates like `w^κ M^{λ−κ}`, or van der Corput tests whose leading
term `(N−M)λ^{1/(2^k−2)}` *grows* with `w` and whose second term only gives
`M^{1−2^{−(k−2)}+(k−1)/(2^k−2)}` with `k ≤ 4`, i.e. only `δ ≥ 1/2`-type coverage — insufficient).

Mathematical status of the missing lemma: **known mathematics**, routine for a specialist
(Poisson summation + stationary phase / van der Corput B-process, or Weyl/vdc applied twice);
the truth is `‖S‖ ≍ √M` at the boundary `w ≍ M²`. Formalization cost: ~100–200 lines of
stationary-phase bookkeeping on top of the existing BProcess machinery, which would add its
import closure (61 files / 1.41 MiB, still within limits — see §3).

---

## 3. Vendoring cost (measured, not estimated)

Method: `scratch_lem44/closure3.py` — transitive `import` closure over the two library roots
`PaperLib = fp_full/formal-papers-main/PaperLib` and
`TauCeti = tc/TauCeti-d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti`; Mathlib imports excluded
(assumed present on the consumer). Platform limits: **64 helper files, 8 MiB total, main file
2 MiB.**

### Recommended (cheap) route

Starts: `PaperLib.NumberTheory.ExponentialSum.AProcess` + `PaperLib.NumberTheory.ExponentialSum.DerivativeTest`:

```
11 files, 437,057 B = 0.42 MiB     -> 11 ≤ 64 OK,  0.42 ≤ 8 MiB OK,  10x slack
  PaperLib.NumberTheory.ExponentialSum.ExponentPairOrder     75,732
  PaperLib.NumberTheory.ExponentialSum.KusminLandau          61,708
  PaperLib.NumberTheory.ExponentialSum.AProcess              59,888
  PaperLib.NumberTheory.ExponentialSum.DerivativeTest        57,050
  PaperLib.NumberTheory.ExponentialSum.VanDerCorput          46,286
  PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum     35,258
  PaperLib.NumberTheory.Analytic.FareyArcs.Basic             28,294
  PaperLib.Algebra.BigOperators.ByParts                      23,323
  PaperLib.NumberTheory.ExponentialSum.ExponentPair          22,894
  PaperLib.NumberTheory.Analytic.FareyArcs.Defs              16,715
  TauCeti.Algebra.BigOperators.Finset.PartialSum              9,909
non-Mathlib external imports: none.  missing-from-disk: none.
```

Without `DerivativeTest` (re-prove the ℕ-form first-derivative test from
`KusminLandau.lean:253` in the main file, ~60 lines): **8 files, 346,775 B = 0.33 MiB**, and
**zero TauCeti files are needed** except none at all in that case (all 8 are PaperLib).

### If the missing small-δ lemma is later added (using BProcess's stationary-phase machinery)

```
BProcess closure:            61 files, 1,473,667 B = 1.41 MiB
+ DerivativeTest closure:    64 files, 1,493,949 B = 1.49 MiB   (= exactly the 64-file cap)
```
Fits, but with no slack. This is *not* on the critical path.

Main file: our two proofs + bridges ≈ 300–600 lines ≈ 100–250 KB ≪ 2 MiB. **Verdict: vendoring
is not a blocker.**

---

## 4. Concrete plan

### File layout (one main file + vendored helpers)

```
Lemma44ZetaSums.lean
  import PaperLib.NumberTheory.ExponentialSum.AProcess          -- pulls ExponentPairOrder,
                                                                -- ExponentPair, KusminLandau
  import PaperLib.NumberTheory.ExponentialSum.DerivativeTest    -- optional, see §3
  -- local bridges:
  --   cpow_I_mul_eq_stdExp                     (8 lines, §1.1)
  --   hasMonomialSmoothScaleOrder_const_log     (10 lines: hasMonomialSmoothScaleOrder_log
  --                                              + HasMonomialSmoothScaleOrder.const_mul)
  --   nat-form first-derivative test            (only if we drop DerivativeTest)
  -- §1 part (1): C₄ := 20
  -- §2 part (2): for δ in [δ*, 1/2], pick n(δ), chain .aProcess, use IsGKExponentPair.bound
  -- final: ⟨part1, part2⟩
```

### Order of attack

1. **(easy, ~150 lines)** Bridges + part (1). Cite
   `norm_sum_Icc_stdExp_le_first_deriv_abs` (`DerivativeTest.lean:213`) with
   `a = ⌊u⌋+1`, `b = ⌊v⌋`, `f = w log x/(2π)`, `f' = w/(2πx)`, `λ = |w|/(4πM)`;
   take `C₄ = 20`. Compile check early (this half is independent of everything else).

2. **(medium, ~250 lines)** Part (2) generic exponent-pair accounting, with `(κ,λ)`, `(★)` as an
   explicit hypothesis: build `HasMonomialSmoothScaleOrder` for `x ↦ (w/(2π)) log x` on
   `[B,B+h]` (`B = u`, `h = v−u`); handle `h < 1` (≤ 1 term) and `w < 0` (`star_stdExp`);
   instantiate `.bound` (`ExponentPairOrder.lean:1074`) at `s = 1`; then the algebra
   `A^κB^λ ≤ C·M^{λ+κ(2/δ−1)} ≤ M^{1−δ²/600}` for `M ≥ M₀` (using `w ≤ 5x²`, `M ≥ x^δ`);
   conclude with `x₀ := max 3 (M₀ + 1)`-type choice.

3. **(medium, ~200 lines)** Pair selection: start from
   `isGKExponentPair_one_fourteenth_eleven_fourteenths` (`AProcess.lean:981`) and apply
   `IsGKExponentPair.aProcess` (`AProcess.lean:780`) `n` times, with `n` chosen by a **case split
   on δ** (about 10 intervals covering `[0.1443, 0.5]`; n ≤ 10, cf. table §2.2). In each case
   `(★)` is a rational/real inequality: `linarith`/`norm_num` with the interval bound on δ.
   This is the only place where a careful numeric/`norm_num` budget is needed
   (κ_n, λ_n have denominators ≈ 10⁵–10⁶ — fine for `norm_num`).

4. **(glue, ~50 lines)** Assemble the conjunction; check no `sorry`/`axiom`.

5. **(research, optional, blocks δ < 0.1443)** Prove the missing lemma of §2.4 on top of
   `BProcess.lean` (B-process + closing estimate for the dual log-phase sum). This is the only
   piece of genuinely new work; until it exists the frozen ∀δ statement cannot be discharged.

Compile loop: local edit → scp → `lake env lean` on `ssh sonmi-office` (repo
`~/Mathematics for Leidekun/lean`, Lean v4.36.0, Mathlib fc4f59e5 — same as corpus pin, so vendored
files should compile). Helper count is 11 or 8, so plain `lake env lean Lemma44ZetaSums.lean`
works without any lakefile surgery.

### Honest scope statement

The frozen theorem is a conjunction and `(1) ∧ (2_{\delta≥δ*})` does **not** imply it. With currents
corpus the target is reachable **only up to the missing §2.4 lemma**. Recommended order is still
1→2→3 because that gives a complete, `sorry`-free proof of part (1) and of the `δ ≥ 0.1443`
sub-case of (2) — 100 % of part (1) and the bulk of the technical content of part (2).

---

## 5. Notes / risks / gotchas

* **2π convention**: the frozen summand is `exp(i w log n)`, the corpus's `stdExp` is
  `exp(2π i α)`. Everywhere above the phase is `w log n/(2π)`. Getting this wrong changes all
  constants by 2π (no effect on verdicts, but it will break `norm_num` equalities).
* `⌊u⌋`/`⌊v⌋`: part (2) needs **no floor manipulation at all** — set the real `B := u`, `h := v−u`;
  then `⌊B⌋ = ⌊u⌋` and `⌊B+h⌋ = ⌊v⌋` literally. Part (1)'s `Ioc→Icc` bridge is 3 lines
  (`Finset.Ioc_eq_Icc_succ`-style).
* The pair theorem requires `1 ≤ B`, `1 ≤ h`, `h ≤ B`: `u ≥ M ≥ x^δ > 1`, `h ≤ M ≤ u`; `h < 1` is
  a ≤ 1-term triviality.
* `IsGKExponentPair.bound`'s constant `C` is existential. Near `δ*` the exponent margin is
  ~10⁻⁶, so `x₀ = C^{1/10^{-6}}` is astronomically large — legal (`x₀` is ∃-quantified), but if the
  final constant-juggling in Lean is painful, restrict the honest fragment to `δ ≥ 0.2`
  (margin ≥ 4·10⁻⁴). It does not solve the frozen ∀δ statement either way.
* **Why no exponent pair can save small δ** (for the report's claim): `(★)` for a fixed pair fails
  as `δ → 0`; for A-iterates the best possible deficit is `max_n κ_n(n+r₀−R) ≈ c·2^{−R}` with
  `R = 2/δ−1`, which is `< δ²/600` for `δ < 0.1443`; B-iterations decrease `r`, and `κ=0` forces
  `λ=1` (`IsGKExponentPair.pos_or_eq_one`). Exhaustive word search (up to length 12) confirms.

---

## 6. Evidence / reproducibility

Scratch scripts (all in `work/goldbach/scratch_lem44/`):

* `limits.py` — numeric `|∑_{M<n≤2M} n^{iw}|` table (§2.3). Key data: `(M,w)=(10⁵,10⁷) → 385`,
  `(10⁵,10¹⁵) → 97`, all ≪ `M^{1−δ²/600} ≈ 10⁵`.
* `pairs.py` — enumerates exponent-pair closure (A/B words, 378 pairs), computes
  `min_{pairs} λ+κ(2/δ−1)` vs `1−δ²/600` for a δ grid; shows OK for δ ≥ 0.15, FAIL for δ ≤ 0.14.
* `threshold.py` — exact rational A-iterate families, bisection for δ\* = 0.14328
  (`(1/20,33/40)` family) and 0.14426 (`(1/14,11/14)` family); n(δ) table (§2.2).
* `closure3.py` — import-closure/byte census over PaperLib+TauCeti roots (§3).

Key corpus signatures used (verified by reading source):

* `CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau` — `KusminLandau.lean:253`
* `CircleMethod.norm_sum_Icc_stdExp_le_first_deriv_abs` — `DerivativeTest.lean:213`
* `CircleMethod.norm_sum_Ioc_stdExp_le_kth_deriv` — `KthDerivative.lean:859`
* `CircleMethod.norm_sum_Ioc_stdExp_le_vanDerCorput` — `HigherDeriv.lean:1150`
* `CircleMethod.IsGKExponentPair` / `.bound` — `ExponentPairOrder.lean:1037/1074`
* `CircleMethod.IsGKExponentPair.aProcess` — `AProcess.lean:780`;
  `isGKExponentPair_one_fourteenth_eleven_fourteenths` — `AProcess.lean:981`
* `CircleMethod.IsGKExponentPair.bProcess` — `BProcess.lean:1267`
* `CircleMethod.hasMonomialSmoothScaleOrder_log` — `ExponentPairOrder.lean` (A = B⁻¹ for `Real.log`);
  `HasMonomialSmoothScaleOrder.const_mul` — `ExponentPairOrder.lean:144`
* `CircleMethod.norm_sum_Ioc_stdExp_sub_legendreDual_le` — `BProcess.lean:530`
* `stdExp`/`stdExp_def` — `PaperLib/NumberTheory/Analytic/FareyArcs/Defs.lean:207`
* `Complex.cpow_I_mul_logFreq` — `PaperLib/Analysis/FunctionalEquation/DiscreteScaleInvariance.lean:546`
  (exists, but prove locally instead of importing)

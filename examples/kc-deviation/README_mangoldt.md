# `L-goldbach-kc-deviation-smoothed-mangoldt-l2` — solved

Status: COMPILES on the Lean server (Lean v4.36.0 / Mathlib fc4f59e5, same as the platform),
no `sorry`, no new axiom, statement unchanged.

## Deliverable

`KcDeviationSmoothedMangoldtL2.lean` — drop it into the platform checkout at
`lean/Conjectures/Goldbach/KcDeviationSmoothedMangoldtL2.lean`.
It declares exactly one public target, whose name equals the module's name:

```lean
namespace Conjectures.Goldbach
theorem KcDeviationSmoothedMangoldtL2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N →
      let F := fun x : ℝ => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ));
      (∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2) = (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)) ∧
      (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)) ≤ C * N * Real.log (3 * N)
```

with `C = 100` supplied explicitly. `#print axioms` reports
`[propext, Classical.choice, Quot.sound]`.

## Closure

| item | size |
|---|---|
| `KcDeviationSmoothedMangoldtL2.lean` (new) | 31,084 bytes, 620 lines, 1 file |
| `import Conjectures.Goldbach.ContinuousParseval` | existing verified platform module (7,712 B, already in `verified-imports.json`) |
| `import Mathlib` | pinned library |

Everything else (including the Chebyshev weighted bound) is inside the single new file; no
`PaperLib`/`TauCeti` vendoring is needed.

## Proof route

1. **Parseval half.** `F` is the `tsum` of `term k x = Λ k e^{-k/N} e(kx)`. Summability from
   `Λ k ≤ log k ≤ k` and `summable_pow_mul_geometric_of_norm_lt_one`; the finite partial sums obey
   `∫_0^1 ‖∑_{k<m} term‖² = ∑_{k<m} (Λ k e^{-k/N})²` by the existing module
   `Conjectures.Goldbach.ContinuousParseval`; dominated convergence
   (`MeasureTheory.tendsto_integral_of_dominated_convergence` with constant bound
   `S² = (∑' Λ k e^{-k/N})²` on `volume.restrict (Ioc 0 1)`) passes to the limit; uniqueness of
   limits gives `∫_0^1 ‖F‖² = ∑' (Λ k)² e^{-2k/N}`.
2. **Chebyshev half.** `m = ⌈N⌉`, blocks `j·m < k ≤ (j+1)·m`: on a block
   `Λ k² e^{-2k/N} ≤ e^{-2j} Λ k log((j+1)m)`, so the block is at most
   `e^{-2j} log((j+1)N) ψ((j+1)N) ≤ e^{-2j} log((j+1)N)(log4+4)(j+1)(4N/3)`. Regrouping by
   `Finset.sum_range_add`/`Nat.div_add_mod`, majorants `(j+1) ≤ 2^j`, `(j+1)² ≤ 4^j`,
   `e^{-2} ≤ 3/16`, geometric sums by `tsum_geometric_of_lt_one`, and
   `Real.tsum_le_of_sum_range_le` give `≤ 100·N·log(3N)`.

## Verification harness

- `CheckMain.lean` (fast tree, module `KcSmoothed.KcDeviationSmoothedMangoldtL2`)
- `CheckFinal.lean` (platform layout; `example : (by classical exact P) := theorem`, i.e. the
  exact recorded-statement term the platform's `CheckLemma` builds, plus `#print axioms`)
- `sync_and_build.ps1` / `prepare_remote.ps1` / `build_remote.sh`: remote pipeline used

Last build log (`BUILD_LOG.txt`):
```
MAIN_EXIT:0 / OLEAN_OK
'Conjectures.Goldbach.KcDeviationSmoothedMangoldtL2' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18253 jobs).        # lake build +Conjectures.Goldbach.KcDeviationSmoothedMangoldtL2, platform tree
FINAL_EXIT:0
FINALCHECK_EXIT:0
```

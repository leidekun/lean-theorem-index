# `zetaSum_firstDeriv_bound` — standalone Lean proof (part 1 of `L-goldbach-kc-shift-lem44-zeta-sums`)

**Status: COMPILES on the Lean server (sonmi-office), no `sorry`, no new axioms.**

- Compiler: Lean `v4.36.0`, Mathlib `fc4f59e5` (the same Mathlib pin as the formal-papers corpus).
- Build root on server: `~/Mathematics for Leidekun/lean`, artifact tree under `Lem44/`.
- Verification (`CheckMain.lean`): `#check` prints the exported statement, `#print axioms` reports
  only `[propext, Classical.choice, Quot.sound]` — the three standard Lean axioms, no `sorryAx`.

## What was proved

```lean
theorem zetaSum_firstDeriv_bound :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ M : ℝ, 2 ≤ M → ∀ u v : ℝ, M ≤ u → u ≤ v → v ≤ 2*M →
      ∀ w : ℝ, 1 ≤ |w| → |w| ≤ M →
        ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * (w : ℂ))‖
          ≤ C₄ * M / |w|
```

Proof: `C₄ = 20`. Phase `φ n = w * log n / (2π)` so `n ^ (I*w) = stdExp (φ n)`; the discrete
Kusmin–Landau first-derivative test `CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau`
(KusminLandau.lean:253) is applied with `λ = |w| / (4πM)` on the integer range
`(⌊u⌋, ⌊v⌋] ⊆ [M, 2M]`. Forward differences are `(w/2π)·(log(n+1) − log n)`; the standard
estimates `1/(n+1) ≤ log(n+1)−log n ≤ 1/n` and antitonicity of `log(n+1)−log n` give the
required Kusmin–Landau hypotheses (`k = 0` for `w > 0`, `k = -1` for `w < 0`). Concludes with
`1 + 1/λ = 1 + 4πM/|w| ≤ 20 M/|w|`.

## Files

| file | purpose |
|---|---|
| `ZetaSumFirstDeriv.lean` | the proof (source of truth; imports `PaperLib.…` as in the corpus) |
| `CheckMain.lean` | verification harness (`#check`, `#print axioms`) |
| `prepare_remote.ps1` | rebuilds `remote/Lem44` from the corpus, rewriting `PaperLib.→Lem44.PaperLib.` on import lines |
| `build_remote.sh` | server-side build script (compiles deps if needed, then main + check) |
| `sync_and_build.ps1` | one-shot: refresh tree, tar, scp, run `build_remote.sh` over ssh |
| `remote/Lem44/…` | exact tree shipped to the server (ProofLib closure with rewritten imports) |
| `build.log` | last build output (green: `MAIN_EXIT:0`, `OLEAN_OK`, `CHECK_EXIT:0`) |
| `closure_report.txt` | transitive `PaperLib` closure: **3 files, 106,717 bytes** |

## Transitive PaperLib closure

```
28,294 bytes  PaperLib.NumberTheory.Analytic.FareyArcs.Basic
16,715 bytes  PaperLib.NumberTheory.Analytic.FareyArcs.Defs
61,708 bytes  PaperLib.NumberTheory.ExponentialSum.KusminLandau
------------------------------------------
3 files, 106,717 bytes; TauCeti closure: 0 files.
```

Exactly 5 Mathlib modules are additionally imported (all present in the prebuilt `.lake`):
`Analysis.Calculus.Deriv.MeanValue`, `Analysis.SpecialFunctions.Complex.CircleAddChar`,
`Analysis.SpecialFunctions.Trigonometric.Bounds`, `NumberTheory.DiophantineApproximation.Basic`,
`Topology.Order.IntermediateValue` (transitively), plus the few Mathlib files imported directly by
`ZetaSumFirstDeriv.lean` (`Floor.Ring`, `Real.Pi.Bounds`, `Complex.Log`, `Log.Basic`, `Pow.Complex`).

## Reproduce

```powershell
# from work/goldbach/scratch_lem44_proof
powershell -NoProfile -ExecutionPolicy Bypass -File .\sync_and_build.ps1
```

The remote build is `build_remote.sh`; it extracts `~/lem44.tgz` into `<lean>/Lem44` and runs

```bash
LEAN_PATH="$LEANDIR:$(lake env printenv LEAN_PATH | tail -1)" \
  lean -o Lem44/ZetaSumFirstDeriv.olean Lem44/ZetaSumFirstDeriv.lean
```

Note: plain `lean file.lean` type-checks but does **not** emit an `.olean`; the `-o` flag is required.

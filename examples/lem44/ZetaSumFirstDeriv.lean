module

public import PaperLib.NumberTheory.ExponentialSum.KusminLandau

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# First-derivative bound for the shifted zeta sums `∑ n ^ (I * w)`

This file proves the standalone reusable lemma underlying part 1 of the frozen task
`L-goldbach-kc-shift-lem44-zeta-sums`:

* `zetaSum_firstDeriv_bound` : there is `C₄ > 0` such that for all `M ≥ 2`, all
  `M ≤ u ≤ v ≤ 2M` and all `1 ≤ |w| ≤ M`,
  `‖∑_{⌊u⌋ < n ≤ ⌊v⌋} n ^ (I * w)‖ ≤ C₄ * M / |w|`.

The proof is an instantiation of the discrete Kusmin--Landau first-derivative test
`CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau` with the logarithmic phase
`w * log n / (2π)`, whose forward differences are comparable to `|w| / n` by the
standard logarithm estimates.

No `sorry`, no new axioms.
-/

public section

/-- The logarithmic phase `w * log n / (2 * π)` attached to the summand `n ^ (I * w)`. -/
private noncomputable def logPhase (w : ℝ) (n : ℕ) : ℝ :=
  w * Real.log (n : ℝ) / (2 * Real.pi)

private lemma logPhase_apply (w : ℝ) (n : ℕ) :
    logPhase w n = w * Real.log (n : ℝ) / (2 * Real.pi) := rfl

/-- Bridge between the complex power `n ^ (I * w)` and the standard additive character
evaluated at the logarithmic phase. -/
private lemma natCast_cpow_eq_stdExp {n : ℕ} (hn : 0 < n) (w : ℝ) :
    (n : ℂ) ^ (Complex.I * (w : ℂ)) = CircleMethod.stdExp (logPhase w n) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn'.ne'),
    ← Complex.ofReal_log hn'.le, logPhase_apply, CircleMethod.stdExp_def]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Forward differences of the logarithmic phase. -/
private lemma logPhase_fwdDiff_eq (w : ℝ) (n : ℕ) :
    logPhase w (n + 1) - logPhase w n =
      (w / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
  rw [logPhase_apply, logPhase_apply]
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma log_diff_pos {n : ℕ} (hn : 0 < n) :
    (0 : ℝ) < Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := Real.log_lt_log hn' (by linarith : (n : ℝ) < (n : ℝ) + 1)
  linarith

private lemma log_diff_eq_log_one_add_inv {n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.log_div (ne_of_gt (by linarith : (0 : ℝ) < (n : ℝ) + 1)) hn'.ne']
  congr 1
  rw [add_div, div_self hn'.ne']

private lemma log_diff_le_inv {n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [log_diff_eq_log_one_add_inv hn]
  have h := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 1 + 1 / (n : ℝ) from add_pos one_pos (div_pos one_pos hn'))
  have he : (1 : ℝ) + 1 / (n : ℝ) - 1 = 1 / (n : ℝ) := by ring
  linarith

private lemma inv_succ_le_log_diff {n : ℕ} (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hn' hn1)
  have hinv : Real.log ((n : ℝ) / ((n : ℝ) + 1)) = -Real.log (1 + 1 / (n : ℝ)) := by
    have he : (n : ℝ) / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ := by
      field_simp [hn'.ne', hn1.ne']
    rw [he, Real.log_inv]
  rw [hinv] at h
  have he2 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
    field_simp [hn1.ne']
    ring
  rw [he2] at h
  rw [log_diff_eq_log_one_add_inv hn]
  exact neg_le_neg_iff.mp h

/-- The logarithmic difference `log (n+1) - log n` is antitone in `n`. -/
private lemma log_diff_antitone {n₁ n₂ : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (hle : n₁ ≤ n₂) :
    Real.log ((n₂ : ℝ) + 1) - Real.log (n₂ : ℝ) ≤
      Real.log ((n₁ : ℝ) + 1) - Real.log (n₁ : ℝ) := by
  have h1' : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast h2
  have hle' : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hle
  rw [log_diff_eq_log_one_add_inv h2, log_diff_eq_log_one_add_inv h1]
  refine Real.log_le_log (add_pos one_pos (div_pos one_pos h2')) ?_
  have hrec : 1 / (n₂ : ℝ) ≤ 1 / (n₁ : ℝ) := one_div_le_one_div_of_le h1' hle'
  linarith

/-- Absolute-value bounds for the forward differences of the logarithmic phase on
`[M, 2M]`: they lie in `[|w|/(4πM), 1 - |w|/(4πM)]`. -/
private lemma abs_fwdDiff_bounds {w M : ℝ} (hM : 2 ≤ M) (hw1 : 1 ≤ |w|) (hwM : |w| ≤ M)
    {n : ℕ} (hn0 : 0 < n) (hnM : M ≤ (n : ℝ)) (hn2M : (n : ℝ) + 1 ≤ 2 * M) :
    |w| / (4 * Real.pi * M) ≤ |logPhase w (n + 1) - logPhase w n| ∧
      |logPhase w (n + 1) - logPhase w n| ≤ 1 - |w| / (4 * Real.pi * M) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hMpos : (0 : ℝ) < M := by linarith
  have hwabs : (0 : ℝ) < |w| := by linarith
  have hLpos := log_diff_pos hn0
  have hnorm : |logPhase w (n + 1) - logPhase w n|
      = (|w| / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
    rw [logPhase_fwdDiff_eq, abs_mul, abs_of_pos hLpos]
    congr 1
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
  have hden1 : (0 : ℝ) < 2 * Real.pi * ((n : ℝ) + 1) :=
    mul_pos (by positivity) (by linarith)
  have hden2 : (0 : ℝ) < 2 * Real.pi * (n : ℝ) := mul_pos (by positivity) hn'
  constructor
  · rw [hnorm]
    have h1 : |w| / (4 * Real.pi * M) ≤ |w| / (2 * Real.pi * ((n : ℝ) + 1)) := by
      refine div_le_div_of_nonneg_left hwabs.le hden1 ?_
      nlinarith [hn2M, Real.pi_pos]
    have h2 : |w| / (2 * Real.pi * ((n : ℝ) + 1))
        = (|w| / (2 * Real.pi)) * (1 / ((n : ℝ) + 1)) := by
      field_simp [Real.pi_ne_zero]
    have h3 : (|w| / (2 * Real.pi)) * (1 / ((n : ℝ) + 1))
        ≤ (|w| / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (inv_succ_le_log_diff hn0)
        (div_nonneg hwabs.le (by positivity))
    calc |w| / (4 * Real.pi * M)
        ≤ |w| / (2 * Real.pi * ((n : ℝ) + 1)) := h1
      _ = (|w| / (2 * Real.pi)) * (1 / ((n : ℝ) + 1)) := h2
      _ ≤ (|w| / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := h3
  · rw [hnorm]
    have h1 : (|w| / (2 * Real.pi)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
        ≤ (|w| / (2 * Real.pi)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (log_diff_le_inv hn0)
        (div_nonneg hwabs.le (by positivity))
    have h2 : (|w| / (2 * Real.pi)) * (1 / (n : ℝ)) = |w| / (2 * Real.pi * (n : ℝ)) := by
      field_simp [Real.pi_ne_zero, hn'.ne']
    have h3 : |w| / (2 * Real.pi * (n : ℝ)) ≤ 1 / (2 * Real.pi) := by
      have hle : |w| ≤ (n : ℝ) := le_trans hwM hnM
      have he : (1 : ℝ) / (2 * Real.pi) * (2 * Real.pi * (n : ℝ)) = (n : ℝ) := by
        calc (1 : ℝ) / (2 * Real.pi) * (2 * Real.pi * (n : ℝ))
            = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (n : ℝ) := by
              rw [one_div]
              ring
          _ = 1 * (n : ℝ) := by
              rw [inv_mul_cancel₀ (ne_of_gt (show (0 : ℝ) < 2 * Real.pi by positivity))]
          _ = (n : ℝ) := one_mul _
      rw [div_le_iff₀ hden2, he]
      exact hle
    have hθle : |w| / (4 * Real.pi * M) ≤ 1 / (4 * Real.pi) := by
      have hdenM : (0 : ℝ) < 4 * Real.pi * M := by nlinarith [Real.pi_pos, hMpos]
      have he : (1 : ℝ) / (4 * Real.pi) * (4 * Real.pi * M) = M := by
        calc (1 : ℝ) / (4 * Real.pi) * (4 * Real.pi * M)
            = ((4 * Real.pi)⁻¹ * (4 * Real.pi)) * M := by
              rw [one_div]
              ring
          _ = 1 * M := by
              rw [inv_mul_cancel₀ (ne_of_gt (show (0 : ℝ) < 4 * Real.pi by positivity))]
          _ = M := one_mul _
      rw [div_le_iff₀ hdenM, he]
      exact hwM
    have hfour : 1 / (4 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_iff₀ (show (0 : ℝ) < 4 * Real.pi by positivity)]
      nlinarith [Real.pi_gt_three]
    have htwo : 1 / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith

/-- **First-derivative bound for the shifted zeta sums**
`∑_{⌊u⌋ < n ≤ ⌊v⌋} n ^ (I * w)` on a dyadic interval `[M, 2M]` with `1 ≤ |w| ≤ M`. -/
theorem zetaSum_firstDeriv_bound :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ M : ℝ, 2 ≤ M → ∀ u v : ℝ, M ≤ u → u ≤ v → v ≤ 2*M →
      ∀ w : ℝ, 1 ≤ |w| → |w| ≤ M →
        ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * (w : ℂ))‖ ≤ C₄ * M / |w| := by
  refine ⟨20, by norm_num, ?_⟩
  intro M hM u v hMu huv hvM w hw1 hwM
  have hMpos : (0 : ℝ) < M := by linarith
  have hwabs : (0 : ℝ) < |w| := by linarith
  -- rewrite the summands as a standard exponential of a logarithmic phase
  have hflooru2 : 2 ≤ Nat.floor u := Nat.le_floor (show (2 : ℝ) ≤ u by linarith)
  have hsum_eq : (∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
        (n : ℂ) ^ (Complex.I * (w : ℂ)))
      = ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
          CircleMethod.stdExp (logPhase w n) := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn0 : 0 < n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    exact natCast_cpow_eq_stdExp hn0 w
  -- localization facts for the summation range
  have hfacts : ∀ n ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
      0 < n ∧ M ≤ (n : ℝ) ∧ (n : ℝ) + 1 ≤ 2 * M := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    have h1 : 0 < n := by omega
    have hnM : M ≤ (n : ℝ) := by
      have h2 : ((Nat.floor u + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      have h3 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
      have h4 : ((Nat.floor u + 1 : ℕ) : ℝ) = (Nat.floor u : ℝ) + 1 := by push_cast; ring
      linarith
    have hn2M : (n : ℝ) + 1 ≤ 2 * M := by
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ (Nat.floor v : ℝ) := by
        exact_mod_cast (show n + 1 ≤ Nat.floor v by omega)
      have h3 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have h4 : (Nat.floor v : ℝ) ≤ v := Nat.floor_le (by linarith : (0 : ℝ) ≤ v)
      linarith
    exact ⟨h1, hnM, hn2M⟩
  -- the derivative scale
  set θ : ℝ := |w| / (4 * Real.pi * M) with hθ
  have hθpos : 0 < θ := by
    rw [hθ]
    exact div_pos hwabs (by nlinarith [Real.pi_pos, hMpos])
  have hθhalf : θ ≤ 1 / 2 := by
    rw [hθ, div_le_iff₀ (by nlinarith [Real.pi_pos, hMpos])]
    nlinarith [hwM, hMpos, Real.pi_gt_three]
  -- final arithmetic: `1 + 1/θ ≤ 20 * M / |w|`
  have hfinal : 1 + 4 * Real.pi * M / |w| ≤ 20 * M / |w| := by
    have hMw : (1 : ℝ) ≤ M / |w| := by
      rw [one_le_div hwabs]
      simpa using hwM
    have hA0 : (0 : ℝ) ≤ M / |w| := by linarith
    have hpi4 : 4 * Real.pi ≤ 16 := by nlinarith [Real.pi_lt_four]
    have h4 : 4 * Real.pi * M / |w| = (4 * Real.pi) * (M / |w|) := by
      field_simp [hwabs.ne']
    have h20 : 20 * M / |w| = 20 * (M / |w|) := by
      field_simp [hwabs.ne']
    rw [h4, h20]
    nlinarith [hMw, hpi4, hA0]
  rw [hsum_eq]
  rcases lt_trichotomy w 0 with hwneg | hwzero | hwpos
  · -- `w < 0`: apply Kusmin--Landau with `k = -1`
    have hrange : ∀ n ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
        ((-1 : ℤ) : ℝ) + θ ≤ logPhase w (n + 1) - logPhase w n ∧
          logPhase w (n + 1) - logPhase w n ≤ ((-1 : ℤ) : ℝ) + 1 - θ := by
      intro n hn
      obtain ⟨hn0, hnM, hn2M⟩ := hfacts n hn
      obtain ⟨hlo, hhi⟩ := abs_fwdDiff_bounds hM hw1 hwM hn0 hnM hn2M
      rw [← hθ] at hlo hhi
      have hsign : logPhase w (n + 1) - logPhase w n < 0 := by
        rw [logPhase_fwdDiff_eq]
        exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hwneg (by positivity))
          (log_diff_pos hn0)
      rw [abs_of_neg hsign] at hlo hhi
      constructor <;> norm_num <;> linarith
    have hmono : (∀ n₁ ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
          ∀ n₂ ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
          n₁ ≤ n₂ →
          logPhase w (n₁ + 1) - logPhase w n₁ ≤ logPhase w (n₂ + 1) - logPhase w n₂) ∨
        (∀ n₁ ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
          ∀ n₂ ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
          n₁ ≤ n₂ →
          logPhase w (n₂ + 1) - logPhase w n₂ ≤ logPhase w (n₁ + 1) - logPhase w n₁) := by
      refine Or.inl ?_
      intro n₁ h₁ n₂ h₂ hle
      have hn1 : 0 < n₁ := by have := (Finset.mem_Ico.mp h₁).1; omega
      have hn2 : 0 < n₂ := by have := (Finset.mem_Ico.mp h₂).1; omega
      rw [logPhase_fwdDiff_eq, logPhase_fwdDiff_eq]
      exact mul_le_mul_of_nonpos_left (log_diff_antitone hn1 hn2 hle)
        (le_of_lt (div_neg_of_neg_of_pos hwneg (by positivity)))
    have hmain := CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau
      (M := Nat.floor u) (N := Nat.floor v) (φ := logPhase w) (k := (-1 : ℤ)) (θ := θ)
      hθpos hθhalf hrange hmono
    calc ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
          CircleMethod.stdExp (logPhase w n)‖ ≤ 1 + 1 / θ := hmain
      _ = 1 + 4 * Real.pi * M / |w| := by
          rw [hθ]
          field_simp [hwabs.ne', hMpos.ne', Real.pi_ne_zero]
      _ ≤ 20 * M / |w| := hfinal
  · rw [hwzero, abs_zero] at hw1
    linarith
  · -- `0 < w`: apply Kusmin--Landau with `k = 0`
    have hrange : ∀ n ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
        ((0 : ℤ) : ℝ) + θ ≤ logPhase w (n + 1) - logPhase w n ∧
          logPhase w (n + 1) - logPhase w n ≤ ((0 : ℤ) : ℝ) + 1 - θ := by
      intro n hn
      obtain ⟨hn0, hnM, hn2M⟩ := hfacts n hn
      obtain ⟨hlo, hhi⟩ := abs_fwdDiff_bounds hM hw1 hwM hn0 hnM hn2M
      rw [← hθ] at hlo hhi
      have hsign : 0 < logPhase w (n + 1) - logPhase w n := by
        rw [logPhase_fwdDiff_eq]
        exact mul_pos (div_pos hwpos (by positivity)) (log_diff_pos hn0)
      rw [abs_of_pos hsign] at hlo hhi
      constructor <;> norm_num <;> linarith
    have hmono : (∀ n₁ ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
          ∀ n₂ ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
          n₁ ≤ n₂ →
          logPhase w (n₁ + 1) - logPhase w n₁ ≤ logPhase w (n₂ + 1) - logPhase w n₂) ∨
        (∀ n₁ ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
          ∀ n₂ ∈ Finset.Ico (Nat.floor u + 1) (Nat.floor v),
          n₁ ≤ n₂ →
          logPhase w (n₂ + 1) - logPhase w n₂ ≤ logPhase w (n₁ + 1) - logPhase w n₁) := by
      refine Or.inr ?_
      intro n₁ h₁ n₂ h₂ hle
      have hn1 : 0 < n₁ := by have := (Finset.mem_Ico.mp h₁).1; omega
      have hn2 : 0 < n₂ := by have := (Finset.mem_Ico.mp h₂).1; omega
      rw [logPhase_fwdDiff_eq, logPhase_fwdDiff_eq]
      exact mul_le_mul_of_nonneg_left (log_diff_antitone hn1 hn2 hle)
        (le_of_lt (div_pos hwpos (by positivity)))
    have hmain := CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau
      (M := Nat.floor u) (N := Nat.floor v) (φ := logPhase w) (k := (0 : ℤ)) (θ := θ)
      hθpos hθhalf hrange hmono
    calc ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
          CircleMethod.stdExp (logPhase w n)‖ ≤ 1 + 1 / θ := hmain
      _ = 1 + 4 * Real.pi * M / |w| := by
          rw [hθ]
          field_simp [hwabs.ne', hMpos.ne', Real.pi_ne_zero]
      _ ≤ 20 * M / |w| := hfinal
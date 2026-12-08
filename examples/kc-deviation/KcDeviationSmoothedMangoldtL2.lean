import Mathlib
import Conjectures.Goldbach.ContinuousParseval

open scoped BigOperators Topology
open MeasureTheory Filter

/-! ### Chebyshev-type weighted Mangoldt second-moment bound (standalone) -/


open scoped BigOperators

set_option maxHeartbeats 2000000

namespace KcBound

/-! ### Elementary polynomial-vs-geometric bounds -/

private lemma add_one_le_two_pow (j : ℕ) : ((j : ℝ) + 1) ≤ 2 ^ j := by
  have h2 : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt Nat.lt_two_pow_self
  exact_mod_cast h2

private lemma sq_add_one_le_four_pow (j : ℕ) : ((j : ℝ) + 1) ^ 2 ≤ 4 ^ j := by
  have h : ((j : ℝ) + 1) ≤ 2 ^ j := add_one_le_two_pow j
  have h0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  calc ((j : ℝ) + 1) ^ 2 ≤ (2 ^ j) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 4 ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num

/-! ### Bounds on `e ^ (-2)` -/

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by simp
  rw [h]
  nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]

private lemma exp_neg_two_le_three_sixteenths : Real.exp (-2) ≤ 3 / 16 := by
  rw [Real.exp_neg]
  have h16 : (16 / 3 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by simp
    rw [h]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
  have h := (inv_le_inv₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 16 / 3)).mpr h16
  have h2 : (((16 / 3 : ℝ))⁻¹) = 3 / 16 := by norm_num
  rwa [h2] at h

/-- Chebyshev-type weighted Mangoldt second-moment estimate. -/
theorem kc_bound (N : ℝ) (hN : 3 ≤ N) :
    (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N))
      ≤ 100 * N * Real.log (3 * N) := by
  -- ===== basic facts about `N` and the block length `m` =====
  have hN0 : (0 : ℝ) < N := by linarith
  let m : ℕ := Nat.ceil N
  have hm_ge : N ≤ (m : ℝ) := Nat.le_ceil N
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hN0
  have hm_one_nat : 1 ≤ m := hm_pos
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_one_nat
  have hm_lt : (m : ℝ) < N + 1 := Nat.ceil_lt_add_one hN0.le
  have hm_le_3N : (m : ℝ) ≤ 3 * N := by linarith
  have hm_le_4N3 : (m : ℝ) ≤ 4 * N / 3 := by linarith
  -- ===== the exponential decay ratio `r = e ^ (-2)` =====
  have hr0 : (0 : ℝ) ≤ Real.exp (-2) := (Real.exp_pos (-2)).le
  have hr316 : Real.exp (-2) ≤ 3 / 16 := exp_neg_two_le_three_sixteenths
  have hr2 : 2 * Real.exp (-2) ≤ 1 / 2 := by linarith
  have hr4 : 4 * Real.exp (-2) ≤ 3 / 4 := by linarith
  -- ===== `log (3N) ≥ 2` =====
  have hL2 : 2 ≤ Real.log (3 * N) := by
    have h9N : (9 : ℝ) ≤ 3 * N := by linarith
    have h1 : Real.log 9 ≤ Real.log (3 * N) := Real.log_le_log (by norm_num) h9N
    have h2 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hL0 : (0 : ℝ) ≤ Real.log (3 * N) := by linarith
  -- ===== the summand =====
  let f : ℕ → ℝ := fun k =>
    (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := by
    intro k
    exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  let block : ℕ → ℝ := fun j => ∑ i ∈ Finset.range m, f (j * m + i)
  let C : ℝ := (Real.log 4 + 4) * (4 * N / 3)
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) ≤ 4 * N / 3 := by positivity
    exact mul_nonneg (by linarith) h2
  let g : ℕ → ℝ := fun j =>
    ((j : ℝ) + 1) * Real.exp (-2) ^ j * (Real.log ((j : ℝ) + 1) + Real.log (3 * N))
  let Maj : ℕ → ℝ := fun j => C * g j
  -- ===== Step 1: bound each block =====
  have hblock : ∀ j : ℕ, block j ≤ Maj j := by
    intro j
    change ∑ i ∈ Finset.range m, f (j * m + i) ≤
      (Real.log 4 + 4) * (4 * N / 3) *
        (((j : ℝ) + 1) * Real.exp (-2) ^ j * (Real.log ((j : ℝ) + 1) + Real.log (3 * N)))
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hx1 : (1 : ℝ) ≤ ((j : ℝ) + 1) * (m : ℝ) := by nlinarith [hj1, hm_one]
    have hxlog : (0 : ℝ) ≤ Real.log (((j : ℝ) + 1) * (m : ℝ)) := Real.log_nonneg hx1
    have hxj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hpow0 : (0 : ℝ) ≤ Real.exp (-2) ^ j := pow_nonneg hr0 j
    have hlog4nn : (0 : ℝ) ≤ Real.log 4 + 4 := by
      have h := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      linarith
    -- pointwise bound inside the block
    have hterm : ∀ i ∈ Finset.range m, f (j * m + i) ≤
        ArithmeticFunction.vonMangoldt (j * m + i) *
          (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hin : (i : ℝ) < (m : ℝ) := by exact_mod_cast hi
      -- exponential bound
      have hexp : Real.exp (-(2 * ((j * m + i : ℕ) : ℝ)) / N) ≤ Real.exp (-2) ^ j := by
        have hje : Real.exp (-(2 * (j : ℝ))) = Real.exp (-2) ^ j := by
          rw [show -(2 * (j : ℝ)) = (j : ℝ) * (-2) by ring, Real.exp_nat_mul]
        rw [← hje, Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ hN0]
        have hkey : (j : ℝ) * N ≤ ((j * m + i : ℕ) : ℝ) := by
          have h1 : (j : ℝ) * N ≤ (j : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm_ge (by positivity)
          have h2 : (j : ℝ) * (m : ℝ) ≤ ((j * m + i : ℕ) : ℝ) := by
            push_cast
            have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
            linarith
          linarith
        linarith
      -- logarithmic bound
      have hlogk : ArithmeticFunction.vonMangoldt (j * m + i) ≤
          Real.log (((j : ℝ) + 1) * (m : ℝ)) := by
        refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
        by_cases hk : j * m + i = 0
        · rw [hk]
          simp only [Nat.cast_zero, Real.log_zero]
          exact hxlog
        · have hkpos : (0 : ℝ) < ((j * m + i : ℕ) : ℝ) := by
            have hk' : 0 < j * m + i := Nat.pos_of_ne_zero hk
            exact_mod_cast hk'
          apply Real.log_le_log hkpos
          push_cast
          nlinarith [hin]
      -- the squared Mangoldt factor against the logarithm
      have hsq : (ArithmeticFunction.vonMangoldt (j * m + i)) ^ 2 ≤
          ArithmeticFunction.vonMangoldt (j * m + i) * Real.log (((j : ℝ) + 1) * (m : ℝ)) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hlogk ArithmeticFunction.vonMangoldt_nonneg
      -- assemble the pointwise bound
      calc f (j * m + i)
          = (ArithmeticFunction.vonMangoldt (j * m + i)) ^ 2 *
              Real.exp (-(2 * ((j * m + i : ℕ) : ℝ)) / N) := rfl
        _ ≤ (ArithmeticFunction.vonMangoldt (j * m + i) *
              Real.log (((j : ℝ) + 1) * (m : ℝ))) *
              Real.exp (-(2 * ((j * m + i : ℕ) : ℝ)) / N) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
        _ ≤ (ArithmeticFunction.vonMangoldt (j * m + i) *
              Real.log (((j : ℝ) + 1) * (m : ℝ))) * Real.exp (-2) ^ j :=
            mul_le_mul_of_nonneg_left hexp
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hxlog)
        _ = ArithmeticFunction.vonMangoldt (j * m + i) *
              (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) := by ring
    -- sum the pointwise bound
    have hstep : block j ≤
        (∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i)) *
          (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) := by
      have hsum : ∑ i ∈ Finset.range m, f (j * m + i) ≤
          ∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i) *
            (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) :=
        Finset.sum_le_sum (fun i hi => hterm i hi)
      have hmul : ∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i) *
            (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) =
          (∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i)) *
            (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) :=
        (Finset.sum_mul (Finset.range m)
          (fun i => ArithmeticFunction.vonMangoldt (j * m + i))
          (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j)).symm
      calc block j = ∑ i ∈ Finset.range m, f (j * m + i) := rfl
        _ ≤ ∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i) *
              (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) := hsum
        _ = (∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i)) *
              (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) := hmul
    -- compare the block sum of `Λ` with `ψ`
    have hpsi : (∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i)) ≤
        Chebyshev.psi (((j + 1) * m : ℕ) : ℝ) := by
      have hsub : (j + 1) * m - j * m = m := by
        rw [Nat.succ_mul]
        omega
      have hico : ∑ k ∈ Finset.Ico (j * m) ((j + 1) * m), ArithmeticFunction.vonMangoldt k =
          ∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i) := by
        have h := Finset.sum_Ico_eq_sum_range
          (fun k => ArithmeticFunction.vonMangoldt k) (j * m) ((j + 1) * m)
        rw [hsub] at h
        simpa using h
      rw [← hico, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
        omega
      · intro x _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    have hpsi2 : Chebyshev.psi (((j + 1) * m : ℕ) : ℝ) ≤
        (Real.log 4 + 4) * (((j + 1) * m : ℕ) : ℝ) :=
      Chebyshev.psi_le_const_mul_self (by positivity)
    have hx_eq : (((j + 1) * m : ℕ) : ℝ) = ((j : ℝ) + 1) * (m : ℝ) := by
      push_cast
      ring
    have hlogsplit : Real.log (((j : ℝ) + 1) * (m : ℝ)) ≤
        Real.log ((j : ℝ) + 1) + Real.log (3 * N) := by
      have hmne : (m : ℝ) ≠ 0 := by linarith
      have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
      rw [Real.log_mul hjne hmne]
      have hlogm : Real.log (m : ℝ) ≤ Real.log (3 * N) :=
        Real.log_le_log (by linarith) hm_le_3N
      linarith
    have hX1nn : (0 : ℝ) ≤
        Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j :=
      mul_nonneg hxlog hpow0
    have hX2nn : (0 : ℝ) ≤
        (Real.log ((j : ℝ) + 1) + Real.log (3 * N)) * Real.exp (-2) ^ j :=
      mul_nonneg (by linarith) hpow0
    have hP1nn : (0 : ℝ) ≤ (Real.log 4 + 4) * (((j + 1) * m : ℕ) : ℝ) :=
      mul_nonneg hlog4nn (by positivity)
    have hP2nn : (0 : ℝ) ≤ (Real.log 4 + 4) * (((j : ℝ) + 1) * (4 * N / 3)) :=
      mul_nonneg hlog4nn (by positivity)
    calc block j
        ≤ (∑ i ∈ Finset.range m, ArithmeticFunction.vonMangoldt (j * m + i)) *
            (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) := hstep
      _ ≤ Chebyshev.psi (((j + 1) * m : ℕ) : ℝ) *
            (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) :=
            mul_le_mul_of_nonneg_right hpsi hX1nn
      _ ≤ ((Real.log 4 + 4) * (((j + 1) * m : ℕ) : ℝ)) *
            (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) :=
            mul_le_mul_of_nonneg_right hpsi2 hX1nn
      _ ≤ ((Real.log 4 + 4) * (((j : ℝ) + 1) * (4 * N / 3))) *
            ((Real.log ((j : ℝ) + 1) + Real.log (3 * N)) * Real.exp (-2) ^ j) := by
            have hA : (((j + 1) * m : ℕ) : ℝ) ≤ ((j : ℝ) + 1) * (4 * N / 3) := by
              rw [hx_eq]
              exact mul_le_mul_of_nonneg_left hm_le_4N3 (by positivity)
            have hP : (Real.log 4 + 4) * (((j + 1) * m : ℕ) : ℝ) ≤
                (Real.log 4 + 4) * (((j : ℝ) + 1) * (4 * N / 3)) :=
              mul_le_mul_of_nonneg_left hA hlog4nn
            have hX : Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j ≤
                (Real.log ((j : ℝ) + 1) + Real.log (3 * N)) * Real.exp (-2) ^ j :=
              mul_le_mul_of_nonneg_right hlogsplit hpow0
            calc (Real.log 4 + 4) * (((j + 1) * m : ℕ) : ℝ) *
                  (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j)
                ≤ (Real.log 4 + 4) * (((j : ℝ) + 1) * (4 * N / 3)) *
                    (Real.log (((j : ℝ) + 1) * (m : ℝ)) * Real.exp (-2) ^ j) :=
                  mul_le_mul_of_nonneg_right hP hX1nn
              _ ≤ (Real.log 4 + 4) * (((j : ℝ) + 1) * (4 * N / 3)) *
                    ((Real.log ((j : ℝ) + 1) + Real.log (3 * N)) * Real.exp (-2) ^ j) :=
                  mul_le_mul_of_nonneg_left hX hP2nn
      _ = (Real.log 4 + 4) * (4 * N / 3) *
            (((j : ℝ) + 1) * Real.exp (-2) ^ j *
              (Real.log ((j : ℝ) + 1) + Real.log (3 * N))) := by ring
  -- ===== Step 2: regroup the sum into blocks =====
  have hsum_blocks : ∀ J : ℕ,
      ∑ k ∈ Finset.range (J * m), f k = ∑ j ∈ Finset.range J, block j := by
    intro J
    induction J with
    | zero => simp [block]
    | succ J ih =>
        calc ∑ k ∈ Finset.range ((J + 1) * m), f k
            = ∑ k ∈ Finset.range (J * m + m), f k := by rw [Nat.succ_mul]
          _ = ∑ k ∈ Finset.range (J * m), f k + ∑ x ∈ Finset.range m, f (J * m + x) :=
              Finset.sum_range_add f (J * m) m
          _ = ∑ j ∈ Finset.range J, block j + ∑ x ∈ Finset.range m, f (J * m + x) := by
              rw [ih]
          _ = ∑ j ∈ Finset.range J, block j + block J := by
              rw [show block J = ∑ x ∈ Finset.range m, f (J * m + x) from rfl]
          _ = ∑ j ∈ Finset.range (J + 1), block j := (Finset.sum_range_succ block J).symm
  -- ===== Step 3: bound a partial sum by a sum of blocks =====
  have hrange : ∀ n : ℕ, ∑ k ∈ Finset.range n, f k ≤
      ∑ j ∈ Finset.range (n / m + 1), block j := by
    intro n
    have hle : n ≤ (n / m + 1) * m := by
      have h1 : m * (n / m) + n % m = n := Nat.div_add_mod n m
      have h2 : n % m < m := Nat.mod_lt n hm_pos
      calc n = m * (n / m) + n % m := h1.symm
        _ ≤ m * (n / m) + m := by omega
        _ = (n / m + 1) * m := by
            rw [mul_comm (n / m + 1) m, Nat.mul_add, Nat.mul_one]
    calc ∑ k ∈ Finset.range n, f k
        ≤ ∑ k ∈ Finset.range ((n / m + 1) * m), f k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · rw [Finset.range_subset_range]
            exact hle
          · intro x _ _
            exact hf_nonneg x
      _ = ∑ j ∈ Finset.range (n / m + 1), block j := hsum_blocks (n / m + 1)
  -- ===== Step 4: bound the sum of the majorants =====
  have hg_bound : ∀ J : ℕ, ∑ j ∈ Finset.range J, g j ≤
      2 * Real.log (3 * N) + 4 := by
    intro J
    have hterm : ∀ j ∈ Finset.range J, g j ≤
        (3 / 4 : ℝ) ^ j + Real.log (3 * N) * (1 / 2 : ℝ) ^ j := by
      intro j _
      have hlog1 : Real.log ((j : ℝ) + 1) ≤ (j : ℝ) + 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (j : ℝ) + 1 by positivity)
        linarith
      have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      have hpow0 : (0 : ℝ) ≤ Real.exp (-2) ^ j := pow_nonneg hr0 j
      calc g j = ((j : ℝ) + 1) * Real.exp (-2) ^ j *
            (Real.log ((j : ℝ) + 1) + Real.log (3 * N)) := rfl
        _ ≤ ((j : ℝ) + 1) * Real.exp (-2) ^ j *
              (((j : ℝ) + 1) + Real.log (3 * N)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hj1 hpow0)
            linarith
        _ = ((j : ℝ) + 1) ^ 2 * Real.exp (-2) ^ j +
              Real.log (3 * N) * (((j : ℝ) + 1) * Real.exp (-2) ^ j) := by ring
        _ ≤ 4 ^ j * Real.exp (-2) ^ j + Real.log (3 * N) * (2 ^ j * Real.exp (-2) ^ j) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (sq_add_one_le_four_pow j) hpow0
            · apply mul_le_mul_of_nonneg_left _ hL0
              exact mul_le_mul_of_nonneg_right (add_one_le_two_pow j) hpow0
        _ = (4 * Real.exp (-2)) ^ j + Real.log (3 * N) * (2 * Real.exp (-2)) ^ j := by
            rw [mul_pow, mul_pow]
        _ ≤ (3 / 4 : ℝ) ^ j + Real.log (3 * N) * (1 / 2 : ℝ) ^ j := by
            apply add_le_add
            · exact pow_le_pow_left₀ (by positivity) hr4 j
            · apply mul_le_mul_of_nonneg_left _ hL0
              exact pow_le_pow_left₀ (by positivity) hr2 j
    have hsum3 : ∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j ≤ 4 := by
      have hsumm : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h := Summable.sum_le_tsum (Finset.range J) (fun i _ => by positivity) hsumm
      have hval : ∑' n : ℕ, (3 / 4 : ℝ) ^ n = 4 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)]
        norm_num
      linarith
    have hsum2 : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
      have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h := Summable.sum_le_tsum (Finset.range J) (fun i _ => by positivity) hsumm
      have hval : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
        norm_num
      linarith
    calc ∑ j ∈ Finset.range J, g j
        ≤ ∑ j ∈ Finset.range J,
            ((3 / 4 : ℝ) ^ j + Real.log (3 * N) * (1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum (fun j hj => hterm j hj)
      _ = (∑ j ∈ Finset.range J, (3 / 4 : ℝ) ^ j) +
            Real.log (3 * N) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 4 + Real.log (3 * N) * 2 := by
          have h := mul_le_mul_of_nonneg_left hsum2 hL0
          linarith
      _ = 2 * Real.log (3 * N) + 4 := by ring
  have hMaj : ∀ J : ℕ, ∑ j ∈ Finset.range J, Maj j ≤
      C * (2 * Real.log (3 * N) + 4) := by
    intro J
    have hg := hg_bound J
    calc ∑ j ∈ Finset.range J, Maj j = C * ∑ j ∈ Finset.range J, g j :=
          (Finset.mul_sum (Finset.range J) g C).symm
      _ ≤ C * (2 * Real.log (3 * N) + 4) := mul_le_mul_of_nonneg_left hg hC0
  -- ===== Step 5: put everything together =====
  have hC8 : C ≤ 8 * N := by
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4)]
      exact four_le_exp_two
    have h1 : Real.log 4 + 4 ≤ 6 := by linarith
    have h2 : (0 : ℝ) ≤ 4 * N / 3 := by positivity
    calc C = (Real.log 4 + 4) * (4 * N / 3) := rfl
      _ ≤ 6 * (4 * N / 3) := mul_le_mul_of_nonneg_right h1 h2
      _ = 8 * N := by ring
  have hmain : ∀ n : ℕ, ∑ k ∈ Finset.range n, f k ≤ 100 * N * Real.log (3 * N) := by
    intro n
    have h1 : ∑ k ∈ Finset.range n, f k ≤ ∑ j ∈ Finset.range (n / m + 1), block j :=
      hrange n
    have h2 : ∑ j ∈ Finset.range (n / m + 1), block j ≤
        ∑ j ∈ Finset.range (n / m + 1), Maj j :=
      Finset.sum_le_sum (fun j _ => hblock j)
    have h3 : ∑ j ∈ Finset.range (n / m + 1), Maj j ≤
        C * (2 * Real.log (3 * N) + 4) := hMaj (n / m + 1)
    have h4 : C * (2 * Real.log (3 * N) + 4) ≤ 100 * N * Real.log (3 * N) := by
      have hfac : (0 : ℝ) ≤ 2 * Real.log (3 * N) + 4 := by linarith
      have h5 : C * (2 * Real.log (3 * N) + 4) ≤
          (8 * N) * (2 * Real.log (3 * N) + 4) :=
        mul_le_mul_of_nonneg_right hC8 hfac
      have hfac2 : 2 * Real.log (3 * N) + 4 ≤ 8 * Real.log (3 * N) := by linarith
      have h6 : (8 * N) * (2 * Real.log (3 * N) + 4) ≤
          (8 * N) * (8 * Real.log (3 * N)) :=
        mul_le_mul_of_nonneg_left hfac2 (by positivity)
      have h7 : (8 * N) * (8 * Real.log (3 * N)) =
          64 * (N * Real.log (3 * N)) := by ring
      have h8 : (0 : ℝ) ≤ N * Real.log (3 * N) := mul_nonneg hN0.le hL0
      linarith
    linarith
  exact Real.tsum_le_of_sum_range_le hf_nonneg hmain

end KcBound

namespace Conjectures.Goldbach

noncomputable section

/-! ### Parseval identity for the smoothed Mangoldt exponential series -/

private def kcTerm (N : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

private def kcF (N : ℝ) (x : ℝ) : ℂ := ∑' k : ℕ, kcTerm N k x

private def kcC (N : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt k : ℝ) * Real.exp (-(k : ℝ) / N)

private lemma kcC_nonneg (N : ℝ) (k : ℕ) : 0 ≤ kcC N k :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le

private lemma kcPhase_norm (k : ℕ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma kcTerm_norm (N : ℝ) (k : ℕ) (x : ℝ) : ‖kcTerm N k x‖ = kcC N k := by
  have hLam : ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ = (ArithmeticFunction.vonMangoldt k : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hexp : ‖((Real.exp (-(k : ℝ) / N)) : ℂ)‖ = Real.exp (-(k : ℝ) / N) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold kcTerm kcC
  rw [norm_mul, kcPhase_norm, mul_one, norm_mul, hLam, hexp]

private lemma kcC_le (N : ℝ) (hN : 3 ≤ N) (k : ℕ) :
    kcC N k ≤ (k : ℝ) * Real.exp (-(1 : ℝ) / N) ^ k := by
  have hNpos : 0 < N := by linarith
  have hexp : Real.exp (-(k : ℝ) / N) = Real.exp (-(1 : ℝ) / N) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hLam : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ (k : ℝ) := by
    by_cases hk : k = 0
    · subst hk
      have h : (ArithmeticFunction.vonMangoldt 0 : ℝ) ≤ 0 := by
        simpa using (ArithmeticFunction.vonMangoldt_le_log (n := 0))
      simpa using h
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have h1 : Real.log (k : ℝ) ≤ (k : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos hkpos) (by linarith)
      exact le_trans (ArithmeticFunction.vonMangoldt_le_log (n := k)) h1
  unfold kcC
  rw [hexp]
  exact mul_le_mul_of_nonneg_right hLam (pow_nonneg (Real.exp_pos _).le k)

private lemma kcC_summable (N : ℝ) (hN : 3 ≤ N) : Summable (kcC N) := by
  have hr_lt_one : ‖Real.exp (-(1 : ℝ) / N)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    have hNpos : 0 < N := by linarith
    have h1 : (0 : ℝ) < 1 / N := by positivity
    rw [neg_div]
    linarith
  have hgeom : Summable (fun k : ℕ => (k : ℝ) * Real.exp (-(1 : ℝ) / N) ^ k) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr_lt_one
  exact Summable.of_nonneg_of_le (fun k => kcC_nonneg N k) (fun k => kcC_le N hN k) hgeom

private lemma kcTerm_summable_norm (N : ℝ) (hN : 3 ≤ N) (x : ℝ) :
    Summable (fun k : ℕ => ‖kcTerm N k x‖) :=
  (kcC_summable N hN).congr fun k => (kcTerm_norm N k x).symm

private lemma kcTerm_summable (N : ℝ) (hN : 3 ≤ N) (x : ℝ) :
    Summable (fun k : ℕ => kcTerm N k x) :=
  Summable.of_norm_bounded (kcC_summable N hN) fun k => by rw [kcTerm_norm]

private lemma kcS_nonneg (N : ℝ) (hN : 3 ≤ N) : 0 ≤ ∑' k : ℕ, kcC N k :=
  tsum_nonneg fun k => kcC_nonneg N k

private lemma kcF_norm_le (N : ℝ) (hN : 3 ≤ N) (x : ℝ) :
    ‖kcF N x‖ ≤ ∑' k : ℕ, kcC N k := by
  have h := norm_tsum_le_tsum_norm (f := fun k : ℕ => kcTerm N k x) (kcTerm_summable_norm N hN x)
  rw [show (∑' k : ℕ, ‖kcTerm N k x‖) = ∑' k : ℕ, kcC N k from
    tsum_congr fun k => kcTerm_norm N k x] at h
  exact h

private lemma kcPartial_norm_le (N : ℝ) (hN : 3 ≤ N) (m : ℕ) (x : ℝ) :
    ‖∑ k ∈ Finset.range m, kcTerm N k x‖ ≤ ∑' k : ℕ, kcC N k := by
  refine le_trans (norm_sum_le _ _) ?_
  rw [show (∑ k ∈ Finset.range m, ‖kcTerm N k x‖) = ∑ k ∈ Finset.range m, kcC N k from
    Finset.sum_congr rfl fun k _ => kcTerm_norm N k x]
  exact Summable.sum_le_tsum _ (fun k _ => kcC_nonneg N k) (kcC_summable N hN)

private lemma kcFiniteParseval (N : ℝ) (m : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖∑ k ∈ Finset.range m, kcTerm N k x‖ ^ 2)
      = ∑ k ∈ Finset.range m, (kcC N k) ^ 2 := by
  cases m with
  | zero => simp
  | succ n =>
    have hcp : (∫ x in (0 : ℝ)..1,
        ‖∑ k ∈ Finset.range (n + 1),
          (kcC N k : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I)‖ ^ 2)
        = ∑ k ∈ Finset.range (n + 1), (kcC N k) ^ 2 := by
      simpa only using Conjectures.Goldbach.ContinuousParseval n (kcC N)
    rw [← hcp]
    apply intervalIntegral.integral_congr
    intro x _
    have hs : (∑ k ∈ Finset.range (n + 1), kcTerm N k x) =
        ∑ k ∈ Finset.range (n + 1),
          (kcC N k : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro k _
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
          ((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      unfold kcTerm kcC
      rw [harg]
      push_cast
      ring
    change ‖∑ k ∈ Finset.range (n + 1), kcTerm N k x‖ ^ 2
      = ‖∑ k ∈ Finset.range (n + 1),
          (kcC N k : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I)‖ ^ 2
    rw [hs]

private lemma kc_sq_pow (r : ℝ) (k : ℕ) : (r ^ k) ^ 2 = (r ^ 2) ^ k := by
  rw [pow_two, ← pow_add, ← pow_mul]
  congr 1
  omega

private lemma kcC2_summable (N : ℝ) (hN : 3 ≤ N) : Summable (fun k : ℕ => (kcC N k) ^ 2) := by
  have hr2 : ‖Real.exp (-(1 : ℝ) / N) ^ 2‖ < 1 := by
    have h0 : (0 : ℝ) ≤ Real.exp (-(1 : ℝ) / N) := (Real.exp_pos _).le
    have hlt : Real.exp (-(1 : ℝ) / N) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hNpos : 0 < N := by linarith
      have h1 : (0 : ℝ) < 1 / N := by positivity
      rw [neg_div]
      linarith
    rw [Real.norm_of_nonneg (pow_nonneg h0 2)]
    nlinarith
  have hgeom : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (Real.exp (-(1 : ℝ) / N) ^ 2) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have h1 := kcC_le N hN k
  have h2 : (0 : ℝ) ≤ kcC N k := kcC_nonneg N k
  have hsq := kc_sq_pow (Real.exp (-(1 : ℝ) / N)) k
  calc (kcC N k) ^ 2 ≤ ((k : ℝ) * Real.exp (-(1 : ℝ) / N) ^ k) ^ 2 :=
        pow_le_pow_left₀ h2 h1 2
    _ = (k : ℝ) ^ 2 * (Real.exp (-(1 : ℝ) / N) ^ 2) ^ k := by
        rw [mul_pow, hsq]

private lemma kcIntegralTendsto (N : ℝ) (hN : 3 ≤ N) :
    Tendsto (fun m : ℕ => ∫ x in (0 : ℝ)..1, ‖∑ k ∈ Finset.range m, kcTerm N k x‖ ^ 2)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, ‖kcF N x‖ ^ 2)) := by
  have hS_nonneg : 0 ≤ ∑' k : ℕ, kcC N k := kcS_nonneg N hN
  haveI hμ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [MeasureTheory.isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hcont : ∀ m : ℕ, Continuous (fun x : ℝ => ‖∑ k ∈ Finset.range m, kcTerm N k x‖ ^ 2) := by
    intro m
    have h1 : Continuous (fun x : ℝ => ∑ k ∈ Finset.range m, kcTerm N k x) := by
      unfold kcTerm
      fun_prop
    exact h1.norm.pow 2
  have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun m (x : ℝ) => ‖∑ k ∈ Finset.range m, kcTerm N k x‖ ^ 2)
    (f := fun x : ℝ => ‖kcF N x‖ ^ 2)
    (bound := fun _ : ℝ => (∑' k : ℕ, kcC N k) ^ 2)
    (fun m => (hcont m).aestronglyMeasurable)
    (MeasureTheory.integrable_const _)
    (fun m => Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (kcPartial_norm_le N hN m x) 2)
    (Filter.Eventually.of_forall fun x => by
      have h1 : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, kcTerm N k x) atTop (𝓝 (kcF N x)) :=
        (kcTerm_summable N hN x).hasSum.tendsto_sum_nat
      exact h1.norm.pow 2)
  simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hlim

private lemma kcParseval (N : ℝ) (hN : 3 ≤ N) :
    (∫ x in (0 : ℝ)..1, ‖kcF N x‖ ^ 2)
      = ∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N) := by
  have hlim := kcIntegralTendsto N hN
  have hsum : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, (kcC N k) ^ 2) atTop
      (𝓝 (∑' k : ℕ, (kcC N k) ^ 2)) := (kcC2_summable N hN).hasSum.tendsto_sum_nat
  have hfun : (fun m : ℕ => ∫ x in (0 : ℝ)..1, ‖∑ k ∈ Finset.range m, kcTerm N k x‖ ^ 2)
      = fun m : ℕ => ∑ k ∈ Finset.range m, (kcC N k) ^ 2 := by
    funext m
    exact kcFiniteParseval N m
  rw [hfun] at hlim
  have heq : (∫ x in (0 : ℝ)..1, ‖kcF N x‖ ^ 2) = ∑' k : ℕ, (kcC N k) ^ 2 :=
    tendsto_nhds_unique hlim hsum
  rw [heq]
  apply tsum_congr
  intro k
  unfold kcC
  rw [mul_pow]
  have hexp2 : (Real.exp (-(k : ℝ) / N)) ^ 2 = Real.exp (-(2 * (k : ℝ)) / N) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp2]

/-- Chebyshev-type bound for the weighted square sum (proved in `KcBound.kc_bound`). -/
private lemma kcBound (N : ℝ) (hN : 3 ≤ N) :
    (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N))
      ≤ 100 * N * Real.log (3 * N) :=
  KcBound.kc_bound N hN

theorem KcDeviationSmoothedMangoldtL2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N →
      let F := fun x : ℝ => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ));
      (∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2) = (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)) ∧
      (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)) ≤ C * N * Real.log (3 * N) := by
  refine ⟨100, by norm_num, fun N hN => ?_⟩
  have h1 := kcParseval N hN
  have h2 := kcBound N hN
  dsimp only
  exact ⟨by
    change (∫ x in (0 : ℝ)..1, ‖kcF N x‖ ^ 2) =
      ∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)
    exact h1, h2⟩

end

end Conjectures.Goldbach

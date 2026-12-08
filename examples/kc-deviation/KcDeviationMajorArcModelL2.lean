import Mathlib

open MeasureTheory intervalIntegral
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## Auxiliary: `Σ_{v ≤ X} v/φ(v)² ≤ exp(π²)(1 + log X)` (from the platform repo,
proved here self-contained so that the file needs nothing beyond Mathlib). -/

namespace PacketTotientAux

private lemma ptb_harm (X : ℕ) :
    (∑ m ∈ Finset.Icc 1 X, (1 / (m : ℝ))) ≤ 1 + Real.log (X : ℝ) := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa using h

private lemma ptb_factor (p : ℕ) (hp : 2 ≤ p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 ≤ 1 + 6 / (p : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have e : (1 - (p : ℝ)⁻¹) = ((p : ℝ) - 1) / p := by field_simp
  rw [e, inv_div, div_pow, div_le_iff₀ (by nlinarith)]
  have : (1 + 6 / (p : ℝ)) = ((p : ℝ) + 6) / p := by field_simp
  rw [this, div_mul_eq_mul_div, le_div_iff₀ hp0]
  nlinarith [sq_nonneg ((p : ℝ) - 2), mul_pos hp0 hp0]

private lemma ptb_euler (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / ((q.totient : ℝ)) ^ 2 ≤ (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 6 / (p : ℝ)) := by
  have ht : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := Nat.totient_eq_mul_prod_factors q
    have h2 := congrArg (fun x : ℚ => (x : ℝ)) this
    push_cast at h2
    exact h2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : ∀ p ∈ q.primeFactors, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hP : (0 : ℝ) < ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := Finset.prod_pos hpos
  have e : (q : ℝ) / ((q.totient : ℝ)) ^ 2
      = (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 := by
    rw [ht, Finset.prod_pow, Finset.prod_inv_distrib]
    field_simp
  rw [e]
  have hq1 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p hp => by have := hpos p hp; positivity) (fun p hp => ptb_factor p (Nat.prime_of_mem_primeFactors hp).two_le)) hq1

private lemma ptb_mult (X D : ℕ) (hD : 0 < D) (w : ℝ) (hw : 0 ≤ w) :
    (∑ q ∈ (Finset.Icc 1 X).filter (fun q => D ∣ q), w * (1 / (q : ℝ)))
      ≤ w / D * (1 + Real.log (X : ℝ)) := by
  have hsub : (Finset.Icc 1 X).filter (fun q => D ∣ q) ⊆ (Finset.Icc 1 X).image (fun m => D * m) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hq
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at h1
      · exact h
    · nlinarith
  calc (∑ q ∈ (Finset.Icc 1 X).filter (fun q => D ∣ q), w * (1 / (q : ℝ)))
      ≤ ∑ q ∈ (Finset.Icc 1 X).image (fun m => D * m), w * (1 / (q : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _; positivity
    _ = ∑ m ∈ Finset.Icc 1 X, w * (1 / ((D * m : ℕ) : ℝ)) := by
        rw [Finset.sum_image]
        intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left hD h
    _ = w / D * ∑ m ∈ Finset.Icc 1 X, (1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        push_cast
        field_simp
    _ ≤ w / D * (1 + Real.log (X : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (ptb_harm X)
        have : (0 : ℝ) < D := by exact_mod_cast hD
        positivity

private lemma ptb_primes_sq (X : ℕ) :
    ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (6 / ((p : ℝ)) ^ 2) ≤ 6 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 1 (X + 1)
  have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆ Finset.Ioo 1 (X + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_Ioo]
    have := hp.2.two_le
    omega
  calc ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (6 / ((p : ℝ)) ^ 2)
      = 6 * ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (((p : ℝ)) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; rw [div_eq_mul_inv]
    _ ≤ 6 * ∑ p ∈ Finset.Ioo 1 (X + 1), (((p : ℝ)) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intros; positivity
    _ ≤ 6 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        norm_num at h
        linarith
    _ = 6 := by ring

theorem packet_totient_harmonic_budget :
    ∀ X : ℕ, (∑ q ∈ Finset.Icc 1 X, (q : ℝ) / (q.totient : ℝ)^2) ≤ Real.exp (Real.pi^2) * (1 + Real.log (X : ℝ)) := by
  intro X
  classical
  set P : Finset ℕ := (Finset.Icc 1 X).filter Nat.Prime with hPdef
  set w : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (6 / (p : ℝ)) with hw
  have hPf : ∀ q ∈ Finset.Icc 1 X, q.primeFactors ⊆ P := by
    intro q hq p hp
    have hq' := Finset.mem_Icc.mp hq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    simp only [hPdef, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_le, le_trans (Nat.le_of_dvd (by omega) hd) hq'.2⟩, hpp⟩
  have step1 : ∀ q ∈ Finset.Icc 1 X, (q : ℝ) / (q.totient : ℝ)^2
      ≤ ∑ s ∈ P.powerset, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) := by
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    refine (ptb_euler q (by omega)).trans ?_
    rw [Finset.prod_one_add]
    rw [← Finset.mul_sum]
    apply le_of_eq
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext s
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.trans (hPf q hq), h⟩
      · intro h; exact h.2
    · intros; rfl
  have step2 : ∀ s ∈ P.powerset,
      (∑ q ∈ Finset.Icc 1 X, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0))
        ≤ (∏ p ∈ s, (6 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) := by
    intro s hs
    have hsP : ∀ p ∈ s, p.Prime := by
      intro p hp
      have := Finset.mem_powerset.mp hs hp
      simp only [hPdef, Finset.mem_filter] at this
      exact this.2
    have hsX : ∀ p ∈ s, 1 ≤ p := fun p hp => (hsP p hp).one_le
    have hD : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hsP p hp).pos)
    have hw0 : 0 ≤ w s := Finset.prod_nonneg (fun p _ => by positivity)
    have hval : w s / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (6 / ((p : ℝ)) ^ 2) := by
      rw [hw]; simp only
      push_cast
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have : (0 : ℝ) < p := by exact_mod_cast (hsP p hp).pos
      field_simp
    rw [← hval]
    refine le_trans ?_ (ptb_mult X _ hD (w s) hw0)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun q => ∏ p ∈ s, p ∣ q)]
    have h0 : (∑ q ∈ (Finset.Icc 1 X).filter (fun q => ¬ ∏ p ∈ s, p ∣ q),
        (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      rw [if_neg]; · simp
      intro hsub
      apply hq'.2
      have hq1 := (Finset.mem_Icc.mp hq'.1).1
      apply Finset.prod_primes_dvd q (fun p hp => (hsP p hp).prime)
      intro p hp
      exact Nat.dvd_of_mem_primeFactors (hsub hp)
    rw [h0, add_zero]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq1 := (Finset.mem_Icc.mp hq'.1).1
    rw [if_pos]
    · ring
    · intro p hp
      rw [Nat.mem_primeFactors]
      refine ⟨hsP p hp, ?_, by omega⟩
      exact (Finset.dvd_prod_of_mem _ hp).trans hq'.2
  have hprod : ∑ s ∈ P.powerset, ∏ p ∈ s, (6 / ((p : ℝ)) ^ 2) ≤ Real.exp 6 := by
    rw [← Finset.prod_one_add]
    refine (Real.prod_one_add_le_exp_sum P (fun i => by positivity)).trans ?_
    exact Real.exp_le_exp.mpr (ptb_primes_sq X)
  have hexp : Real.exp 6 ≤ Real.exp (Real.pi ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_gt_three]
  have hH : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := ptb_harm X
    refine le_trans (Finset.sum_nonneg (fun m _ => by positivity)) this
  calc (∑ q ∈ Finset.Icc 1 X, (q : ℝ) / (q.totient : ℝ)^2)
      ≤ ∑ q ∈ Finset.Icc 1 X, ∑ s ∈ P.powerset, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) :=
        Finset.sum_le_sum step1
    _ = ∑ s ∈ P.powerset, ∑ q ∈ Finset.Icc 1 X, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) :=
        Finset.sum_comm
    _ ≤ ∑ s ∈ P.powerset, (∏ p ∈ s, (6 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) :=
        Finset.sum_le_sum step2
    _ = (∑ s ∈ P.powerset, ∏ p ∈ s, (6 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) := by
        rw [Finset.sum_mul]
    _ ≤ Real.exp (Real.pi ^ 2) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (hprod.trans hexp) hH

end PacketTotientAux

namespace MajorArcMain


/-- If a finite family of complex numbers has at most one nonzero member, then
the squared norm of the sum is the sum of the squared norms. -/
lemma norm_sq_sum_eq_sum_norm_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have hsplit : ∀ j ∈ s, f j = 0 ∨ f a = 0 := by
        intro j hj
        exact h j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a s)
          (by rintro rfl; exact ha hj)
      by_cases hfa : f a = 0
      · have h' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0 := by
          intro i hi j hj hij
          exact h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
        rw [Finset.sum_insert ha, hfa, zero_add, ih h', Finset.sum_insert ha]
        simp [hfa]
      · have hzero : ∀ j ∈ s, f j = 0 := fun j hj => (hsplit j hj).resolve_right hfa
        rw [Finset.sum_insert ha, Finset.sum_eq_zero hzero, add_zero,
          Finset.sum_insert ha,
          Finset.sum_eq_zero (fun j hj => by rw [hzero j hj, norm_zero]; norm_num)]
        simp

/-- Sum of `1/φ(v)` over `v ≤ X` is bounded by `exp(π²) (1 + log X)`. -/
lemma inv_totient_sum_le (X : ℕ) :
    (∑ v ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.totient v : ℝ))
      ≤ Real.exp (Real.pi ^ 2) * (1 + Real.log (X : ℝ)) := by
  refine (Finset.sum_le_sum ?_).trans (PacketTotientAux.packet_totient_harmonic_budget X)
  intro v hv
  obtain ⟨hv1, -⟩ := Finset.mem_Icc.mp hv
  have hv0 : 0 < v := lt_of_lt_of_le Nat.zero_lt_one hv1
  have hφ0 : (0 : ℝ) < (Nat.totient v : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hv0)
  have hφv : (Nat.totient v : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.totient_le v
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hφv hφ0.le]

/-- The final logarithm comparison. -/
lemma log_floor_le (N : ℝ) (hN : 3 ≤ N) :
    (1 + Real.log ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ)) / 2 ≤ Real.log (3 * N) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN1
  have hX1 : 1 ≤ Nat.floor (1.9 * Real.sqrt N) := by
    apply Nat.le_floor
    nlinarith
  have hXpos : (0 : ℝ) < ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.floor (1.9 * Real.sqrt N))
  have hXle : ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ) ≤ 3 * N := by
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ 1.9 * Real.sqrt N by positivity)
    have hsq : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ N - 1 by linarith) (show (0 : ℝ) ≤ N by linarith)]
    nlinarith
  have hlogX : Real.log ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ) ≤ Real.log (3 * N) :=
    Real.log_le_log hXpos hXle
  have hlog3N : (1 : ℝ) ≤ Real.log (3 * N) := by
    rw [← Real.log_exp (1 : ℝ)]
    apply Real.log_le_log (Real.exp_pos 1)
    have h := Real.exp_one_lt_d9
    linarith
  have hlogX0 : 0 ≤ Real.log ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hX1
  nlinarith

/-! ## Placeholders for the two independent auxiliary lemmas
(proved separately; statements frozen here for assembly) -/

/-- Exact value of the integral of the Cauchy kernel over a unit interval. -/
private lemma K_integral_eq (N c : ℝ) (hN : 0 < N) :
    (∫ x in (0 : ℝ)..1, 1 / ((N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * (x - c)) ^ 2))
      = (N / (2 * Real.pi)) *
        (Real.arctan (2 * Real.pi * N * (1 - c)) -
          Real.arctan (-(2 * Real.pi * N * c))) := by
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hNinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero hN.ne'
  have hstep1 : (∫ x in (0 : ℝ)..1, 1 / ((N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * (x - c)) ^ 2))
      = ∫ x in (0 : ℝ)..1,
          (fun u : ℝ => ((N : ℝ)⁻¹ ^ 2 + u ^ 2)⁻¹)
            ((2 * Real.pi) * x + (-(2 * Real.pi * c))) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [one_div]
    congr 1
    ring
  rw [hstep1]
  rw [intervalIntegral.integral_comp_mul_add
    (f := fun u : ℝ => ((N : ℝ)⁻¹ ^ 2 + u ^ 2)⁻¹) h2pi (-(2 * Real.pi * c))]
  rw [integral_inv_sq_add_sq (a := (2 * Real.pi) * 0 + -(2 * Real.pi * c))
    (b := (2 * Real.pi) * 1 + -(2 * Real.pi * c)) hNinv]
  simp only [smul_eq_mul, inv_inv]
  have hb : ((2 * Real.pi) * 1 + -(2 * Real.pi * c)) / (N : ℝ)⁻¹
      = 2 * Real.pi * N * (1 - c) := by
    field_simp
    ring
  have ha : ((2 * Real.pi) * 0 + -(2 * Real.pi * c)) / (N : ℝ)⁻¹
      = -(2 * Real.pi * N * c) := by
    field_simp
    ring
  rw [hb, ha]
  field_simp

/-- The full-line Cauchy kernel integrated over any unit interval is at most `N/2`. -/
lemma K_integral_le (N c : ℝ) (hN : 3 ≤ N) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ x in (0 : ℝ)..1, 1 / ((N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * (x - c)) ^ 2)) ≤ N / 2 := by
  have hN0 : 0 < N := by linarith
  rw [K_integral_eq N c hN0]
  have h1 : Real.arctan (2 * Real.pi * N * (1 - c)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have h2 : -(Real.pi / 2) < Real.arctan (-(2 * Real.pi * N * c)) :=
    Real.neg_pi_div_two_lt_arctan _
  have hfac : (0 : ℝ) < N / (2 * Real.pi) := by positivity
  have hdiff : Real.arctan (2 * Real.pi * N * (1 - c)) -
      Real.arctan (-(2 * Real.pi * N * c)) < Real.pi := by linarith
  have hlt : (N / (2 * Real.pi)) *
      (Real.arctan (2 * Real.pi * N * (1 - c)) -
        Real.arctan (-(2 * Real.pi * N * c))) < N / 2 := by
    calc (N / (2 * Real.pi)) *
          (Real.arctan (2 * Real.pi * N * (1 - c)) -
            Real.arctan (-(2 * Real.pi * N * c)))
        < (N / (2 * Real.pi)) * Real.pi := mul_lt_mul_of_pos_left hdiff hfac
      _ = N / 2 := by field_simp
  exact le_of_lt hlt

/-- A nonzero integer divided by a positive natural has absolute value at least `1/m`. -/
private lemma one_div_le_abs_int_div {m : ℕ} (hm : 0 < m) {t : ℤ} (ht : t ≠ 0) :
    (1 : ℝ) / (m : ℝ) ≤ |(t : ℝ) / (m : ℝ)| := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ht' : (1 : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs ht
  rw [abs_div, abs_of_pos hm', ← Int.cast_abs]
  exact div_le_div_of_nonneg_right ht' (le_of_lt hm')

lemma arc_separation (N : ℝ) (hN : 3 ≤ N)
    (v a v' a' : ℕ) (k k' : ℤ)
    (hv1 : 1 ≤ v) (hvQ : (v : ℝ) ≤ 1.9 * Real.sqrt N)
    (hv'1 : 1 ≤ v') (hv'Q : (v' : ℝ) ≤ 1.9 * Real.sqrt N)
    (ha : a < v) (ha' : a' < v')
    (hc : Nat.Coprime a v) (hc' : Nat.Coprime a' v')
    (hne : ¬ (v = v' ∧ a = a')) :
    1 / (2 * (v : ℝ) * (1.9 * Real.sqrt N)) + 1 / (2 * (v' : ℝ) * (1.9 * Real.sqrt N))
      < |((a : ℝ) / (v : ℝ) + (k : ℝ)) - ((a' : ℝ) / (v' : ℝ) + (k' : ℝ))| := by
  set Q : ℝ := 1.9 * Real.sqrt N with hQdef
  have hsqrt : (1 : ℝ) < Real.sqrt N := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
    linarith
  have hQ1 : (1 : ℝ) < Q := by
    rw [hQdef]
    nlinarith
  have hQpos : (0 : ℝ) < Q := lt_trans zero_lt_one hQ1
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
  have hv'_pos : (0 : ℝ) < (v' : ℝ) := by exact_mod_cast hv'1
  have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv_pos
  have hv'_ne : (v' : ℝ) ≠ 0 := ne_of_gt hv'_pos
  have ha_lt : (a : ℝ) < (v : ℝ) := by exact_mod_cast ha
  have ha'_lt : (a' : ℝ) < (v' : ℝ) := by exact_mod_cast ha'
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have ha'_nonneg : (0 : ℝ) ≤ (a' : ℝ) := by positivity
  by_cases hvv : v = v'
  · -- Case 1: v = v'
    subst hvv
    have habs_a : |(a : ℤ) - (a' : ℤ)| < (v : ℤ) := by
      have hreal : |(a : ℝ) - (a' : ℝ)| < (v : ℝ) := by
        rw [abs_lt]
        constructor <;> linarith
      exact_mod_cast hreal
    set D : ℤ := (a : ℤ) - (a' : ℤ) + (k - k') * (v : ℤ) with hDdef
    have hcD : ((a : ℝ) / (v : ℝ) + (k : ℝ)) - ((a' : ℝ) / (v : ℝ) + (k' : ℝ))
        = (D : ℝ) / (v : ℝ) := by
      rw [hDdef]
      push_cast
      field_simp
      ring
    have hDne : D ≠ 0 := by
      intro hD0
      rw [hDdef] at hD0
      have hdvd : (v : ℤ) ∣ (a : ℤ) - (a' : ℤ) := by
        refine ⟨-(k - k'), ?_⟩
        linarith
      have hzero : (a : ℤ) - (a' : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs_a
      have haa' : a = a' := by
        have hcast : (a : ℤ) = (a' : ℤ) := by linarith
        exact_mod_cast hcast
      exact hne ⟨rfl, haa'⟩
    have hstep : 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v : ℝ) * Q) = 1 / ((v : ℝ) * Q) := by
      field_simp
      ring
    have hlt : 1 / ((v : ℝ) * Q) < 1 / (v : ℝ) := by
      refine one_div_lt_one_div_of_lt hv_pos ?_
      nlinarith
    have hge : (1 : ℝ) / (v : ℝ)
        ≤ |((a : ℝ) / (v : ℝ) + (k : ℝ)) - ((a' : ℝ) / (v : ℝ) + (k' : ℝ))| := by
      rw [hcD]
      exact one_div_le_abs_int_div (m := v) (by omega) hDne
    calc 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v : ℝ) * Q)
        = 1 / ((v : ℝ) * Q) := hstep
      _ < 1 / (v : ℝ) := hlt
      _ ≤ |((a : ℝ) / (v : ℝ) + (k : ℝ)) - ((a' : ℝ) / (v : ℝ) + (k' : ℝ))| := hge
  · -- Case 2: v ≠ v'
    set D : ℤ := (a : ℤ) * (v' : ℤ) - (a' : ℤ) * (v : ℤ) + (k - k') * (v : ℤ) * (v' : ℤ)
      with hDdef
    have hcD : ((a : ℝ) / (v : ℝ) + (k : ℝ)) - ((a' : ℝ) / (v' : ℝ) + (k' : ℝ))
        = (D : ℝ) / ((v : ℝ) * (v' : ℝ)) := by
      rw [hDdef]
      push_cast
      field_simp
      ring
    have hDne : D ≠ 0 := by
      intro hD0
      rw [hDdef] at hD0
      have hdiv1 : (v : ℤ) ∣ (a : ℤ) * (v' : ℤ) := by
        refine ⟨(a' : ℤ) - (k - k') * (v' : ℤ), ?_⟩
        linarith
      have hnat1 : v ∣ a * v' := by
        have hint : (v : ℤ) ∣ ((a * v' : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hdiv1
        exact_mod_cast hint
      have hv_dvd : v ∣ v' := by
        have h2 : v ∣ v' * a := by rw [mul_comm]; exact hnat1
        exact (hc.symm.dvd_mul_right (m := v')).mp h2
      have hdiv2 : (v' : ℤ) ∣ (a' : ℤ) * (v : ℤ) := by
        refine ⟨(a : ℤ) + (k - k') * (v : ℤ), ?_⟩
        linarith
      have hnat2 : v' ∣ a' * v := by
        have hint : (v' : ℤ) ∣ ((a' * v : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hdiv2
        exact_mod_cast hint
      have hv'_dvd : v' ∣ v := by
        have h2 : v' ∣ v * a' := by rw [mul_comm]; exact hnat2
        exact (hc'.symm.dvd_mul_right (m := v)).mp h2
      exact hvv (Nat.dvd_antisymm hv_dvd hv'_dvd)
    have hkey : (v : ℝ) + (v' : ℝ) < 2 * Q := by
      rcases lt_or_gt_of_ne hvv with hlt | hlt
      · have hcast : (v : ℝ) < (v' : ℝ) := by exact_mod_cast hlt
        linarith
      · have hcast : (v' : ℝ) < (v : ℝ) := by exact_mod_cast hlt
        linarith
    have hLHSlt : 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v' : ℝ) * Q)
        < 1 / ((v : ℝ) * (v' : ℝ)) := by
      have hvv'pos : (0 : ℝ) < (v : ℝ) * (v' : ℝ) := mul_pos hv_pos hv'_pos
      have hden : (0 : ℝ) < 2 * (v : ℝ) * (v' : ℝ) * Q := by positivity
      have hEq : 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v' : ℝ) * Q)
          = ((v : ℝ) + (v' : ℝ)) / (2 * (v : ℝ) * (v' : ℝ) * Q) := by
        field_simp
        ring
      rw [hEq]
      rw [div_lt_div_iff₀ hden hvv'pos]
      have hmul : ((v : ℝ) + (v' : ℝ)) * ((v : ℝ) * (v' : ℝ))
          < (2 * Q) * ((v : ℝ) * (v' : ℝ)) :=
        mul_lt_mul_of_pos_right hkey hvv'pos
      nlinarith
    have hge : (1 : ℝ) / ((v : ℝ) * (v' : ℝ))
        ≤ |((a : ℝ) / (v : ℝ) + (k : ℝ)) - ((a' : ℝ) / (v' : ℝ) + (k' : ℝ))| := by
      rw [hcD]
      have h := one_div_le_abs_int_div (m := v * v') (by positivity) hDne
      simpa [Nat.cast_mul] using h
    exact lt_of_lt_of_le hLHSlt hge

/-! ## Definitions mirroring the frozen statement -/

noncomputable def Q0 (N : ℝ) : ℝ := 1.9 * Real.sqrt N

noncomputable def XN (N : ℝ) : ℕ := Nat.floor (Q0 N)

noncomputable def W (N : ℝ) (u : ℝ) : ℂ := (N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)

noncomputable def K (N : ℝ) (u : ℝ) : ℝ :=
  1 / ((N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * u) ^ 2)

noncomputable def A (v : ℕ) : Finset ℕ := (Finset.range v).filter (fun a => Nat.Coprime a v)

noncomputable def rad (N : ℝ) (v : ℕ) : ℝ := 1 / (2 * (v : ℝ) * Q0 N)

noncomputable def Act (N : ℝ) (v a : ℕ) (x : ℝ) : Prop :=
  ∃ k : ℤ, |x - (a : ℝ) / (v : ℝ) - (k : ℝ)| ≤ rad N v

noncomputable def G (N : ℝ) (v a : ℕ) (x : ℝ) : ℂ := by
  classical
  exact if Act N v a x then
    ((ArithmeticFunction.moebius v : ℤ) : ℂ) /
      ((Nat.totient v : ℂ) * W N (x - (a : ℝ) / (v : ℝ)))
  else 0

noncomputable def Jfun (N : ℝ) (x : ℝ) : ℂ :=
  ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v, G N v a x

/-! ## Elementary facts about `W` and `K` -/

private lemma re_W (N : ℝ) (hN : 0 < N) (u : ℝ) : (W N u).re = (N : ℝ)⁻¹ := by
  unfold W
  rw [← Complex.ofReal_inv N]
  simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im]

private lemma im_W (N : ℝ) (hN : 0 < N) (u : ℝ) : (W N u).im = -(2 * Real.pi * u) := by
  unfold W
  rw [← Complex.ofReal_inv N]
  simp [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

private lemma W_ne_zero (N : ℝ) (hN : 0 < N) (u : ℝ) : W N u ≠ 0 := by
  intro h
  have hre : (W N u).re = 0 := by rw [h]; simp
  rw [re_W N hN u] at hre
  exact (inv_ne_zero (by exact_mod_cast hN.ne')) hre

private lemma norm_W_sq (N : ℝ) (hN : 0 < N) (u : ℝ) :
    ‖W N u‖ ^ 2 = (N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * u) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_W N hN u, im_W N hN u]
  ring

private lemma denom_pos (N : ℝ) (hN : 0 < N) (u : ℝ) :
    0 < (N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * u) ^ 2 := by
  have h1 : (0 : ℝ) < (N : ℝ)⁻¹ ^ 2 := by positivity
  nlinarith [sq_nonneg (2 * Real.pi * u)]

private lemma denom_ne_zero (N : ℝ) (hN : 0 < N) (u : ℝ) :
    (N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * u) ^ 2 ≠ 0 :=
  (denom_pos N hN u).ne'

private lemma K_nonneg (N : ℝ) (hN : 0 < N) (u : ℝ) : 0 ≤ K N u := by
  unfold K
  exact div_nonneg zero_le_one (denom_pos N hN u).le

private lemma continuous_K (N : ℝ) (hN : 0 < N) :
    Continuous (fun u : ℝ => K N u) := by
  unfold K
  have hden : Continuous fun u : ℝ => (N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * u) ^ 2 :=
    continuous_const.add ((continuous_const.mul continuous_id).pow 2)
  exact Continuous.div continuous_const hden (fun u => denom_ne_zero N hN u)

private lemma norm_val_sq (N : ℝ) (hN : 0 < N) (v : ℕ) (hv : 0 < v) (a : ℕ) (x : ℝ) (c : ℂ) :
    ‖c / ((Nat.totient v : ℂ) * W N (x - (a : ℝ) / (v : ℝ)))‖ ^ 2
      = ‖c‖ ^ 2 / ((Nat.totient v : ℝ) ^ 2 *
          ((N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * (x - (a : ℝ) / (v : ℝ))) ^ 2)) := by
  have hW := W_ne_zero N hN (x - (a : ℝ) / (v : ℝ))
  rw [norm_div, div_pow, norm_mul, mul_pow, Complex.norm_natCast]
  rw [norm_W_sq N hN]

private lemma card_A (v : ℕ) : (A v).card = Nat.totient v := by
  rw [Nat.totient_eq_card_coprime v]
  unfold A
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨h.1, Nat.coprime_comm.mp h.2⟩, fun h => ⟨h.1, Nat.coprime_comm.mpr h.2⟩⟩

/-! ## Pointwise domination of a single term -/

private lemma G_norm_le (N : ℝ) (hN : 3 ≤ N) {v : ℕ} (hv : 1 ≤ v) (a : ℕ) (x : ℝ) :
    ‖G N v a x‖ ^ 2 ≤ (1 / (Nat.totient v : ℝ) ^ 2) * K N (x - (a : ℝ) / (v : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le Nat.zero_lt_one hv
  have hφpos : (0 : ℝ) < (Nat.totient v : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hv0)
  by_cases hact : Act N v a x
  · have hG : G N v a x =
        ((ArithmeticFunction.moebius v : ℤ) : ℂ) /
          ((Nat.totient v : ℂ) * W N (x - (a : ℝ) / (v : ℝ))) := by
      unfold G
      rw [if_pos hact]
    rw [hG, norm_val_sq N hN0 v hv0 a x ((ArithmeticFunction.moebius v : ℤ) : ℂ)]
    have hμ : ‖((ArithmeticFunction.moebius v : ℤ) : ℂ)‖ ^ 2 ≤ 1 := by
      rw [Complex.norm_intCast]
      have h1 : |((ArithmeticFunction.moebius v : ℤ) : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := v))
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius v : ℤ) : ℝ)]
    have hDpos : 0 < (Nat.totient v : ℝ) ^ 2 *
        ((N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * (x - (a : ℝ) / (v : ℝ))) ^ 2) := by
      have h1 : (0 : ℝ) < (Nat.totient v : ℝ) ^ 2 := by positivity
      have h2 := denom_pos N hN0 (x - (a : ℝ) / (v : ℝ))
      positivity
    calc ‖((ArithmeticFunction.moebius v : ℤ) : ℂ)‖ ^ 2 /
          ((Nat.totient v : ℝ) ^ 2 *
            ((N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * (x - (a : ℝ) / (v : ℝ))) ^ 2))
        ≤ 1 / ((Nat.totient v : ℝ) ^ 2 *
            ((N : ℝ)⁻¹ ^ 2 + (2 * Real.pi * (x - (a : ℝ) / (v : ℝ))) ^ 2)) := by
          apply div_le_div_of_nonneg_right hμ hDpos.le
      _ = (1 / (Nat.totient v : ℝ) ^ 2) * K N (x - (a : ℝ) / (v : ℝ)) := by
          unfold K
          field_simp
  · have hG : G N v a x = 0 := by
      unfold G
      rw [if_neg hact]
    rw [hG, norm_zero]
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (by positivity) (K_nonneg N hN0 _)

/-! ## Uniqueness of the active arc -/

private lemma measurable_Act (N : ℝ) (v a : ℕ) : MeasurableSet {x : ℝ | Act N v a x} := by
  have h : {x : ℝ | Act N v a x} =
      ⋃ k : ℤ, {x : ℝ | |x - (a : ℝ) / (v : ℝ) - (k : ℝ)| ≤ rad N v} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Act]
  rw [h]
  apply MeasurableSet.iUnion
  intro k
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

private lemma continuous_val (N : ℝ) (hN : 0 < N) {v : ℕ} (hv : 0 < v) (a : ℕ) :
    Continuous fun x : ℝ =>
      ((ArithmeticFunction.moebius v : ℤ) : ℂ) /
        ((Nat.totient v : ℂ) * W N (x - (a : ℝ) / (v : ℝ))) := by
  have hWcont : Continuous fun u : ℝ => W N u := by
    unfold W
    exact continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hφ : (Nat.totient v : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hv).ne'
  refine Continuous.div continuous_const ?_ ?_
  · exact continuous_const.mul (hWcont.comp (continuous_id.sub continuous_const))
  · intro x
    exact mul_ne_zero hφ (W_ne_zero N hN _)

private lemma measurable_G (N : ℝ) (hN : 0 < N) {v : ℕ} (hv : 0 < v) (a : ℕ) :
    Measurable fun x : ℝ => G N v a x := by
  classical
  have hAct := measurable_Act N v a
  have hV := continuous_val N hN hv a
  have h : (fun x : ℝ => G N v a x) =
      fun x : ℝ => if Act N v a x then
        ((ArithmeticFunction.moebius v : ℤ) : ℂ) /
          ((Nat.totient v : ℂ) * W N (x - (a : ℝ) / (v : ℝ))) else 0 := by
    funext x
    unfold G
    rfl
  rw [h]
  exact Measurable.ite hAct hV.measurable measurable_const

private lemma measurable_J (N : ℝ) (hN : 0 < N) :
    Measurable fun x : ℝ => Jfun N x := by
  unfold Jfun
  apply Finset.measurable_sum
  intro v hv
  apply Finset.measurable_sum
  intro a ha
  exact measurable_G N hN (Finset.mem_Icc.mp hv).1 a

private lemma active_unique (N : ℝ) (hN : 3 ≤ N)
    {v a v' a' : ℕ} (hv : v ∈ Finset.Icc 1 (XN N)) (hv' : v' ∈ Finset.Icc 1 (XN N))
    (ha : a ∈ A v) (ha' : a' ∈ A v') (hne : ¬ (v = v' ∧ a = a')) (x : ℝ) :
    ¬ (Act N v a x ∧ Act N v' a' x) := by
  rintro ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
  have hv1' : 1 ≤ v' := (Finset.mem_Icc.mp hv').1
  have haLt : a < v := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have haLt' : a' < v' := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
  have hcop : Nat.Coprime a v := (Finset.mem_filter.mp ha).2
  have hcop' : Nat.Coprime a' v' := (Finset.mem_filter.mp ha').2
  have hXQ : ((XN N : ℕ) : ℝ) ≤ Q0 N := by
    unfold XN
    exact Nat.floor_le (by unfold Q0; positivity)
  have hQeq : Q0 N = 1.9 * Real.sqrt N := rfl
  have hvQ : (v : ℝ) ≤ 1.9 * Real.sqrt N := by
    have h1 : (v : ℝ) ≤ (XN N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).2
    linarith [hXQ]
  have hvQ' : (v' : ℝ) ≤ 1.9 * Real.sqrt N := by
    have h1 : (v' : ℝ) ≤ (XN N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv').2
    linarith [hXQ]
  have hsep := arc_separation N hN v a v' a' k k' hv1 hvQ hv1' hvQ' haLt haLt' hcop hcop' hne
  have hk1 : |((a : ℝ) / (v : ℝ) + (k : ℝ)) - x| ≤ 1 / (2 * (v : ℝ) * (1.9 * Real.sqrt N)) := by
    have e : ((a : ℝ) / (v : ℝ) + (k : ℝ)) - x = -(x - (a : ℝ) / (v : ℝ) - (k : ℝ)) := by ring
    rw [e, abs_neg]
    simpa [rad, Q0] using hk
  have hk2 : |x - ((a' : ℝ) / (v' : ℝ) + (k' : ℝ))| ≤
      1 / (2 * (v' : ℝ) * (1.9 * Real.sqrt N)) := by
    have e : x - ((a' : ℝ) / (v' : ℝ) + (k' : ℝ)) =
        x - (a' : ℝ) / (v' : ℝ) - (k' : ℝ) := by ring
    rw [e]
    simpa [rad, Q0] using hk'
  have htri : |((a : ℝ) / (v : ℝ) + (k : ℝ)) - ((a' : ℝ) / (v' : ℝ) + (k' : ℝ))|
      ≤ 1 / (2 * (v : ℝ) * (1.9 * Real.sqrt N)) +
        1 / (2 * (v' : ℝ) * (1.9 * Real.sqrt N)) := by
    have := abs_sub_le ((a : ℝ) / (v : ℝ) + (k : ℝ)) x ((a' : ℝ) / (v' : ℝ) + (k' : ℝ))
    linarith
  linarith [hsep, htri]

/-! ## The L² estimate -/

lemma integral_bound (N : ℝ) (hN : 3 ≤ N) :
    (∫ x in (0 : ℝ)..1, ‖Jfun N x‖ ^ 2)
      ≤ (N / 2) * (∑ v ∈ Finset.Icc 1 (XN N), (1 : ℝ) / (Nat.totient v : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hpoint : ∀ x : ℝ, ‖Jfun N x‖ ^ 2 ≤
      ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
        (1 / (Nat.totient v : ℝ) ^ 2) * K N (x - (a : ℝ) / (v : ℝ)) := by
    intro x
    have hinner_eq : ∀ v ∈ Finset.Icc 1 (XN N),
        ‖∑ a ∈ A v, G N v a x‖ ^ 2 = ∑ a ∈ A v, ‖G N v a x‖ ^ 2 := by
      intro v hv
      apply norm_sq_sum_eq_sum_norm_sq
      intro a ha a' ha' hne
      by_cases h1 : G N v a x = 0
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        have hact1 : Act N v a x := by
          by_contra hna
          exact h1 (by unfold G; rw [if_neg hna])
        have hact2 : Act N v a' x := by
          by_contra hna
          exact h2 (by unfold G; rw [if_neg hna])
        exact active_unique N hN hv hv ha ha'
          (fun hp => hne hp.2) x ⟨hact1, hact2⟩
    have houter_eq : ‖Jfun N x‖ ^ 2 =
        ∑ v ∈ Finset.Icc 1 (XN N), ‖∑ a ∈ A v, G N v a x‖ ^ 2 := by
      unfold Jfun
      apply norm_sq_sum_eq_sum_norm_sq
      intro v hv v' hv' hne
      by_cases h1 : (∑ a ∈ A v, G N v a x) = 0
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        obtain ⟨a, ha, hga⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        obtain ⟨a', ha', hga'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
        have hact1 : Act N v a x := by
          by_contra hna
          exact hga (by unfold G; rw [if_neg hna])
        have hact2 : Act N v' a' x := by
          by_contra hna
          exact hga' (by unfold G; rw [if_neg hna])
        exact active_unique N hN hv hv' ha ha'
          (fun hp => hne hp.1) x ⟨hact1, hact2⟩
    rw [houter_eq]
    apply Finset.sum_le_sum
    intro v hv
    rw [hinner_eq v hv]
    apply Finset.sum_le_sum
    intro a ha
    exact G_norm_le N hN (Finset.mem_Icc.mp hv).1 a x
  have hHcont : Continuous fun x : ℝ => ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
      (1 / (Nat.totient v : ℝ) ^ 2) * K N (x - (a : ℝ) / (v : ℝ)) := by
    apply continuous_finsetSum
    intro v hv
    apply continuous_finsetSum
    intro a ha
    have hKc : Continuous fun x : ℝ => K N (x - (a : ℝ) / (v : ℝ)) :=
      (continuous_K N hN0).comp (by fun_prop)
    exact hKc.const_mul _
  have hHIntOn : IntegrableOn
      (fun x : ℝ => ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
        (1 / (Nat.totient v : ℝ) ^ 2) * K N (x - (a : ℝ) / (v : ℝ)))
      (Set.Ioc (0 : ℝ) 1) volume := hHcont.integrableOn_Ioc
  have hJmeas : Measurable fun x : ℝ => ‖Jfun N x‖ ^ 2 :=
    (measurable_J N hN0).norm.pow_const 2
  have hIntJ : IntervalIntegrable (fun x : ℝ => ‖Jfun N x‖ ^ 2) volume 0 1 := by
    constructor
    · refine Integrable.mono' hHIntOn hJmeas.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpoint x
    · have hempty : Set.Ioc (1 : ℝ) 0 = ∅ := Set.Ioc_eq_empty_of_le (by norm_num)
      rw [hempty]
      exact integrableOn_empty
  have hIntH : (∫ x in (0 : ℝ)..1, ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
        (1 / (Nat.totient v : ℝ) ^ 2) * K N (x - (a : ℝ) / (v : ℝ)))
      = ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
        (1 / (Nat.totient v : ℝ) ^ 2) *
          (∫ x in (0 : ℝ)..1, K N (x - (a : ℝ) / (v : ℝ))) := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro v hv
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro a ha
        rw [intervalIntegral.integral_const_mul]
      · intro a ha
        have hKc : Continuous fun x : ℝ => K N (x - (a : ℝ) / (v : ℝ)) :=
          (continuous_K N hN0).comp (continuous_id.sub continuous_const)
        exact (Continuous.intervalIntegrable hKc (μ := volume) 0 1).const_mul _
    · intro v hv
      have hcontv : Continuous fun x : ℝ => ∑ a ∈ A v,
          (1 / (Nat.totient v : ℝ) ^ 2) * K N (x - (a : ℝ) / (v : ℝ)) := by
        apply continuous_finsetSum
        intro a ha
        have hKc : Continuous fun x : ℝ => K N (x - (a : ℝ) / (v : ℝ)) :=
          (continuous_K N hN0).comp (continuous_id.sub continuous_const)
        exact hKc.const_mul _
      exact Continuous.intervalIntegrable hcontv (μ := volume) 0 1
  have hSumBound : (∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
        (1 / (Nat.totient v : ℝ) ^ 2) *
          (∫ x in (0 : ℝ)..1, K N (x - (a : ℝ) / (v : ℝ))))
      ≤ ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
        (1 / (Nat.totient v : ℝ) ^ 2) * (N / 2) := by
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left
    · apply K_integral_le N ((a : ℝ) / (v : ℝ)) hN
      · apply div_nonneg (by positivity)
        exact_mod_cast (Nat.zero_le v)
      · have hv0 : (0 : ℝ) < v := by
          have := (Finset.mem_Icc.mp hv).1
          exact_mod_cast (by omega : 0 < v)
        rw [div_le_one hv0]
        exact_mod_cast (le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))
    · positivity
  have hCardSum : (∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
        (1 / (Nat.totient v : ℝ) ^ 2) * (N / 2))
      = (N / 2) * (∑ v ∈ Finset.Icc 1 (XN N), (1 : ℝ) / (Nat.totient v : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hv0 : 0 < v := by
      have := (Finset.mem_Icc.mp hv).1
      omega
    have hφ0 : (Nat.totient v : ℝ) ≠ 0 := by
      have h : (0 : ℝ) < (Nat.totient v : ℝ) := by
        exact_mod_cast (Nat.totient_pos.mpr hv0)
      exact h.ne'
    rw [Finset.sum_const, card_A v, nsmul_eq_mul]
    field_simp
  calc (∫ x in (0 : ℝ)..1, ‖Jfun N x‖ ^ 2)
      ≤ ∫ x in (0 : ℝ)..1, ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
          (1 / (Nat.totient v : ℝ) ^ 2) * K N (x - (a : ℝ) / (v : ℝ)) :=
        intervalIntegral.integral_mono (by norm_num) hIntJ
          (hHcont.intervalIntegrable (μ := volume) 0 1) (fun x => hpoint x)
    _ = ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
          (1 / (Nat.totient v : ℝ) ^ 2) *
            (∫ x in (0 : ℝ)..1, K N (x - (a : ℝ) / (v : ℝ))) := hIntH
    _ ≤ ∑ v ∈ Finset.Icc 1 (XN N), ∑ a ∈ A v,
          (1 / (Nat.totient v : ℝ) ^ 2) * (N / 2) := hSumBound
    _ = (N / 2) * (∑ v ∈ Finset.Icc 1 (XN N), (1 : ℝ) / (Nat.totient v : ℝ)) := hCardSum

end MajorArcMain


/-- The L² bound for the major-arc model `J` (frozen platform statement). -/
theorem Conjectures.Goldbach.KcDeviationMajorArcModelL2 : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N → let Q := 1.9 * Real.sqrt N; let w := fun u : ℝ => ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)); let J := fun x : ℝ => ∑ v ∈ Finset.Icc 1 (Nat.floor Q), ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v), if ∃ k : ℤ, |x - (a : ℝ) / (v : ℝ) - (k : ℝ)| ≤ 1 / (2 * (v : ℝ) * Q) then ((ArithmeticFunction.moebius v : ℤ) : ℂ) / ((Nat.totient v : ℂ) * w (x - (a : ℝ) / (v : ℝ))) else 0; (∫ x in (0 : ℝ)..1, ‖J x‖ ^ 2) ≤ C * N * Real.log (3 * N)
) := by
  refine ⟨Real.exp (Real.pi ^ 2), Real.exp_pos _, ?_⟩
  intro N hN
  dsimp only
  change (∫ x in (0 : ℝ)..1, ‖MajorArcMain.Jfun N x‖ ^ 2) ≤
    Real.exp (Real.pi ^ 2) * N * Real.log (3 * N)
  have hX : ((MajorArcMain.XN N : ℕ) : ℝ) = ((Nat.floor (1.9 * Real.sqrt N) : ℕ) : ℝ) := rfl
  calc (∫ x in (0 : ℝ)..1, ‖MajorArcMain.Jfun N x‖ ^ 2)
      ≤ (N / 2) * (∑ v ∈ Finset.Icc 1 (MajorArcMain.XN N),
          (1 : ℝ) / (Nat.totient v : ℝ)) := MajorArcMain.integral_bound N hN
    _ ≤ (N / 2) * (Real.exp (Real.pi ^ 2) *
          (1 + Real.log ((MajorArcMain.XN N : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact MajorArcMain.inv_totient_sum_le (MajorArcMain.XN N)
    _ = Real.exp (Real.pi ^ 2) * N *
          ((1 + Real.log ((MajorArcMain.XN N : ℕ) : ℝ)) / 2) := by ring
    _ ≤ Real.exp (Real.pi ^ 2) * N * Real.log (3 * N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact MajorArcMain.log_floor_le N hN

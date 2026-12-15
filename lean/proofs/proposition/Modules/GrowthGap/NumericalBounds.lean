import Target

open Finset Real

theorem log_scaled_bounds {x y low high : ℝ} (k : ℤ)
    (hscale : x = (2 : ℝ)^k*y) (hy : 1 ≤ y) (hy' : y ≤ 2)
    (hlo : low ≤ (k : ℝ)*(if k < 0 then 0.6931471808 else 0.6931471803) +
      2*(∑ i ∈ range 6, ((y-1)/(y+1))^(2*i+1)/(2*i+1)))
    (hhi : (k : ℝ)*(if k < 0 then 0.6931471803 else 0.6931471808) +
      2*((∑ i ∈ range 6, ((y-1)/(y+1))^(2*i+1)/(2*i+1)) +
        ((y-1)/(y+1))^13/(1-((y-1)/(y+1))^2)) ≤ high) :
    low ≤ log x ∧ log x ≤ high := by
  have hypos : 0 < y := by linarith
  let z := (y-1)/(y+1)
  have hden : 0 < y+1 := by linarith
  have hz : 0 ≤ z := div_nonneg (by linarith) hden.le
  have hz' : z < 1 := by dsimp [z]; rw [div_lt_one hden]; linarith
  have heq : (1+z)/(1-z) = y := by
    have hpos : 0 < 1-z := by linarith
    apply (div_eq_iff hpos.ne').2
    dsimp [z]
    field_simp
    <;> ring
  have ht := sum_range_le_log_div hz hz' 6
  have ht' := log_div_le_sum_range_add hz hz' 6
  rw [heq] at ht ht'
  rw [hscale, log_mul (by positivity) hypos.ne', log_zpow]
  change low ≤ (k : ℝ)*log 2 + log y ∧ (k : ℝ)*log 2 + log y ≤ high
  change low ≤ (k : ℝ)*(if k < 0 then _ else _) + 2*(∑ i ∈ range 6, z^(2*i+1)/(2*i+1)) at hlo
  change (k : ℝ)*(if k < 0 then _ else _) +
    2*((∑ i ∈ range 6, z^(2*i+1)/(2*i+1)) + z^13/(1-z^2)) ≤ high at hhi
  have hl2 := Real.log_two_gt_d9.le
  have hh2 := Real.log_two_lt_d9.le
  by_cases h : k < 0
  · have hk : (k : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [ite_eq_left h] at hlo hhi
    constructor
    · linarith [mul_le_mul_of_nonpos_left hh2 hk]
    · linarith [mul_le_mul_of_nonpos_left hl2 hk]
  · have hk : 0 ≤ (k : ℝ) := by exact_mod_cast (le_of_not_gt h)
    simp only [ite_eq_right h] at hlo hhi
    constructor
    · linarith [mul_le_mul_of_nonneg_left hl2 hk]
    · linarith [mul_le_mul_of_nonneg_left hh2 hk]

theorem log_exp_sub_one_sub_upper {x y : ℝ} (hx : 0 < x) (hy : exp x ≤ y) :
    log (exp x - 1 - x) ≤ log (y - 1 - x) := by
  apply log_le_log _ (by linarith)
  have h := Real.sum_le_exp_of_nonneg hx.le 3
  norm_num [Finset.sum_range_succ] at h
  nlinarith [mul_pos hx hx]

theorem exp_seven_quarters_le : exp (7/4 : ℝ) ≤ 5.754604 := by
  have h := Real.exp_bound' (x := (7/16 : ℝ)) (n := 10) (by norm_num) (by norm_num) (by decide)
  have hb : exp (7/16 : ℝ) ≤ 1.54883034 := by
    norm_num [Finset.sum_range_succ] at h
    linarith
  rw [show (7/4 : ℝ) = 4*(7/16) by norm_num, show exp (4*(7/16 : ℝ)) = exp (7/16 : ℝ)^4 from
    by simpa using (exp_nat_mul (7/16 : ℝ) 4)]
  exact (pow_le_pow_left₀ (exp_pos _).le hb 4).trans (by norm_num)

theorem exp_five_halves_le : exp (5/2 : ℝ) ≤ 12.182496 := by
  have h := Real.exp_bound' (x := (5/8 : ℝ)) (n := 12) (by norm_num) (by norm_num) (by decide)
  have hb : exp (5/8 : ℝ) ≤ 1.8682460 := by
    norm_num [Finset.sum_range_succ] at h
    linarith
  rw [show (5/2 : ℝ) = 4*(5/8) by norm_num, show exp (4*(5/8 : ℝ)) = exp (5/8 : ℝ)^4 from
    by simpa using (exp_nat_mul (5/8 : ℝ) 4)]
  exact (pow_le_pow_left₀ (exp_pos _).le hb 4).trans (by norm_num)

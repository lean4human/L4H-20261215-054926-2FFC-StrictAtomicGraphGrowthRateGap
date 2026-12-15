import Target

open Real

theorem graphRateLowerBound {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : 0 < x) (ht : (1/2 : ℝ) ≤ tailProb (d+1) x) :
    (d : ℝ) * (1-log (2*d)) - log 2 ≤
      log ((2*d/exp 1)^d * (exp x * tailProb (d+1) x) / x^(2*d)) := by
  let D : ℝ := d
  change D * (1-log (2*D)) - log 2 ≤
    log ((2*D/exp 1)^d * (exp x * tailProb (d+1) x) / x^(2*d))
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (show 0 < d by omega)
  have htpos : 0 < tailProb (d+1) x := by linarith
  have h2D : 0 < 2*D := by positivity
  have hlogtail : -log 2 ≤ log (tailProb (d+1) x) := by
    have h := log_le_log (show 0 < (1/2 : ℝ) by norm_num) ht
    rw [one_div, log_inv] at h
    exact h
  have hy := log_le_sub_one_of_pos (div_pos hx h2D)
  rw [log_div hx.ne' h2D.ne'] at hy
  have hyr := mul_le_mul_of_nonneg_left hy h2D.le
  have hcancel : (2*D)*(x/(2*D)-1) = x-2*D := by
    field_simp
    <;> ring
  rw [hcancel] at hyr
  have hbase : 0 < (2*D/exp 1)^d := by positivity
  have hprod : 0 < exp x * tailProb (d+1) x := mul_pos (exp_pos x) htpos
  rw [log_div (mul_pos hbase hprod).ne' (pow_ne_zero _ hx.ne'),
    log_mul hbase.ne' hprod.ne', log_pow, log_div h2D.ne' (exp_ne_zero 1),
    log_exp, log_mul (exp_ne_zero x) htpos.ne', log_exp, log_pow]
  push_cast
  linarith

theorem largeDimensionRateComparison {d : ℕ} (hd : 11 ≤ d) :
    (7-(d : ℝ))*log 2 - 1 - log (Nat.factorial (d+1)) <
      (d : ℝ)*(1-log (2*d)) - log 2 := by
  let D : ℝ := d
  have hD : 11 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hpos : 0 < D := by linarith
  have hd0 : d ≠ 0 := by omega
  have hfactorial : (Nat.factorial (d+1) : ℝ) = (D+1)*(Nat.factorial d : ℝ) := by
    simp [Nat.factorial_succ, D]
  have hexp : (27/10 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hsqrt : (8 : ℝ) < √(2*π*D) := by
    have hp : 0 < 2*π*D := by positivity
    have hsq := sq_sqrt hp.le
    have hbig : 64 < 2*π*D := by
      have h := mul_lt_mul_of_pos_right hpi hpos
      linarith
    nlinarith [sqrt_nonneg (2*π*D)]
  have hprod : (256 : ℝ) < exp 1*(D+1)*√(2*π*D) := by
    have h1 : (27/10 : ℝ)*12 ≤ exp 1*(D+1) :=
      mul_le_mul hexp.le (by linarith) (by norm_num) (exp_pos 1).le
    have h2 := mul_le_mul h1 hsqrt.le (by norm_num : (0 : ℝ) ≤ 8)
      (show 0 ≤ exp 1*(D+1) by positivity)
    linarith
  have hlogs := log_lt_log (by norm_num : (0 : ℝ) < 256) hprod
  rw [show (256 : ℝ) = 2^8 by norm_num, log_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_sqrt (by positivity), log_mul (by positivity) hpos.ne'] at hlogs
  norm_num only [Nat.cast_ofNat] at hlogs
  have hstirling := Stirling.le_log_factorial_stirling hd0
  change D*log D-D+log D/2+log (2*π)/2 ≤ log (Nat.factorial d) at hstirling
  change (7-D)*log 2-1-log (Nat.factorial (d+1)) < D*(1-log (2*D))-log 2
  rw [hfactorial, log_mul (by positivity) (by positivity), log_mul (by norm_num) hpos.ne']
  linarith

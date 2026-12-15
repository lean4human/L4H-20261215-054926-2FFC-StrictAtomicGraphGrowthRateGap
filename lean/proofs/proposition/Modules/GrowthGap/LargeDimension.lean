import Target

open Real

private theorem log_one_sub_le_quadratic {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    log (1 - z) ≤ -z - z^2/4 := by
  have hhalf : 0 < 1 - z/2 := by linarith
  have hrem : 0 < 1 - z/(2-z) := by
    have h : 0 < 2-z := by linarith
    rw [sub_pos, div_lt_one h]
    linarith
  have hden : 0 < 2-z := by linarith
  have hfactor : 1 - z = (1-z/2) * (1-z/(2-z)) := by
    field_simp [hden.ne']
    <;> ring
  have hrat : z/2 + z/(2-z) ≥ z + z^2/4 := by
    suffices z/2 + z^2/4 ≤ z/(2-z) by linarith
    apply (le_div_iff₀ hden).2
    nlinarith [pow_nonneg hz 3]
  rw [hfactor, log_mul hhalf.ne' hrem.ne']
  linarith [log_le_sub_one_of_pos hhalf, log_le_sub_one_of_pos hrem]

private theorem firstEndpoint {d : ℕ} (hd : 11 ≤ d) :
    correction d (((d : ℝ) - 2)/(2*d)) ≤ (7-(d : ℝ))*log 2-2 := by
  let D : ℝ := d
  change correction d ((D-2)/(2*D)) ≤ (7-D)*log 2-2
  have hD : 11 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hpos : 0 < D := by linarith
  have hm : 0 < 1-2/D := by rw [sub_pos, div_lt_one hpos]; linarith
  have hp : 0 < 1+2/D := by positivity
  have hk : 0 ≤ (D-1)*(D-2)/(D+2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hu : (D-2)/(2*D) = (1-2/D)/2 := by field_simp <;> ring
  have hv : 1 - (D-2)/(2*D) = (1+2/D)/2 := by field_simp <;> ring
  have hcoef : (D-1)*((D-2)/(2*D))/(1-(D-2)/(2*D)) =
      (D-1)*(D-2)/(D+2) := by
    rw [hv]
    have hD2 : D + 2 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hlower : 2/(D+2) ≤ log (1+2/D) := by
    have hl := one_sub_inv_le_log_of_pos hp
    convert hl using 1
    have hD2 : D + 2 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hlog2 : 1/2 < log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hsmall : (6-4/D-12*log 2)/(D+2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · have : 0 ≤ 4/D := by positivity
      linarith
    · positivity
  unfold correction
  change (D-1)*((D-2)/(2*D))/(1-(D-2)/(2*D))*log ((D-2)/(2*D)) -
    2*log (1-(D-2)/(2*D)) ≤ _
  rw [hcoef, hv, hu, log_div hm.ne' (by norm_num), log_div hp.ne' (by norm_num)]
  calc
    _ ≤ (D-1)*(D-2)/(D+2)*(-2/D-log 2) - 2*(2/(D+2)-log 2) := by
      have hlog : log (1-2/D) ≤ -(2/D) := by
        have hlog' := log_le_sub_one_of_pos hm
        linarith only [hlog']
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hlog (log 2)) hk
      have hneg : (-(2/D) : ℝ) = -2/D := by ring
      rw [hneg] at h
      linarith
    _ = (7-D)*log 2-2 + (6-4/D-12*log 2)/(D+2) := by
      have hD2 : D + 2 ≠ 0 := by positivity
      field_simp
      <;> ring
    _ ≤ _ := by linarith

private theorem secondEndpoint {d : ℕ} (hd : 11 ≤ d) :
    correction d (2*(((d : ℝ)-2)/(2*d))) ≤ (7-(d : ℝ))*log 2-2 := by
  let D : ℝ := d
  change correction d (2*((D-2)/(2*D))) ≤ (7-D)*log 2-2
  have hD : 11 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hpos : 0 < D := by linarith
  have hy : 0 ≤ 2/D := by positivity
  have hy1 : 2/D < 1 := by rw [div_lt_one hpos]; linarith
  have hc : 0 ≤ (D-1)*(D-2)/2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hu : 2*((D-2)/(2*D)) = 1-2/D := by field_simp <;> ring
  have he : (D-1)*(1-2/D)/(2/D) = (D-1)*(D-2)/2 := by field_simp <;> ring
  have hsub : 1-(1-2/D) = 2/D := by ring
  have hquad := log_one_sub_le_quadratic hy hy1
  have hbase : log (11/2 : ℝ) ≤ 2*log 2 + 3/8 := by
    have hscale : (11/2 : ℝ) = 2^2 * (11/8) := by norm_num
    rw [hscale, log_mul (by norm_num) (by norm_num), log_pow]
    linarith [log_le_sub_one_of_pos (show 0 < (11/8 : ℝ) by norm_num)]
  have hconc : log (D/2) ≤ log (11/2) + (D-11)/11 := by
    have hratio : D/2 = (11/2)*(D/11) := by ring
    rw [hratio, log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (show 0 < D/11 by positivity)]
  have hlog2 : log (2 : ℝ) ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have hlog2pos : 0 ≤ log (2 : ℝ) := by positivity
  have hmult := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ D-7 by linarith)
  unfold correction
  change (D-1)*(2*((D-2)/(2*D)))/(1-2*((D-2)/(2*D)))*
    log (2*((D-2)/(2*D))) - 2*log (1-2*((D-2)/(2*D))) ≤ _
  have hlog : log (2/D) = -log (D/2) := by
    rw [show 2/D = (D/2)⁻¹ by field_simp, log_inv]
  rw [hu, hsub, he, hlog]
  calc
    _ ≤ (D-1)*(D-2)/2*(-(2/D)-(2/D)^2/4) + 2*log (D/2) := by
      linarith [mul_le_mul_of_nonneg_left hquad hc]
    _ = -D+5/2-1/(2*D)-1/D^2 + 2*log (D/2) := by
      field_simp
      <;> ring
    _ ≤ -D + 5/2 + 2*(2*log 2 + 3/8 + (D-11)/11) := by
      have h₁ : 0 ≤ 1/(2*D) := by positivity
      have h₂ : 0 ≤ 1/D^2 := by positivity
      linarith
    _ ≤ (7-D)*log 2 - 2 := by
      linarith

theorem largeDimensionUpperRate {d : ℕ} (hd : 11 ≤ d) :
    upperRate d ≤ (7-(d : ℝ))*log 2 - 1 - log (Nat.factorial (d+1)) := by
  have h2 : d ≠ 2 := by omega
  have h3 : d ≠ 3 := by omega
  simp only [upperRate, ite_eq_right h2, ite_eq_right h3]
  have h := max_le (firstEndpoint hd) (secondEndpoint hd)
  unfold etaBound
  linarith

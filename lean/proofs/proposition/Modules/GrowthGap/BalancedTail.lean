import Target

open Finset Real

theorem balancedTailLowerBound {d N : ℕ} (hdN : d+1 ≤ N) {r x : ℝ}
    (hr : 0 < r) (hx : 0 < x) (weight : ℕ → ℝ)
    (hzero : ∀ i < d+1, weight i = 0)
    (hweight : ∀ i < N, 0 ≤ weight i ∧
      weight i ≤ (Nat.factorial (2*d) : ℝ) * (r^i / Nat.factorial i) / r^(2*d))
    (hslope : ∑ i ∈ range N, weight i * ((i : ℝ) - (2*d : ℕ)) = 0) :
    ∑ i ∈ range N, weight i ≤
      (Nat.factorial (2*d) : ℝ) * (exp x * tailProb (d+1) x) / x^(2*d) := by
  let f : ℕ → ℝ := fun i => x^i / Nat.factorial i
  let k := 2*d
  let C : ℝ := Nat.factorial k
  have hC : 0 < C := by dsimp [C]; positivity
  have hxp : 0 < x^k := by positivity
  have hrp : 0 < r^k := by positivity
  have hf : HasSum f (exp x) := by
    change HasSum (fun i => x^i / (Nat.factorial i : ℝ)) (exp x)
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hpartial : ∑ i ∈ range N, f i ≤ exp x :=
    sum_le_hasSum _ (fun i _ => by unfold f; positivity) hf
  have htail : exp x * tailProb (d+1) x = exp x - ∑ i ∈ range (d+1), f i := by
    have h : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    unfold tailProb
    rw [mul_sub, mul_one, ← mul_assoc, h, one_mul]
  have hsplit := sum_sdiff (s₁ := range (d+1)) (s₂ := range N)
    (range_mono hdN) (f := f)
  have htail' : ∑ i ∈ range N \ range (d+1), f i ≤ exp x * tailProb (d+1) x := by
    linarith
  have hterm (i : ℕ) (hi : i < N) (hmin : d+1 ≤ i) :
      weight i * (1 + ((i : ℝ) - (k : ℝ)) * log (x/r)) ≤ C * f i / x^k := by
    have hw := hweight i hi
    have hfac : 0 < (Nat.factorial i : ℝ) := by positivity
    let y := ((i : ℝ) - (k : ℝ)) * log (x/r)
    have htangent := mul_le_mul_of_nonneg_left (add_one_le_exp y) hw.1
    have hscale : C * (r^i / Nat.factorial i) / r^k * exp y = C * f i / x^k := by
      have hleft : 0 < C * (r^i / Nat.factorial i) / r^k * exp y := by positivity
      have hright : 0 < C * f i / x^k := by unfold f; positivity
      apply (log_injOn_pos hleft hright)
      have hri : 0 < r^i / (Nat.factorial i : ℝ) := by positivity
      have hxi : 0 < f i := by unfold f; positivity
      have hscaled : 0 < C * (r^i / Nat.factorial i) / r^k := by positivity
      rw [log_mul hscaled.ne' (exp_ne_zero _), log_exp,
        log_div (mul_pos hC hri).ne' hrp.ne', log_mul hC.ne' hri.ne',
        log_div (pow_ne_zero _ hr.ne') hfac.ne',
        log_div (mul_pos hC hxi).ne' hxp.ne', log_mul hC.ne' hxi.ne']
      unfold f y
      rw [log_div (pow_ne_zero _ hx.ne') hfac.ne', log_div hx.ne' hr.ne']
      simp only [log_pow]
      ring
    have hw' := mul_le_mul_of_nonneg_right hw.2 (exp_pos y).le
    change weight i * (1 + y) ≤ _
    rw [add_comm 1]
    exact htangent.trans (hscale ▸ hw')
  let g : ℕ → ℝ := fun i =>
    weight i * (1 + ((i : ℝ) - (k : ℝ)) * log (x/r))
  have hgzero : ∑ i ∈ range (d+1), g i = 0 :=
    sum_eq_zero fun i hi => by simp [g, hzero i (mem_range.mp hi)]
  have hgsplit := sum_sdiff (s₁ := range (d+1)) (s₂ := range N)
    (range_mono hdN) (f := g)
  have hgsum : ∑ i ∈ range N, g i = ∑ i ∈ range N, weight i := by
    unfold g
    simp_rw [mul_add, mul_one, ← mul_assoc, sum_add_distrib, ← sum_mul]
    have hh : ∑ i ∈ range N, weight i * ((i : ℝ) - (k : ℝ)) = 0 := hslope
    rw [hh, zero_mul, add_zero]
  calc
    _ = ∑ i ∈ range N \ range (d+1), g i := by linarith
    _ ≤ ∑ i ∈ range N \ range (d+1), (C * f i / x^k) := by
      apply sum_le_sum
      intro i hi
      exact hterm i (mem_range.mp (mem_sdiff.mp hi).1)
        (Nat.le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h)))
    _ = C * (∑ i ∈ range N \ range (d+1), f i) / x^k := by
      rw [mul_sum, sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htail' hC.le) hxp.le

theorem logGraphRate_of_balancedTail {d : ℕ} (hd : 0 < d) {x c : ℝ}
    (hx : 0 < x) (hc : 0 < c)
    (hlower : c ≤ (Nat.factorial (2*d) : ℝ) * (exp x * tailProb (d+1) x) / x^(2*d)) :
    (d : ℝ) * (log (2*d)-1) + log c - log (Nat.factorial (2*d)) ≤
      log ((2*d/exp 1)^d * (exp x * tailProb (d+1) x) / x^(2*d)) := by
  let f : ℝ := exp x * tailProb (d+1) x / x^(2*d)
  let C : ℝ := Nat.factorial (2*d)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlower' : c ≤ C * f := by
    dsimp [C, f]
    simpa only [mul_div_assoc] using hlower
  have hf : 0 < f := pos_of_mul_pos_right (hc.trans_le hlower') hC.le
  have hlog := log_le_log hc hlower'
  rw [log_mul hC.ne' hf.ne'] at hlog
  have h2d : 0 < 2*(d : ℝ) := by positivity
  have hbase : 0 < (2*(d : ℝ)/exp 1)^d := by positivity
  rw [mul_div_assoc, log_mul hbase.ne' hf.ne', log_pow,
    log_div h2d.ne' (exp_ne_zero 1), log_exp]
  linarith

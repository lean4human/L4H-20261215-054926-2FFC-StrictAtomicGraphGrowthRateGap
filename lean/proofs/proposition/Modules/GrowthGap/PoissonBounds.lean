import Target

open Finset Real

private noncomputable def expTerm (x : ℝ) (i : ℕ) : ℝ :=
  x^i / (Nat.factorial i : ℝ)

private theorem expTerm_succ (x : ℝ) (i : ℕ) :
    expTerm x (i + 1) * ((i : ℝ) + 1) = x * expTerm x i := by
  simp only [expTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hi : (Nat.factorial i : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hp : (i : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

private theorem expTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ expTerm x i := by unfold expTerm; positivity

private theorem expTerm_pos {x : ℝ} (hx : 0 < x) (i : ℕ) :
    0 < expTerm x i := by unfold expTerm; positivity

private theorem expTerm_sum_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ range n, expTerm x i ≤ exp x := by
  have h : HasSum (expTerm x) (exp x) := by
    change HasSum (fun i => x^i / (Nat.factorial i : ℝ)) (exp x)
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact sum_le_hasSum _ (fun i _ => expTerm_nonneg hx i) h

private theorem tailProb_scaled (j : ℕ) (x : ℝ) :
    exp x * tailProb j x = exp x - ∑ i ∈ range j, expTerm x i := by
  have h : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  unfold tailProb expTerm
  rw [mul_sub, mul_one, ← mul_assoc, h, one_mul]

private theorem expTerm_pair {m j : ℕ} (hj : j < m) :
    expTerm (m : ℝ) (m - 1 - j) ≤ expTerm (m : ℝ) (m + j) := by
  have hm : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  induction j with
  | zero =>
      have hm1 : m - 1 + 1 = m := by omega
      have h := expTerm_succ (m : ℝ) (m-1)
      have hn : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
      rw [hm1, hn] at h
      simp only [Nat.sub_zero, Nat.add_zero]
      nlinarith
  | succ j ih =>
      have hj' : j < m := by omega
      have hpre := ih hj'
      let p := m-1-(j+1)
      let q := m+j
      have hp : p+1=m-1-j := by dsimp [p]; omega
      have hq : q+1=m+(j+1) := by dsimp [q]; omega
      have h1 := expTerm_succ (m : ℝ) p
      have h2 := expTerm_succ (m : ℝ) q
      have hpq : ((p : ℝ)+1) * ((q : ℝ)+1) ≤ (m : ℝ)^2 := by
        have hh : (p + 1) + (q+1) = 2*m := by dsimp [p, q]; omega
        have hh' : ((p : ℝ)+1) + ((q : ℝ)+1) = 2*(m : ℝ) := by exact_mod_cast hh
        nlinarith [sq_nonneg ((p : ℝ) + 1 - (m : ℝ))]
      rw [← hp] at hpre
      change expTerm (m : ℝ) (p+1) ≤ expTerm (m : ℝ) q at hpre
      have ht1 := mul_le_mul_of_nonneg_left hpre
        (show 0 ≤ (m : ℝ)*((p : ℝ)+1) by positivity)
      have ht2 := mul_le_mul_of_nonneg_right hpq (expTerm_nonneg hmR.le (q+1))
      have ht3 : (m : ℝ)^2 * expTerm (m : ℝ) p ≤ (m : ℝ)^2 * expTerm (m : ℝ) (q+1) := by
        calc
          _ = (m : ℝ)*((p : ℝ)+1)*expTerm (m : ℝ) (p+1) := by
            linear_combination -(m : ℝ) * h1
          _ ≤ (m : ℝ)*((p : ℝ)+1)*expTerm (m : ℝ) q := ht1
          _ = ((p : ℝ)+1)*((q : ℝ)+1)*expTerm (m : ℝ) (q+1) := by
            linear_combination -((p : ℝ)+1) * h2
          _ ≤ _ := ht2
      simpa only [p, ← hq] using le_of_mul_le_mul_left ht3 (by positivity)

theorem half_le_tailProb_at_index (m : ℕ) :
    (1/2 : ℝ) ≤ tailProb m m := by
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hp := expTerm_sum_le_exp hm (m+m)
  rw [sum_range_add] at hp
  have hpair : (∑ i ∈ range m, expTerm (m : ℝ) i) ≤
      ∑ i ∈ range m, expTerm (m : ℝ) (m+i) := by
    rw [← sum_range_reflect (fun i => expTerm (m : ℝ) i)]
    exact sum_le_sum fun j hj => expTerm_pair (mem_range.mp hj)
  have hdiff := tailProb_scaled m (m : ℝ)
  have h : exp (m : ℝ) / 2 ≤ exp (m : ℝ) * tailProb m (m : ℝ) := by
    linarith
  apply le_of_mul_le_mul_left _ (exp_pos (m : ℝ))
  linarith

private theorem hasDerivAt_expPartial (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ i ∈ range (j+1), expTerm y i)
      (∑ i ∈ range j, expTerm x i) x := by
  induction j with
  | zero => simpa [expTerm] using hasDerivAt_const x (1 : ℝ)
  | succ j ih =>
      have h := ((hasDerivAt_id x).pow (j+1)).div_const (Nat.factorial (j+1) : ℝ)
      change HasDerivAt (fun y : ℝ => y^(j+1)/(Nat.factorial (j+1) : ℝ)) _ x at h
      have h' : HasDerivAt (fun y => expTerm y (j+1)) (expTerm x j) x := by
        unfold expTerm
        convert h using 1
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, id_eq,
          Nat.add_sub_cancel, mul_one]
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        have hf : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        field_simp
      have hh := ih.add h'
      change HasDerivAt (fun y =>
        (∑ i ∈ range (j+1), expTerm y i) + expTerm y (j+1)) _ x at hh
      simpa only [sum_range_succ _ (j+1), sum_range_succ _ j] using hh

private theorem hasDerivAt_tailProb (d : ℕ) (x : ℝ) :
    HasDerivAt (tailProb (d+1)) (exp (-x) * expTerm x d) x := by
  have hneg := ((hasDerivAt_id x).neg).exp
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hneg.mul (hasDerivAt_expPartial d x))
  change HasDerivAt (tailProb (d+1)) _ x at h
  convert h using 1
  simp only [Pi.neg_apply, id_eq, mul_neg, mul_one, zero_sub]
  rw [sum_range_succ]
  ring

theorem tailProb_monotoneOn_nonneg (d : ℕ) :
    MonotoneOn (tailProb (d+1)) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · have hdiff : Differentiable ℝ (tailProb (d+1)) :=
      fun x => (hasDerivAt_tailProb d x).differentiableAt
    exact hdiff.continuous.continuousOn
  · intro x _
    exact (hasDerivAt_tailProb d x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 ≤ x := (interior_subset hx : x ∈ Set.Ici 0)
    rw [(hasDerivAt_tailProb d x).deriv]
    exact mul_nonneg (exp_pos (-x)).le (expTerm_nonneg hx' d)

theorem meanEq_index_lt {d : ℕ} (hd : 5 ≤ d) {x : ℝ} (hx : meanEq d x) :
    (d : ℝ) + 1 < x := by
  obtain ⟨hxpos, hxmean⟩ := hx
  let F := exp x * tailProb (d+1) x
  have hsum := expTerm_sum_le_exp hxpos.le (d+3)
  rw [show d+3 = (d+1)+1+1 by omega, sum_range_succ _ ((d+1)+1), sum_range_succ _ (d+1)] at hsum
  have hF : expTerm x (d+1) + expTerm x (d+2) ≤ F := by
    dsimp [F]
    rw [tailProb_scaled]
    linarith
  have hterm := expTerm_pos hxpos (d+1)
  have hnext := expTerm_nonneg hxpos.le (d+2)
  have hFpos : 0 < F := by linarith
  have htail : 0 < tailProb (d+1) x :=
    pos_of_mul_pos_right hFpos (exp_pos x).le
  have hdiff : exp x * tailProb d x = F + expTerm x d := by
    dsimp [F]
    rw [tailProb_scaled, tailProb_scaled, sum_range_succ]
    ring
  have hmul := (div_eq_iff htail.ne').mp hxmean
  have hmean : (2*(d : ℝ)-x) * F = ((d : ℝ)+1) * expTerm x (d+1) := by
    have htimes := congrArg (fun y : ℝ => exp x * y) hmul
    change exp x * (x * tailProb d x) = exp x * (2*(d : ℝ) * tailProb (d+1) x) at htimes
    rw [mul_left_comm (exp x) x, hdiff, mul_left_comm (exp x) (2*(d : ℝ))] at htimes
    change x * (F + expTerm x d) = (2*(d : ℝ)) * F at htimes
    linarith [expTerm_succ x d]
  by_contra! hcontra
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hsimple := mul_le_mul_of_nonneg_left (show expTerm x (d+1) ≤ F by linarith)
      (show 0 ≤ 2*(d : ℝ)-x by linarith)
  have hxlow : (d : ℝ)-1 ≤ x := by
    by_contra! hlt
    have hstrict := mul_pos (show 0 < (d : ℝ)-1-x by linarith) hterm
    nlinarith
  have hnextrec := expTerm_succ x (d+1)
  simp only [Nat.cast_succ] at hnextrec
  have hcoef : ((d : ℝ)-1)^2 > 2*((d : ℝ)+2) := by
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ)-5 by linarith)
      (show 0 ≤ (d : ℝ)+1 by positivity)]
  have hnextlb : ((d : ℝ)-1)*expTerm x (d+2) > 2*expTerm x (d+1) := by
    apply lt_of_mul_lt_mul_right (a := (d : ℝ)+2) _ (by positivity)
    have h := mul_lt_mul_of_pos_right hcoef hterm
    have hdp : 0 ≤ (d : ℝ)-1 := by linarith
    have hr := mul_le_mul_of_nonneg_left hxlow
      (mul_nonneg hdp hterm.le)
    have hre : expTerm x (d+2) * ((d : ℝ)+2) = x * expTerm x (d+1) := by
      convert hnextrec using 1 <;> ring
    calc
      _ < ((d : ℝ)-1)^2 * expTerm x (d+1) := by
        simpa only [mul_assoc, mul_comm (expTerm x (d+1))] using h
      _ ≤ ((d : ℝ)-1)*expTerm x (d+1)*x := by
        simpa only [pow_two, mul_assoc, mul_comm (expTerm x (d+1))] using hr
      _ = _ := by linear_combination -((d : ℝ)-1) * hre
  have hbig := mul_le_mul_of_nonneg_left hF (show 0 ≤ (d : ℝ)-1 by linarith)
  have hbig' := mul_le_mul_of_nonneg_right (show (d : ℝ)-1 ≤ 2*(d : ℝ)-x by linarith)
    hFpos.le
  nlinarith

theorem meanEq_tailProb_ge_half {d : ℕ} (hd : 5 ≤ d) {x : ℝ} (hx : meanEq d x) :
    (1/2 : ℝ) ≤ tailProb (d+1) x := by
  have h := meanEq_index_lt hd hx
  exact (half_le_tailProb_at_index (d+1)).trans
    (tailProb_monotoneOn_nonneg d
      (show 0 ≤ ((d+1 : ℕ) : ℝ) by positivity)
      hx.1.le (by simpa using h.le))

import GrowthGap.FiniteCoefficients
import GrowthGap.NumericalBounds

open Real

private theorem psiBound_mono_eta {d : ℕ} {x a b u : ℝ} (hu : 0 ≤ u) (hab : a ≤ b) :
    psiBound d x a u ≤ psiBound d x b u := by
  unfold psiBound
  have found := mul_le_mul_of_nonneg_left hab hu
  linarith

private theorem dimension2 (x : ℝ) (hx : 0 < x) :
    upperRate 2 < log ((2*2/exp 1)^2 * (exp x * tailProb 3 x) / x^4) := by
  have hr1 : (138629/100000 : ℝ) ≤ log (4 : ℝ) ∧ log (4 : ℝ) ≤ (13863/10000 : ℝ) :=
    log_scaled_bounds (y := (2 : ℝ)) (1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (122453/100000 : ℝ) ≤ log (17013/5000 : ℝ) ∧ log (17013/5000 : ℝ) ≤ (61227/50000 : ℝ) :=
    log_scaled_bounds (y := (17013/10000 : ℝ)) (1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (63561/20000 : ℝ) ≤ log (24 : ℝ) ∧ log (24 : ℝ) ≤ (158903/50000 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (7167/4000 : ℝ) ≤ log (6 : ℝ) ∧ log (6 : ℝ) ≤ (22397/12500 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-10059/3125 : ℝ) ≤ log (1/25 : ℝ) ∧ log (1/25 : ℝ) ≤ (-321887/100000 : ℝ) :=
    log_scaled_bounds (y := (32/25 : ℝ)) (-5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-252573/100000 : ℝ) ≤ log (2/25 : ℝ) ∧ log (2/25 : ℝ) ≤ (-63143/25000 : ℝ) :=
    log_scaled_bounds (y := (32/25 : ℝ)) (-4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr7 : (-4083/100000 : ℝ) ≤ log (24/25 : ℝ) ∧ log (24/25 : ℝ) ≤ (-2041/50000 : ℝ) :=
    log_scaled_bounds (y := (48/25 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr8 : (-8339/100000 : ℝ) ≤ log (23/25 : ℝ) ∧ log (23/25 : ℝ) ≤ (-4169/50000 : ℝ) :=
    log_scaled_bounds (y := (46/25 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr9 : (109861/100000 : ℝ) ≤ log (3 : ℝ) ∧ log (3 : ℝ) ≤ (54931/50000 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr10 : (55961/100000 : ℝ) ≤ log (7/4 : ℝ) ∧ log (7/4 : ℝ) ≤ (27981/50000 : ℝ) :=
    log_scaled_bounds (y := (7/4 : ℝ)) (0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr11 : (-248491/100000 : ℝ) ≤ log (1/12 : ℝ) ∧ log (1/12 : ℝ) ≤ (-24849/10000 : ℝ) :=
    log_scaled_bounds (y := (4/3 : ℝ)) (-4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr12 : (-22397/12500 : ℝ) ≤ log (1/6 : ℝ) ∧ log (1/6 : ℝ) ≤ (-7167/4000 : ℝ) :=
    log_scaled_bounds (y := (4/3 : ℝ)) (-3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr13 : (-4351/50000 : ℝ) ≤ log (11/12 : ℝ) ∧ log (11/12 : ℝ) ≤ (-8701/100000 : ℝ) :=
    log_scaled_bounds (y := (11/6 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr14 : (-18233/100000 : ℝ) ≤ log (5/6 : ℝ) ∧ log (5/6 : ℝ) ≤ (-2279/12500 : ℝ) :=
    log_scaled_bounds (y := (5/3 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr15 : (55007/50000 : ℝ) ≤ log (751151/250000 : ℝ) ∧ log (751151/250000 : ℝ) ≤ (22003/20000 : ℝ) :=
    log_scaled_bounds (y := (751151/500000 : ℝ)) (1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 2 (1/25 : ℝ) ≤ (-1049/20000 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr7.1, hr8.1]
  have hgraph := finiteLogGraphLower (d := 2) (by decide) (by decide) hx
  have hn : boundNumerator 2 = 34026 := by decide
  rw [hn] at hgraph
  have hLower : (-1189/1000 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have he := log_exp_sub_one_sub_upper (by norm_num : 0 < (7/4 : ℝ)) exp_seven_quarters_le
  have hExp : log (exp (7/4 : ℝ) - 1 - (7/4 : ℝ)) ≤ (22003/20000 : ℝ) := by
    norm_num at he
    exact he.trans hr15.2
  simp only [upperRate, ite_true]
  apply max_lt
  · refine (psiBound_mono_eta (d := 2) (x := (7/4 : ℝ)) (u := (1/12 : ℝ))
      (by norm_num) hEta).trans_lt ?_
    norm_num [psiBound, entropyTerm, Nat.factorial]
    linarith [hExp, hr11.2, hr13.2, hr9.2,
      hr10.1, hr4.1]
  · refine (psiBound_mono_eta (d := 2) (x := (7/4 : ℝ)) (u := (1/6 : ℝ))
      (by norm_num) hEta).trans_lt ?_
    norm_num [psiBound, entropyTerm, Nat.factorial]
    linarith [hExp, hr12.2, hr14.2, hr9.2,
      hr10.1, hr4.1]

private theorem dimension3 (x : ℝ) (hx : 0 < x) :
    upperRate 3 < log ((2*3/exp 1)^3 * (exp x * tailProb 4 x) / x^6) := by
  have hr1 : (7167/4000 : ℝ) ≤ log (6 : ℝ) ∧ log (6 : ℝ) ≤ (22397/12500 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (40359/25000 : ℝ) ≤ log (50247/10000 : ℝ) ∧ log (50247/10000 : ℝ) ≤ (161437/100000 : ℝ) :=
    log_scaled_bounds (y := (50247/40000 : ℝ)) (2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (26317/4000 : ℝ) ≤ log (720 : ℝ) ∧ log (720 : ℝ) ≤ (328963/50000 : ℝ) :=
    log_scaled_bounds (y := (45/32 : ℝ)) (9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (63561/20000 : ℝ) ≤ log (24 : ℝ) ∧ log (24 : ℝ) ≤ (158903/50000 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-6081/3125 : ℝ) ≤ log (1/7 : ℝ) ∧ log (1/7 : ℝ) ≤ (-194591/100000 : ℝ) :=
    log_scaled_bounds (y := (8/7 : ℝ)) (-3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-125277/100000 : ℝ) ≤ log (2/7 : ℝ) ∧ log (2/7 : ℝ) ≤ (-31319/25000 : ℝ) :=
    log_scaled_bounds (y := (8/7 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr7 : (-1927/12500 : ℝ) ≤ log (6/7 : ℝ) ∧ log (6/7 : ℝ) ≤ (-3083/20000 : ℝ) :=
    log_scaled_bounds (y := (12/7 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr8 : (-2103/6250 : ℝ) ≤ log (5/7 : ℝ) ∧ log (5/7 : ℝ) ≤ (-33647/100000 : ℝ) :=
    log_scaled_bounds (y := (10/7 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr9 : (138629/100000 : ℝ) ≤ log (4 : ℝ) ∧ log (4 : ℝ) ≤ (13863/10000 : ℝ) :=
    log_scaled_bounds (y := (2 : ℝ)) (1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr10 : (91629/100000 : ℝ) ≤ log (5/2 : ℝ) ∧ log (5/2 : ℝ) ≤ (9163/10000 : ℝ) :=
    log_scaled_bounds (y := (5/4 : ℝ)) (1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr11 : (-22397/12500 : ℝ) ≤ log (1/6 : ℝ) ∧ log (1/6 : ℝ) ≤ (-7167/4000 : ℝ) :=
    log_scaled_bounds (y := (4/3 : ℝ)) (-3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr12 : (-54931/50000 : ℝ) ≤ log (1/3 : ℝ) ∧ log (1/3 : ℝ) ≤ (-109861/100000 : ℝ) :=
    log_scaled_bounds (y := (4/3 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr13 : (-18233/100000 : ℝ) ≤ log (5/6 : ℝ) ∧ log (5/6 : ℝ) ≤ (-2279/12500 : ℝ) :=
    log_scaled_bounds (y := (5/3 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr14 : (-40547/100000 : ℝ) ≤ log (2/3 : ℝ) ∧ log (2/3 : ℝ) ≤ (-20273/50000 : ℝ) :=
    log_scaled_bounds (y := (4/3 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr15 : (21613/10000 : ℝ) ≤ log (135664/15625 : ℝ) ∧ log (135664/15625 : ℝ) ≤ (216131/100000 : ℝ) :=
    log_scaled_bounds (y := (16958/15625 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 3 (1/7 : ℝ) ≤ (-8231/25000 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr7.1, hr8.1]
  have hgraph := finiteLogGraphLower (d := 3) (by decide) (by decide) hx
  have hn : boundNumerator 3 = 50247 := by decide
  rw [hn] at hgraph
  have hLower : (-2637/1000 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have he := log_exp_sub_one_sub_upper (by norm_num : 0 < (5/2 : ℝ)) exp_five_halves_le
  have hExp : log (exp (5/2 : ℝ) - 1 - (5/2 : ℝ)) ≤ (216131/100000 : ℝ) := by
    norm_num at he
    exact he.trans hr15.2
  simp only [upperRate, ite_true, show (3 : ℕ) ≠ 2 by decide, ite_false]
  apply max_lt
  · refine (psiBound_mono_eta (d := 3) (x := (5/2 : ℝ)) (u := (1/6 : ℝ))
      (by norm_num) hEta).trans_lt ?_
    norm_num [psiBound, entropyTerm, Nat.factorial]
    linarith [hExp, hr11.2, hr13.2, hr9.2,
      hr10.1, hr4.1]
  · refine (psiBound_mono_eta (d := 3) (x := (5/2 : ℝ)) (u := (1/3 : ℝ))
      (by norm_num) hEta).trans_lt ?_
    norm_num [psiBound, entropyTerm, Nat.factorial]
    linarith [hExp, hr12.2, hr14.2, hr9.2,
      hr10.1, hr4.1]

private theorem dimension4 (x : ℝ) (hx : 0 < x) :
    upperRate 4 < log ((2*4/exp 1)^4 * (exp x * tailProb 5 x) / x^8) := by
  have hr1 : (25993/12500 : ℝ) ≤ log (8 : ℝ) ∧ log (8 : ℝ) ≤ (41589/20000 : ℝ) :=
    log_scaled_bounds (y := (2 : ℝ)) (2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (92109/50000 : ℝ) ≤ log (63103/10000 : ℝ) ∧ log (63103/10000 : ℝ) ≤ (184219/100000 : ℝ) :=
    log_scaled_bounds (y := (63103/40000 : ℝ)) (2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (53023/5000 : ℝ) ≤ log (40320 : ℝ) ∧ log (40320 : ℝ) ≤ (1060461/100000 : ℝ) :=
    log_scaled_bounds (y := (315/256 : ℝ)) (15) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (478749/100000 : ℝ) ≤ log (120 : ℝ) ∧ log (120 : ℝ) ≤ (383/80 : ℝ) :=
    log_scaled_bounds (y := (15/8 : ℝ)) (6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-13863/10000 : ℝ) ≤ log (1/4 : ℝ) ∧ log (1/4 : ℝ) ≤ (-138629/100000 : ℝ) :=
    log_scaled_bounds (y := (1 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-13863/20000 : ℝ) ≤ log (1/2 : ℝ) ∧ log (1/2 : ℝ) ≤ (-34657/50000 : ℝ) :=
    log_scaled_bounds (y := (1 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr7 : (-28769/100000 : ℝ) ≤ log (3/4 : ℝ) ∧ log (3/4 : ℝ) ≤ (-899/3125 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 4 (1/4 : ℝ) ≤ (-2166/3125 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr7.1, hr6.1]
  have hgraph := finiteLogGraphLower (d := 4) (by decide) (by decide) hx
  have hn : boundNumerator 4 = 63103 := by decide
  rw [hn] at hgraph
  have hLower : (-4463/1000 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have hUpper : upperRate 4 = 1 - log (120 : ℝ) + etaBound 4 (1/4 : ℝ) := by
    norm_num [upperRate, Nat.factorial]
  rw [hUpper]
  linarith [hEta, hr4.1]

private theorem dimension5 (x : ℝ) (hx : 0 < x) :
    upperRate 5 < log ((2*5/exp 1)^5 * (exp x * tailProb 6 x) / x^10) := by
  have hr1 : (115129/50000 : ℝ) ≤ log (10 : ℝ) ∧ log (10 : ℝ) ≤ (230259/100000 : ℝ) :=
    log_scaled_bounds (y := (5/4 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (99939/50000 : ℝ) ≤ log (73801/10000 : ℝ) ∧ log (73801/10000 : ℝ) ≤ (199879/100000 : ℝ) :=
    log_scaled_bounds (y := (73801/40000 : ℝ)) (2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (1510441/100000 : ℝ) ≤ log (3628800 : ℝ) ∧ log (3628800 : ℝ) ≤ (755221/50000 : ℝ) :=
    log_scaled_bounds (y := (14175/8192 : ℝ)) (21) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (26317/4000 : ℝ) ≤ log (720 : ℝ) ∧ log (720 : ℝ) ≤ (328963/50000 : ℝ) :=
    log_scaled_bounds (y := (45/32 : ℝ)) (9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-60199/50000 : ℝ) ≤ log (3/10 : ℝ) ∧ log (3/10 : ℝ) ≤ (-120397/100000 : ℝ) :=
    log_scaled_bounds (y := (6/5 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-51083/100000 : ℝ) ≤ log (3/5 : ℝ) ∧ log (3/5 : ℝ) ≤ (-25541/50000 : ℝ) :=
    log_scaled_bounds (y := (6/5 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr7 : (-8917/25000 : ℝ) ≤ log (7/10 : ℝ) ∧ log (7/10 : ℝ) ≤ (-35667/100000 : ℝ) :=
    log_scaled_bounds (y := (7/5 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr8 : (-9163/10000 : ℝ) ≤ log (2/5 : ℝ) ∧ log (2/5 : ℝ) ≤ (-91629/100000 : ℝ) :=
    log_scaled_bounds (y := (8/5 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 5 (3/10 : ℝ) ≤ (-3851/3125 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr7.1, hr8.1]
  have hgraph := finiteLogGraphLower (d := 5) (by decide) (by decide) hx
  have hn : boundNumerator 5 = 73801 := by decide
  rw [hn] at hgraph
  have hLower : (-6703/1000 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have hUpper : upperRate 5 = 1 - log (720 : ℝ) + etaBound 5 (3/10 : ℝ) := by
    norm_num [upperRate, Nat.factorial]
  rw [hUpper]
  linarith [hEta, hr4.1]

private theorem dimension6 (x : ℝ) (hx : 0 < x) :
    upperRate 6 < log ((2*6/exp 1)^6 * (exp x * tailProb 7 x) / x^12) := by
  have hr1 : (24849/10000 : ℝ) ≤ log (12 : ℝ) ∧ log (12 : ℝ) ≤ (248491/100000 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (211633/100000 : ℝ) ≤ log (83007/10000 : ℝ) ∧ log (83007/10000 : ℝ) ≤ (105817/50000 : ℝ) :=
    log_scaled_bounds (y := (83007/80000 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (1998721/100000 : ℝ) ≤ log (479001600 : ℝ) ∧ log (479001600 : ℝ) ≤ (999361/50000 : ℝ) :=
    log_scaled_bounds (y := (467775/262144 : ℝ)) (28) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (213129/25000 : ℝ) ≤ log (5040 : ℝ) ∧ log (5040 : ℝ) ≤ (852517/100000 : ℝ) :=
    log_scaled_bounds (y := (315/256 : ℝ)) (12) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-54931/50000 : ℝ) ≤ log (1/3 : ℝ) ∧ log (1/3 : ℝ) ≤ (-109861/100000 : ℝ) :=
    log_scaled_bounds (y := (4/3 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-40547/100000 : ℝ) ≤ log (2/3 : ℝ) ∧ log (2/3 : ℝ) ≤ (-20273/50000 : ℝ) :=
    log_scaled_bounds (y := (4/3 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 6 (1/3 : ℝ) ≤ (-23217/12500 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr6.1, hr5.1]
  have hgraph := finiteLogGraphLower (d := 6) (by decide) (by decide) hx
  have hn : boundNumerator 6 = 83007 := by decide
  rw [hn] at hgraph
  have hLower : (-9173/1000 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have hUpper : upperRate 6 = 1 - log (5040 : ℝ) + etaBound 6 (1/3 : ℝ) := by
    norm_num [upperRate, Nat.factorial]
  rw [hUpper]
  linarith [hEta, hr4.1]

private theorem dimension7 (x : ℝ) (hx : 0 < x) :
    upperRate 7 < log ((2*7/exp 1)^7 * (exp x * tailProb 8 x) / x^14) := by
  have hr1 : (52781/20000 : ℝ) ≤ log (14 : ℝ) ∧ log (14 : ℝ) ≤ (131953/50000 : ℝ) :=
    log_scaled_bounds (y := (7/4 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (220971/100000 : ℝ) ≤ log (91131/10000 : ℝ) ∧ log (91131/10000 : ℝ) ≤ (55243/25000 : ℝ) :=
    log_scaled_bounds (y := (91131/80000 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (1259561/50000 : ℝ) ≤ log (87178291200 : ℝ) ∧ log (87178291200 : ℝ) ≤ (2519123/100000 : ℝ) :=
    log_scaled_bounds (y := (42567525/33554432 : ℝ)) (36) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (53023/5000 : ℝ) ≤ log (40320 : ℝ) ∧ log (40320 : ℝ) ≤ (1060461/100000 : ℝ) :=
    log_scaled_bounds (y := (315/256 : ℝ)) (15) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-51481/50000 : ℝ) ≤ log (5/14 : ℝ) ∧ log (5/14 : ℝ) ≤ (-102961/100000 : ℝ) :=
    log_scaled_bounds (y := (10/7 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-2103/6250 : ℝ) ≤ log (5/7 : ℝ) ∧ log (5/7 : ℝ) ≤ (-33647/100000 : ℝ) :=
    log_scaled_bounds (y := (10/7 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr7 : (-5523/12500 : ℝ) ≤ log (9/14 : ℝ) ∧ log (9/14 : ℝ) ≤ (-44183/100000 : ℝ) :=
    log_scaled_bounds (y := (9/7 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr8 : (-125277/100000 : ℝ) ≤ log (2/7 : ℝ) ∧ log (2/7 : ℝ) ≤ (-31319/25000 : ℝ) :=
    log_scaled_bounds (y := (8/7 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 7 (5/14 : ℝ) ≤ (-254151/100000 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr7.1, hr8.1]
  have hgraph := finiteLogGraphLower (d := 7) (by decide) (by decide) hx
  have hn : boundNumerator 7 = 91131 := by decide
  rw [hn] at hgraph
  have hLower : (-2957/250 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have hUpper : upperRate 7 = 1 - log (40320 : ℝ) + etaBound 7 (5/14 : ℝ) := by
    norm_num [upperRate, Nat.factorial]
  rw [hUpper]
  linarith [hEta, hr4.1]

private theorem dimension8 (x : ℝ) (hx : 0 < x) :
    upperRate 8 < log ((2*8/exp 1)^8 * (exp x * tailProb 9 x) / x^16) := by
  have hr1 : (138629/50000 : ℝ) ≤ log (16 : ℝ) ∧ log (16 : ℝ) ≤ (13863/5000 : ℝ) :=
    log_scaled_bounds (y := (2 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (228687/100000 : ℝ) ≤ log (98441/10000 : ℝ) ∧ log (98441/10000 : ℝ) ≤ (14293/6250 : ℝ) :=
    log_scaled_bounds (y := (98441/80000 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (1533593/50000 : ℝ) ≤ log (20922789888000 : ℝ) ∧ log (20922789888000 : ℝ) ≤ (3067187/100000 : ℝ) :=
    log_scaled_bounds (y := (638512875/536870912 : ℝ)) (44) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (640091/50000 : ℝ) ≤ log (362880 : ℝ) ∧ log (362880 : ℝ) ≤ (1280183/100000 : ℝ) :=
    log_scaled_bounds (y := (2835/2048 : ℝ)) (18) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-98083/100000 : ℝ) ≤ log (3/8 : ℝ) ∧ log (3/8 : ℝ) ≤ (-49041/50000 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-28769/100000 : ℝ) ≤ log (3/4 : ℝ) ∧ log (3/4 : ℝ) ≤ (-899/3125 : ℝ) :=
    log_scaled_bounds (y := (3/2 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr7 : (-47001/100000 : ℝ) ≤ log (5/8 : ℝ) ∧ log (5/8 : ℝ) ≤ (-47/100 : ℝ) :=
    log_scaled_bounds (y := (5/4 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr8 : (-13863/10000 : ℝ) ≤ log (1/4 : ℝ) ∧ log (1/4 : ℝ) ≤ (-138629/100000 : ℝ) :=
    log_scaled_bounds (y := (1 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 8 (3/8 : ℝ) ≤ (-158971/50000 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr7.1, hr8.1]
  have hgraph := finiteLogGraphLower (d := 8) (by decide) (by decide) hx
  have hn : boundNumerator 8 = 98441 := by decide
  rw [hn] at hgraph
  have hLower : (-14593/1000 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have hUpper : upperRate 8 = 1 - log (362880 : ℝ) + etaBound 8 (3/8 : ℝ) := by
    norm_num [upperRate, Nat.factorial]
  rw [hUpper]
  linarith [hEta, hr4.1]

private theorem dimension9 (x : ℝ) (hx : 0 < x) :
    upperRate 9 < log ((2*9/exp 1)^9 * (exp x * tailProb 10 x) / x^18) := by
  have hr1 : (289037/100000 : ℝ) ≤ log (18 : ℝ) ∧ log (18 : ℝ) ≤ (144519/50000 : ℝ) :=
    log_scaled_bounds (y := (9/8 : ℝ)) (4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (47051/20000 : ℝ) ≤ log (26281/2500 : ℝ) ∧ log (26281/2500 : ℝ) ≤ (29407/12500 : ℝ) :=
    log_scaled_bounds (y := (26281/20000 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (454943/12500 : ℝ) ≤ log (6402373705728000 : ℝ) ∧ log (6402373705728000 : ℝ) ≤ (727909/20000 : ℝ) :=
    log_scaled_bounds (y := (97692469875/68719476736 : ℝ)) (52) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (1510441/100000 : ℝ) ≤ log (3628800 : ℝ) ∧ log (3628800 : ℝ) ≤ (755221/50000 : ℝ) :=
    log_scaled_bounds (y := (14175/8192 : ℝ)) (21) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-94447/100000 : ℝ) ≤ log (7/18 : ℝ) ∧ log (7/18 : ℝ) ≤ (-47223/50000 : ℝ) :=
    log_scaled_bounds (y := (14/9 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-6283/25000 : ℝ) ≤ log (7/9 : ℝ) ∧ log (7/9 : ℝ) ≤ (-25131/100000 : ℝ) :=
    log_scaled_bounds (y := (14/9 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr7 : (-1539/3125 : ℝ) ≤ log (11/18 : ℝ) ∧ log (11/18 : ℝ) ≤ (-49247/100000 : ℝ) :=
    log_scaled_bounds (y := (11/9 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr8 : (-18801/12500 : ℝ) ≤ log (2/9 : ℝ) ∧ log (2/9 : ℝ) ≤ (-150407/100000 : ℝ) :=
    log_scaled_bounds (y := (16/9 : ℝ)) (-3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 9 (7/18 : ℝ) ≤ (-4779/1250 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr7.1, hr8.1]
  have hgraph := finiteLogGraphLower (d := 9) (by decide) (by decide) hx
  have hn : boundNumerator 9 = 105124 := by decide
  rw [hn] at hgraph
  have hLower : (-17479/1000 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have hUpper : upperRate 9 = 1 - log (3628800 : ℝ) + etaBound 9 (7/18 : ℝ) := by
    norm_num [upperRate, Nat.factorial]
  rw [hUpper]
  linarith [hEta, hr4.1]

private theorem dimension10 (x : ℝ) (hx : 0 < x) :
    upperRate 10 < log ((2*10/exp 1)^10 * (exp x * tailProb 11 x) / x^20) := by
  have hr1 : (299573/100000 : ℝ) ≤ log (20 : ℝ) ∧ log (20 : ℝ) ≤ (149787/50000 : ℝ) :=
    log_scaled_bounds (y := (5/4 : ℝ)) (4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr2 : (240971/100000 : ℝ) ≤ log (27827/2500 : ℝ) ∧ log (27827/2500 : ℝ) ≤ (60243/25000 : ℝ) :=
    log_scaled_bounds (y := (27827/20000 : ℝ)) (3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr3 : (4233561/100000 : ℝ) ≤ log (2432902008176640000 : ℝ) ∧ log (2432902008176640000 : ℝ) ≤ (2116781/50000 : ℝ) :=
    log_scaled_bounds (y := (9280784638125/8796093022208 : ℝ)) (61) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr4 : (175023/10000 : ℝ) ≤ log (39916800 : ℝ) ∧ log (39916800 : ℝ) ≤ (1750231/100000 : ℝ) :=
    log_scaled_bounds (y := (155925/131072 : ℝ)) (25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr5 : (-9163/10000 : ℝ) ≤ log (2/5 : ℝ) ∧ log (2/5 : ℝ) ≤ (-91629/100000 : ℝ) :=
    log_scaled_bounds (y := (8/5 : ℝ)) (-2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr6 : (-4463/20000 : ℝ) ≤ log (4/5 : ℝ) ∧ log (4/5 : ℝ) ≤ (-11157/50000 : ℝ) :=
    log_scaled_bounds (y := (8/5 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr7 : (-51083/100000 : ℝ) ≤ log (3/5 : ℝ) ∧ log (3/5 : ℝ) ≤ (-25541/50000 : ℝ) :=
    log_scaled_bounds (y := (6/5 : ℝ)) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hr8 : (-10059/6250 : ℝ) ≤ log (1/5 : ℝ) ∧ log (1/5 : ℝ) ≤ (-160943/100000 : ℝ) :=
    log_scaled_bounds (y := (8/5 : ℝ)) (-3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hEta : etaBound 10 (2/5 : ℝ) ≤ (-55951/12500 : ℝ) := by
    unfold etaBound
    apply max_le <;> norm_num [correction] <;>
      linarith [hr5.2, hr6.2, hr7.1, hr8.1]
  have hgraph := finiteLogGraphLower (d := 10) (by decide) (by decide) hx
  have hn : boundNumerator 10 = 111308 := by decide
  rw [hn] at hgraph
  have hLower : (-10237/500 : ℝ) ≤ _ := hgraph.trans' (by
    norm_num [Nat.factorial]
    linarith [hr1.1, hr2.1, hr3.2])
  apply lt_of_lt_of_le _ hLower
  have hUpper : upperRate 10 = 1 - log (39916800 : ℝ) + etaBound 10 (2/5 : ℝ) := by
    norm_num [upperRate, Nat.factorial]
  rw [hUpper]
  linarith [hEta, hr4.1]

theorem atomicGraphGrowthGapUpToTen {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 10) {x : ℝ}
    (hx : 0 < x) :
    upperRate d < log ((2*d/exp 1)^d * (exp x * tailProb (d+1) x) / x^(2*d)) := by
  interval_cases d
  · exact dimension2 x hx
  · exact dimension3 x hx
  · exact dimension4 x hx
  · exact dimension5 x hx
  · exact dimension6 x hx
  · exact dimension7 x hx
  · exact dimension8 x hx
  · exact dimension9 x hx
  · exact dimension10 x hx

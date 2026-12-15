import GrowthGap.BalancedTail

open Finset Real

private def pivotNumerator (d : ℕ) : ℕ :=
  ([268800,507147,732170,949612,1162201,1371478,1578403,1783614,1987556] : List ℕ)[d-2]?.getD 0

private def rawWeight (d i : ℕ) : ℕ :=
  if i < d+1 then 0 else
    Nat.factorial (2*d) * (pivotNumerator d)^i * 100000^(2*d) * 100000000 /
      (Nat.factorial i * 100000^i * (pivotNumerator d)^(2*d))

private def discreteSlope (d : ℕ) : ℤ :=
  ∑ i ∈ range 46, (rawWeight d i : ℤ) * ((i : ℤ) - (2*d : ℤ))

private def balancedWeight (d i : ℕ) : ℕ :=
  let drift := discreteSlope d
  if i = (if 0 ≤ drift then 2*d+1 else 2*d-1) then
    rawWeight d i - drift.natAbs
  else rawWeight d i

def boundNumerator (d : ℕ) : ℕ :=
  ([34026,50247,63103,73801,83007,91131,98441,105124,111308] : List ℕ)[d-2]?.getD 0

private theorem balancedWeight_le_raw (d i : ℕ) : balancedWeight d i ≤ rawWeight d i := by
  dsimp only [balancedWeight]
  split_ifs <;> first | exact Nat.sub_le _ _ | exact le_rfl

private theorem verified_weights (k : Fin 9) :
    0 < pivotNumerator (k.val+2) ∧
    0 < boundNumerator (k.val+2) ∧
    (∑ i ∈ range 46, (balancedWeight (k.val+2) i : ℤ) *
      ((i : ℤ) - (2*(k.val+2) : ℤ))) = 0 ∧
    boundNumerator (k.val+2) * 10000 ≤ ∑ i ∈ range 46, balancedWeight (k.val+2) i := by
  revert k
  decide +kernel

private theorem rawWeight_le {d : ℕ} (hp : 0 < pivotNumerator d) (i : ℕ) :
    (rawWeight d i : ℝ) / 100000000 ≤ (Nat.factorial (2*d) : ℝ) *
      (((pivotNumerator d : ℝ)/100000)^i / Nat.factorial i) /
        ((pivotNumerator d : ℝ)/100000)^(2*d) := by
  unfold rawWeight
  split
  · simp only [Nat.cast_zero, zero_div]
    positivity
  · let p := pivotNumerator d
    let den := Nat.factorial i * 100000^i * p^(2*d)
    let num := Nat.factorial (2*d) * p^i * 100000^(2*d) * 100000000
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
    have hden : 0 < (den : ℝ) := by dsimp [den]; positivity
    have h := Nat.div_mul_le_self num den
    have h' : ((num/den : ℕ) : ℝ) * (den : ℝ) ≤ (num : ℝ) := by exact_mod_cast h
    change ((num/den : ℕ) : ℝ) / 100000000 ≤ _
    have heq : (num : ℝ) / den / 100000000 =
        (Nat.factorial (2*d) : ℝ) *
          (((p : ℝ)/100000)^i / Nat.factorial i) / ((p : ℝ)/100000)^(2*d) := by
      dsimp only [num, den]
      push_cast
      simp only [div_pow]
      have hf : (Nat.factorial i : ℝ) ≠ 0 := by positivity
      field_simp
      <;> ring
    rw [← heq]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hden).mpr h') (by norm_num)

theorem finiteTailCertificate {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 10) {x : ℝ} (hx : 0 < x) :
    (boundNumerator d : ℝ) / 10000 ≤
      (Nat.factorial (2*d) : ℝ) * (exp x * tailProb (d+1) x) / x^(2*d) := by
  let k : Fin 9 := ⟨d-2, by omega⟩
  have hk : k.val + 2 = d := by dsimp [k]; omega
  have hv := verified_weights k
  rw [hk] at hv
  obtain ⟨hp, hb, hbal, hsum⟩ := hv
  have hkz : (k.val : ℤ) + 2 = d := by exact_mod_cast hk
  rw [hkz] at hbal
  let weight (i : ℕ) : ℝ := (balancedWeight d i : ℝ) / 100000000
  have hz : ∀ i < d+1, weight i = 0 := by
    intro i hi
    have h := balancedWeight_le_raw d i
    simp only [rawWeight, ite_eq_left hi] at h
    have hzero : balancedWeight d i = 0 := by omega
    simp [weight, hzero]
  have hw : ∀ i < 46, 0 ≤ weight i ∧ weight i ≤
      (Nat.factorial (2*d) : ℝ) * (((pivotNumerator d : ℝ)/100000)^i / Nat.factorial i) /
        ((pivotNumerator d : ℝ)/100000)^(2*d) := by
    intro i _
    refine ⟨by dsimp [weight]; positivity, ?_⟩
    have h : (balancedWeight d i : ℝ) ≤ (rawWeight d i : ℝ) := by
      exact_mod_cast balancedWeight_le_raw d i
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans (rawWeight_le hp i)
  have hcast : ∑ i ∈ range 46, (balancedWeight d i : ℝ) * ((i : ℝ) - (2*d : ℕ)) = 0 := by
    exact_mod_cast hbal
  have hbal' : ∑ i ∈ range 46, weight i * ((i : ℝ) - (2*d : ℕ)) = 0 := by
    unfold weight
    simp_rw [div_mul_eq_mul_div, ← sum_div, hcast, zero_div]
  have hsum' : (boundNumerator d : ℝ)*10000 ≤ ∑ i ∈ range 46, (balancedWeight d i : ℝ) := by
    exact_mod_cast hsum
  have htotal : (boundNumerator d : ℝ)/10000 ≤ ∑ i ∈ range 46, weight i := by
    unfold weight
    rw [← sum_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)).mpr
    convert hsum' using 1
    ring
  have hr : 0 < (pivotNumerator d : ℝ)/100000 := by positivity
  exact htotal.trans (balancedTailLowerBound (by omega) hr hx weight hz hw hbal')

theorem finiteLogGraphLower {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 10) {x : ℝ} (hx : 0 < x) :
    (d : ℝ)*(log (2*d)-1) + log ((boundNumerator d : ℝ)/10000) - log (Nat.factorial (2*d)) ≤
      log ((2*d/exp 1)^d * (exp x * tailProb (d+1) x) / x^(2*d)) := by
  let k : Fin 9 := ⟨d-2, by omega⟩
  have hk : k.val+2 = d := by dsimp [k]; omega
  have hv := (verified_weights k).2.1
  rw [hk] at hv
  exact logGraphRate_of_balancedTail (by omega) hx (by positivity) (finiteTailCertificate hd hd' hx)

import GrowthGap.LargeDimension
import GrowthGap.GraphRate
import GrowthGap.PoissonBounds

open Real

theorem atomicGraphGrowthGapFromEleven {d : ℕ} (hd : 11 ≤ d) {x : ℝ} (hx : meanEq d x) :
    upperRate d < log ((2*d/exp 1)^d * (exp x * tailProb (d+1) x) / x^(2*d)) := by
  have htail := meanEq_tailProb_ge_half (show 5 ≤ d by omega) hx
  exact (largeDimensionUpperRate hd).trans_lt
    ((largeDimensionRateComparison hd).trans_le
      (graphRateLowerBound (by omega) hx.1 htail))

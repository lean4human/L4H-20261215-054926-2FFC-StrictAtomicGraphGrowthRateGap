import Target
import GrowthGap.LargeCase
import GrowthGap.SmallCases

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd x hx
  by_cases h : 11 ≤ d
  · exact atomicGraphGrowthGapFromEleven h hx
  · exact atomicGraphGrowthGapUpToTen hd (by omega) hx.1

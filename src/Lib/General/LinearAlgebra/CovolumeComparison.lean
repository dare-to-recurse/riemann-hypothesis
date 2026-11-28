module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Scalar comparison of upper and lower covolume bounds -/

@[expose] public section

/-- Combining the upper covolume and index bounds with a lower bound against the same
main amount isolates the remainder. The sample dimension can be smaller than the
ambient dimension when the main amount is nonnegative. -/
theorem mul_remainder_le_of_covolume_index_comparison
    {targetDim sampleDim mainAmount remainder upperLoss lowerLoss indexPerDim : ℝ}
    (hdim : sampleDim ≤ targetDim) (hmain : 0 ≤ mainAmount)
    (hcomparison : targetDim * (mainAmount - lowerLoss) ≤
      sampleDim * (mainAmount - remainder + upperLoss) + 2 * (targetDim * indexPerDim)) :
    sampleDim * remainder ≤ sampleDim * upperLoss + targetDim * (lowerLoss + 2 * indexPerDim) := by
  have h := mul_le_mul_of_nonneg_right hdim hmain
  linarith only [hcomparison, h]

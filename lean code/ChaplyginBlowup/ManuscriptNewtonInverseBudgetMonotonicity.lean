import ChaplyginBlowup.ManuscriptInverseNorm
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! The original Chapter 3 low parameter can be retained in the solve.
Increasing it for the Newton time-layer estimate weakens only the numeric
growth bound on that same solution. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

theorem manuscriptInverseSpatialBound_mono_parameter
    {T P₀ P : ℝ} (hP₀ : 0 ≤ P₀) (hP : P₀ ≤ P) (dHigh b m : ℕ)
    (U V : List Space → Trace T EnergySpace) (src : List Space → TimeL2 T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hU : angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤
      P₀^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
        (angularFourierFactor*weightedInverseSourceSobolevNorm src m+
          manuscriptBackgroundSobolevNorm m V Γ E*(angularFourierFactor*weightedInverseSourceSobolevNorm src b))) :
    angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤
      P^(dHigh*(m+1)^2)*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^5)*
        (angularFourierFactor*weightedInverseSourceSobolevNorm src m+
          manuscriptBackgroundSobolevNorm m V Γ E*(angularFourierFactor*weightedInverseSourceSobolevNorm src b)) := by
  have hB : 0 ≤ manuscriptBackgroundSobolevNorm m V Γ E := by
    unfold manuscriptBackgroundSobolevNorm
    positivity [angularFourierFactor_pos]
  have hS (j : ℕ) : 0 ≤ weightedInverseSourceSobolevNorm src j := by
    unfold weightedInverseSourceSobolevNorm
    positivity
  have hTail : 0 ≤ angularFourierFactor*weightedInverseSourceSobolevNorm src m+
      manuscriptBackgroundSobolevNorm m V Γ E*(angularFourierFactor*weightedInverseSourceSobolevNorm src b) :=
    add_nonneg (mul_nonneg angularFourierFactor_pos.le (hS m))
      (mul_nonneg hB (mul_nonneg angularFourierFactor_pos.le (hS b)))
  exact hU.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP₀ hP _) (Real.exp_nonneg _)) hTail)

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.SymmetricSlabWeakExistence

/-! Transfer a weak energy equation between bound packages for the same
physical multiplier fields. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 8000000 in
/-- Only the actual principal and lower coefficients enter the weak equation.
The packages may use different valid operator bounds. -/
theorem IsWeakEvolution.of_same_coefficients
    {T : ℝ} {S S' : SymmetricSlabCoefficients T K}
    {W : Submodule ℝ L²} [CompleteSpace W] {x : L²} {F y : TimeL2 T L²}
    (h : S'.IsWeakEvolution W x F y)
    (hPr : ∀ t ∈ Icc 0 T, ∀ i, S'.principal t i = S.principal t i)
    (hLo : ∀ t ∈ Icc 0 T, S'.lower t = S.lower t) :
    S.IsWeakEvolution W x F y := by
  refine ⟨h.1,?_⟩
  intro φ φ' dφ hφ hφ' hφT hφW hφD hφDC
  obtain ⟨a,ha,hEq⟩ := h.2 φ φ' dφ hφ hφ' hφT hφW hφD hφDC
  refine ⟨a,?_,hEq⟩
  filter_upwards [ha,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht hs
  have hi := Ioc_subset_Icc_self hs
  have hP (i : Fin 3) : S'.principalOperator t i (dφ t i) = S.principalOperator t i (dφ t i) := by
    apply Lp.ext
    change (spatialCoefficientL2 (S'.principalMemLp t i) (dφ t i) : Space → K) =ᵐ[volume]
      spatialCoefficientL2 (S.principalMemLp t i) (dφ t i)
    filter_upwards [spatialCoefficientL2_ae (S'.principalMemLp t i) (dφ t i),
      spatialCoefficientL2_ae (S.principalMemLp t i) (dφ t i)] with z h₁ h₂
    rw [h₁,h₂,hPr t hi i]
  have hD (i : Fin 3) : S'.differentiatedPrincipal t hi i (φ t) =
      S.differentiatedPrincipal t hi i (φ t) := by
    let hA := memLp_spatialCoefficientDerivative (S'.principalSpatial t hi i)
      (S'.principalDerivativeNorm t hi i) (axis i)
    let hB := memLp_spatialCoefficientDerivative (S.principalSpatial t hi i)
      (S.principalDerivativeNorm t hi i) (axis i)
    apply Lp.ext
    change (spatialCoefficientL2 hA (φ t) : Space → K) =ᵐ[volume] spatialCoefficientL2 hB (φ t)
    filter_upwards [spatialCoefficientL2_ae hA (φ t),spatialCoefficientL2_ae hB (φ t)]
      with z h₁ h₂
    rw [h₁,h₂,hPr t hi i]
  rw [ht,onSobolevTest,dif_pos hi,onSobolevTest,dif_pos hi,hLo t hi]
  simp only [hP,hD]

end ChaplyginBlowup.SymmetricSlabCoefficients

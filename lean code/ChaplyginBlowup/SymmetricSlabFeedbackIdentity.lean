import ChaplyginBlowup.SymmetricSlabBoundedFeedback

/-! Identify the same weak trajectory when a fixed bounded feedback is
placed in the lower operator or in the actual right-hand side. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 6800000 in
theorem IsWeakEvolution.source_as_feedback {T : ℝ} (S : SymmetricSlabCoefficients T K)
    (W : Submodule ℝ L²) [CompleteSpace W]
    (R : ℝ → L² →L[ℝ] L²) (hR : ContinuousOn R (Icc 0 T))
    {M : ℝ} (hM : 0 ≤ M) (hRN : ∀ t ∈ Icc 0 T, ‖R t‖ ≤ M)
    {x : L²} {F y : TimeL2 T L²}
    (h : S.IsWeakEvolution W x (F+boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) y) y) :
    (S.withLowerFeedback R hR hM hRN).IsWeakEvolution W x F y := by
  let R' (t : ℝ) := -R t
  have hR' : ContinuousOn R' (Icc 0 T) := hR.neg
  have hRN' (t : ℝ) (ht : t ∈ Icc 0 T) : ‖R' t‖ ≤ M := by
    simpa only [R',ContinuousLinearMap.opNorm_neg] using hRN t ht
  let Q := boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) y
  let Q' := boundedL2Multiplier (memLp_top_of_timeContinuousOn hR') y
  let S' := S.withLowerFeedback R hR hM hRN
  let S'' := S'.withLowerFeedback R' hR' hM hRN'
  have hCancel : S''.IsWeakEvolution W x (F+Q) y := by
    refine ⟨h.1,?_⟩
    intro φ φ' dφ hφ hφ' hφT hφW hφD hφDC
    obtain ⟨a,ha,hEq⟩ := h.2 φ φ' dφ hφ hφ' hφT hφW hφD hφDC
    refine ⟨a,?_,hEq⟩
    filter_upwards [ha,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ha' ht
    have hI := Ioc_subset_Icc_self ht
    have hLower : S''.lower t = S.lower t := by
      change (S.lower t+R t)+(-R t) = S.lower t
      abel
    have hPrincipal (i : Fin 3) : S''.principalOperator t i = S.principalOperator t i := rfl
    have hDifferentiated (i : Fin 3) :
        S''.differentiatedPrincipal t hI i = S.differentiatedPrincipal t hI i := rfl
    rw [ha',onSobolevTest,dif_pos hI,onSobolevTest,dif_pos hI,hLower]
    simp only [hPrincipal,hDifferentiated]
  have hWeak := IsWeakEvolution.feedback_as_source S' W R' hR' hM hRN' hCancel
  have hSources : (F+Q)+Q' = F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add F Q,Lp.coeFn_add (F+Q) Q',boundedL2Multiplier_ae
      (memLp_top_of_timeContinuousOn hR) y,boundedL2Multiplier_ae
      (memLp_top_of_timeContinuousOn hR') y] with t h₁ h₂ h₃ h₄
    change (F+Q+Q') t = F t
    rw [show (F+Q+Q') t = (F+Q) t+Q' t from h₂,
      show (F+Q) t = F t+Q t from h₁,
      show Q t = R t (y t) from h₃,show Q' t = R' t (y t) from h₄]
    change (F t+R t (y t))+(-R t) (y t) = F t
    rw [ContinuousLinearMap.neg_apply]
    abel
  change S'.IsWeakEvolution W x ((F+Q)+Q') y at hWeak
  rwa [hSources] at hWeak

end ChaplyginBlowup.SymmetricSlabCoefficients

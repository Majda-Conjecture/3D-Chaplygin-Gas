import ChaplyginBlowup.SymmetricSlabContinuous

/-! A bounded spatial operator can be included in the lower-order part
of the acoustic evolution. The resulting equation has the same source
interpretation as adding the operator applied to the actual solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "L²" => HilbertSpatialL2 K
variable {T : ℝ}

def withLowerFeedback (S : SymmetricSlabCoefficients T K)
    (R : ℝ → L² →L[ℝ] L²) (hR : ContinuousOn R (Icc 0 T))
    {M : ℝ} (hM : 0 ≤ M) (hRN : ∀ t ∈ Icc 0 T, ‖R t‖ ≤ M) :
    SymmetricSlabCoefficients T K where
  lower := fun t => S.lower t+R t
  lowerContinuous := S.lowerContinuous.add hR
  lowerBound := S.lowerBound+M
  lowerBoundNonneg := add_nonneg S.lowerBoundNonneg hM
  lowerNorm t ht := (norm_add_le (S.lower t) (R t)).trans (add_le_add (S.lowerNorm t ht) (hRN t ht))
  __ := S

set_option maxHeartbeats 5200000 in
theorem IsWeakEvolution.feedback_as_source (S : SymmetricSlabCoefficients T K)
    (W : Submodule ℝ L²) [CompleteSpace W]
    (R : ℝ → L² →L[ℝ] L²) (hR : ContinuousOn R (Icc 0 T))
    {M : ℝ} (hM : 0 ≤ M) (hRN : ∀ t ∈ Icc 0 T, ‖R t‖ ≤ M)
    {x : L²} {F y : TimeL2 T L²}
    (h : (S.withLowerFeedback R hR hM hRN).IsWeakEvolution W x F y) :
    S.IsWeakEvolution W x (F + boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) y) y := by
  let S' := S.withLowerFeedback R hR hM hRN
  let Q := boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) y
  have hQ : (Q : ℝ → L²) =ᵐ[timeMeasure T] fun t => R t (y t) :=
    boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hR) y
  refine ⟨h.1,?_⟩
  intro φ φ' dφ hφ hφ' hφT hφW hD hDC
  obtain ⟨A,hA,hEq⟩ := h.2 φ φ' dφ hφ hφ' hφT hφW hD hDC
  let V (t : ℝ) := W.starProjection ((R t).adjoint (φ t))
  have hφC : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hVC : ContinuousOn V (Icc 0 T) :=
    W.starProjection.continuous.comp_continuousOn (continuousOn_adjoint_path hR hφC)
  let B := continuousTimeL2 hVC
  have hVal (t : ℝ) (ht : t ∈ Icc 0 T) :
      S'.onSobolevTest W t (φ t) (dφ t) = S.onSobolevTest W t (φ t) (dφ t)+V t := by
    simp only [onSobolevTest,dif_pos ht]
    let L := -(∑ i, (S.principalOperator t i (dφ t i) + S.differentiatedPrincipal t ht i (φ t)))
    change W.starProjection (L+(S.lower t+R t).adjoint (φ t)) =
      W.starProjection (L+(S.lower t).adjoint (φ t))+V t
    simp only [map_add,add_apply,V] <;> abel
  have hTest : ((A-B : TimeL2 T L²) : ℝ → L²) =ᵐ[timeMeasure T]
      fun t => S.onSobolevTest W t (φ t) (dφ t) := by
    filter_upwards [Lp.coeFn_sub A B,hA,continuousTimeL2_ae hVC,ae_restrict_mem measurableSet_Ioc]
      with t h₁ h₂ h₃ ht
    rw [h₁,Pi.sub_apply,h₂,h₃,hVal t (Ioc_subset_Icc_self ht),add_sub_cancel_right]
  have hCross : ⟪y,B⟫ = ⟪Q,continuousTimeL2 hφC⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [continuousTimeL2_ae hVC,continuousTimeL2_ae hφC,hQ,
      (mem_timeSubspace_iff W y).1 h.1] with t h₁ h₂ h₃ hy
    rw [show B t = V t from h₁,h₂,h₃]
    dsimp only [V]
    rw [← W.inner_starProjection_left_eq_right,W.starProjection_eq_self_iff.2 hy,
      adjoint_inner_right]
  refine ⟨A-B,hTest,?_⟩
  change ⟪y,continuousTimeL2 hφ'⟫ + ⟪y,A-B⟫ + ⟪F+Q,continuousTimeL2 hφC⟫ + ⟪x,φ 0⟫ = 0
  rw [inner_sub_right,inner_add_left,← hCross]
  exact (by
    change ⟪y,continuousTimeL2 hφ'⟫ + ⟪y,A⟫ + ⟪F,continuousTimeL2 hφC⟫ + ⟪x,φ 0⟫ = 0 at hEq
    linarith only [hEq])

end ChaplyginBlowup.SymmetricSlabCoefficients

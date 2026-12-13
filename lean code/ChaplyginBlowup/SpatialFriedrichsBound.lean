import ChaplyginBlowup.SpatialAverageWeakDerivative
import ChaplyginBlowup.SpatialKernelScale
import ChaplyginBlowup.SpatialWeakProduct

/-! The actual spatial Friedrichs error, with no derivative of the input field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology RealInnerProductSpace Distributions

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

omit [CompleteSpace K] in
private theorem spatialCoefficient_translation_error {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hs : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (d : Space) (u : L²) :
    ‖translateSpatialL2 d (spatialCoefficientL2 hA u) - spatialCoefficientL2 hA (translateSpatialL2 d u)‖ ≤
      (D * ‖d‖) * ‖u‖ := by
  let M := spatialCoefficientL2 hA
  let τ := translateSpatialL2 (E := K) d
  have h := spatialDifferenceCommutator_norm_le hA hs hD hb d 1 u
  change ‖spatialDifferenceCommutator d 1 M u‖ ≤ _ at h
  simp only [spatialDifferenceCommutator,spatialDifference,inv_one,one_smul,map_sub] at h
  change ‖(τ (M u) - M u) - (M (τ u) - M u)‖ ≤ _ at h
  have he : (τ (M u) - M u) - (M (τ u) - M u) = τ (M u) - M (τ u) := by abel
  rwa [he] at h

set_option maxHeartbeats 2400000 in
private theorem average_commutator_norm_le (k : Space → ℝ) (hk : Continuous k)
    (hK : HasCompactSupport k) (M : L² →L[ℝ] L²) {D : ℝ} (u : L²)
    (hTrans : ∀ d, ‖translateSpatialL2 d (M u) - M (translateSpatialL2 d u)‖ ≤ (D*‖d‖)*‖u‖) :
    let J := spatialTranslationAverage k hk hK
    ‖J (M u) - M (J u)‖ ≤ (∫ d, ‖k d‖ * ‖d‖) * (D * ‖u‖) := by
  intro J
  have hI (w : L²) : Integrable (fun d => k d • translateSpatialL2 d w) volume :=
    (hk.smul (continuous_translateSpatialL2 w)).integrable_of_hasCompactSupport hK.smul_right
  have hJ : J (M u) - M (J u) =
      ∫ d, k d • (translateSpatialL2 d (M u) - M (translateSpatialL2 d u)) := by
    simp only [J,spatialTranslationAverage_apply]
    rw [← M.integral_comp_comm (hI u),← integral_sub (hI (M u)) (M.integrable_comp (hI u))]
    apply integral_congr_ae
    filter_upwards with d
    rw [map_smul,smul_sub]
  have hBd : Integrable (fun d => ‖k d‖ * ‖d‖) volume :=
    (hk.norm.mul continuous_norm).integrable_of_hasCompactSupport hK.norm.mul_right
  rw [hJ,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hBd.mul_const _)
  filter_upwards with d
  rw [norm_smul]
  calc
    _ ≤ ‖k d‖ * ((D * ‖d‖) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (hTrans d) (norm_nonneg _)
    _ = _ := by ring

/-- Distributional `J(A ∂ₑu) - A ∂ₑ(Ju)` on all of L². -/
def spatialFriedrichsError (n : ℕ) (e : Space) (M Me : L² →L[ℝ] L²) : L² →L[ℝ] L² :=
  let D := spatialMollifierDerivative n e
  D.comp M - M.comp D - (spatialMollifier n).comp Me

private theorem spatialMollifierDerivative_commutator_bound (n : ℕ) (e : Space)
    (M : L² →L[ℝ] L²) {D : ℝ} (hD : 0 ≤ D) (u : L²)
    (hTrans : ∀ d, ‖translateSpatialL2 d (M u) - M (translateSpatialL2 d u)‖ ≤ (D*‖d‖)*‖u‖)
    {C : ℝ} (hMoment : (∫ x, ‖fderiv ℝ (spatialSmoothingKernel n) x e‖ * ‖x‖) ≤ C) :
    ‖spatialMollifierDerivative n e (M u) - M (spatialMollifierDerivative n e u)‖ ≤ (C*D)*‖u‖ := by
  let k : SpatialTest ℝ := -TestFunction.lineDerivCLM (k := ⊤) ℝ e (spatialSmoothingTest n)
  have hE : (∫ x, ‖k x‖ * ‖x‖) ≤ C := by
    refine le_trans ?_ hMoment
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with x
    have hκ := (spatialSmoothingKernel_smooth n).differentiable (by simp) x
    rw [show k x = -(TestFunction.lineDerivCLM (k := ⊤) ℝ e (spatialSmoothingTest n)) x by rfl,
      norm_neg,TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact congrArg (fun a : ℝ => ‖a‖ * ‖x‖) hκ.lineDeriv_eq_fderiv
  exact (average_commutator_norm_le k k.contDiff.continuous k.hasCompactSupport M u hTrans).trans
    ((mul_le_mul_of_nonneg_right hE (mul_nonneg hD (norm_nonneg _))).trans_eq (by ring))

set_option maxHeartbeats 4000000 in
private theorem spatialFriedrichsError_norm_le (n : ℕ) (e : Space) {C : ℝ}
    (hC₀ : 0 ≤ C) (hMoment : (∫ x, ‖fderiv ℝ (spatialSmoothingKernel n) x e‖ * ‖x‖) ≤ C)
    {A : Space → K →L[ℝ] K} (hA : MemLp A ∞ (volume : Measure Space)) (hCoeff : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hAD : ∀ x, ‖fderiv ℝ A x‖ ≤ D) :
    ‖spatialFriedrichsError n e (spatialCoefficientL2 hA)
      (spatialCoefficientL2 (memLp_spatialCoefficientDerivative hCoeff hAD e))‖ ≤ (C+‖e‖)*D := by
  let M : L² →L[ℝ] L² := spatialCoefficientL2 hA
  let U : L² →L[ℝ] L² := spatialCoefficientL2 (memLp_spatialCoefficientDerivative hCoeff hAD e)
  let J : L² →L[ℝ] L² := spatialMollifier n
  let Q : L² →L[ℝ] L² := spatialMollifierDerivative n e
  have hU : ‖U‖ ≤ D * ‖e‖ := by
    refine spatialCoefficientL2_norm_le
      (memLp_spatialCoefficientDerivative hCoeff hAD e) (mul_nonneg hD (norm_nonneg e)) ?_
    exact Eventually.of_forall fun x => ((fderiv ℝ A x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (hAD x) (norm_nonneg e))
  have hCom : ‖Q.comp M - M.comp Q‖ ≤ C * D := by
    apply opNorm_le_bound _ (mul_nonneg hC₀ hD)
    intro u
    simp only [sub_apply,comp_apply]
    exact spatialMollifierDerivative_commutator_bound n e M hD u
      (fun d => spatialCoefficient_translation_error hA hCoeff hD hAD d u) hMoment
  have hJ : ‖J‖ ≤ 1 := spatialMollifier_norm_le n
  have hJU : ‖J.comp U‖ ≤ D * ‖e‖ := calc
    _ ≤ ‖J‖ * ‖U‖ := J.opNorm_comp_le U
    _ ≤ 1 * ‖U‖ := mul_le_mul_of_nonneg_right hJ (norm_nonneg U)
    _ ≤ _ := by rwa [one_mul]
  change ‖Q.comp M - M.comp Q - J.comp U‖ ≤ _
  calc
    _ ≤ ‖Q.comp M - M.comp Q‖ + ‖J.comp U‖ :=
      norm_sub_le (Q.comp M - M.comp Q) (J.comp U)
    _ ≤ C * D + D * ‖e‖ := add_le_add hCom hJU
    _ = _ := by rw [add_mul,mul_comm D ‖e‖]

theorem exists_spatialFriedrichsError_bound (e : Space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Space → K →L[ℝ] K)
      (hA : MemLp A ∞ (volume : Measure Space)) (hCoeff : ContDiff ℝ 1 A)
      (D : ℝ) (_ : 0 ≤ D) (hAD : ∀ x, ‖fderiv ℝ A x‖ ≤ D) (n : ℕ),
      ‖spatialFriedrichsError n e (spatialCoefficientL2 hA)
        (spatialCoefficientL2 (memLp_spatialCoefficientDerivative hCoeff hAD e))‖ ≤ C * D := by
  obtain ⟨C,hC₀,hMoment⟩ := exists_spatialKernel_derivative_moment_bound e
  exact ⟨C + ‖e‖,add_nonneg hC₀ (norm_nonneg e),fun _ hA hCoeff _ hD hAD n =>
    spatialFriedrichsError_norm_le n e hC₀ (hMoment n) hA hCoeff hD hAD⟩


end ChaplyginBlowup

import ChaplyginBlowup.AcousticTemperedBessel

/-! The second derivative of the physical Bessel operator is bounded
on L². This is the flux term in the regularized time graph. -/

noncomputable section

open MeasureTheory Filter FourierTransform TemperedDistribution ContinuousLinearMap
open scoped SchwartzMap LineDeriv FourierTransform ENNReal

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)

private def omega (ξ : Space) : Space := (2*Real.pi) • ξ

private def hessianSymbol (i j : Fin 3) (ξ : Space) : ℝ :=
  -(omega ξ i*omega ξ j)/(1+‖omega ξ‖^2)

private def hessianFrequency (i : Fin 3) (ξ : Space) : ℂ :=
  (inner ℝ ξ (axis i) : ℂ)

private theorem hessianFrequency_temperate (i : Fin 3) : (hessianFrequency i).HasTemperateGrowth := by
  unfold hessianFrequency
  fun_prop

private def inverseSymbol (ξ : Space) : ℂ :=
  Complex.ofReal ((1+‖omega ξ‖^2)⁻¹)

private theorem inverseSymbol_temperate : inverseSymbol.HasTemperateGrowth :=
  physicalInverseSymbol_temperate

private def derivativeFactor : ℂ := 2*Real.pi*Complex.I

private theorem hessianSymbol_eq_product (i j : Fin 3) :
    (derivativeFactor*derivativeFactor) •
      (hessianFrequency j*inverseSymbol*hessianFrequency i) =
      fun ξ => (hessianSymbol i j ξ : ℂ) := by
  have hFactor : derivativeFactor*derivativeFactor = -(2*Real.pi:ℂ)^2 := by
    calc
      _ = (2*Real.pi:ℂ)^2*(Complex.I*Complex.I) := by dsimp only [derivativeFactor]; ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  funext ξ
  simp only [hessianSymbol,omega,inverseSymbol,hessianFrequency,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    PiLp.smul_apply,Newtonian.inner_axis,hFactor,div_eq_mul_inv]
  push_cast
  ring

private theorem hessianSymbol_temperate (i j : Fin 3) :
    (fun ξ : Space => (hessianSymbol i j ξ : ℂ)).HasTemperateGrowth := by
  rw [← hessianSymbol_eq_product]
  exact (Function.HasTemperateGrowth.const _).smul
    (((hessianFrequency_temperate j).mul inverseSymbol_temperate).mul (hessianFrequency_temperate i))

private theorem hessianSymbol_bound (i j : Fin 3) (ξ : Space) : |hessianSymbol i j ξ| ≤ 1 := by
  have hd : 0 < 1+‖omega ξ‖^2 := by positivity
  rw [hessianSymbol,abs_div,abs_neg,abs_mul,abs_of_pos hd,div_le_one hd]
  have h (k : Fin 3) : |omega ξ k| ≤ ‖omega ξ‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (omega ξ) k
  calc
    _ ≤ ‖omega ξ‖*‖omega ξ‖ := mul_le_mul (h i) (h j) (abs_nonneg _) (norm_nonneg _)
    _ ≤ _ := by nlinarith only [sq_nonneg ‖omega ξ‖]

private def hessianCoeff (i j : Fin 3) (ξ : Space) : ℂ →L[ℝ] ℂ :=
  hessianSymbol i j ξ • ContinuousLinearMap.id ℝ ℂ

private theorem hessianCoeff_bound (i j : Fin 3) (ξ : Space) : ‖hessianCoeff i j ξ‖ ≤ 1 := by
  rw [hessianCoeff,norm_smul,Real.norm_eq_abs,norm_id,mul_one]
  exact hessianSymbol_bound i j ξ

private theorem hessianCoeff_memLp (i j : Fin 3) : MemLp (hessianCoeff i j) ∞ (volume : Measure Space) := by
  have hω : Continuous omega :=
    (((2*Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space)).continuous
  have hCoord (k : Fin 3) : Continuous (fun ξ => omega ξ k) :=
    (EuclideanSpace.proj k).continuous.comp hω
  have hC : Continuous (hessianSymbol i j) :=
    ((hCoord i).mul (hCoord j)).neg.div (continuous_const.add (hω.norm.pow 2))
      (fun ξ => (show 0 < 1+‖omega ξ‖^2 by positivity).ne')
  have hCoeff : Continuous (hessianCoeff i j) := hC.smul continuous_const
  exact memLp_top_of_bound hCoeff.aestronglyMeasurable 1 (Eventually.of_forall (hessianCoeff_bound i j))

def besselHessianL2 (i j : Fin 3) : SpatialL2 →L[ℝ] SpatialL2 :=
  ((fourierInvCLM ℂ SpatialL2).restrictScalars ℝ).comp
    ((spatialCoefficientL2 (hessianCoeff_memLp i j)).comp ((fourierCLM ℂ SpatialL2).restrictScalars ℝ))

theorem norm_besselHessianL2_le (i j : Fin 3) : ‖besselHessianL2 i j‖ ≤ 1 := by
  let A := spatialCoefficientL2 (hessianCoeff_memLp i j)
  have hA : ‖A‖ ≤ 1 := spatialCoefficientL2_norm_le (hessianCoeff_memLp i j) zero_le_one
    (Eventually.of_forall (hessianCoeff_bound i j))
  refine opNorm_le_bound _ zero_le_one fun f => ?_
  have hf : 𝓕 (besselHessianL2 i j f) = A (𝓕 f) := fourier_fourierInv_eq _
  rw [← Lp.norm_fourier_eq (besselHessianL2 i j f),hf]
  simpa only [Lp.norm_fourier_eq] using A.le_of_opNorm_le hA (𝓕 f)

set_option maxHeartbeats 12500000 in
theorem physicalBesselHessianDist_of_L2 (i j : Fin 3) (f : SpatialL2) :
    ∂_{axis i} (physicalBesselDist (∂_{axis j} (f : Dist))) =
      ((besselHessianL2 i j f : SpatialL2) : Dist) := by
  let a (ξ : Space) : ℂ := hessianSymbol i j ξ
  have ha : a.HasTemperateGrowth := hessianSymbol_temperate i j
  have hMem : MemLp a ∞ (volume : Measure Space) := by
    apply memLp_top_of_bound ha.1.continuous.aestronglyMeasurable 1
    filter_upwards with ξ
    simpa only [a,Complex.norm_real,Real.norm_eq_abs] using hessianSymbol_bound i j ξ
  let A := hMem.toLp a
  have hF : 𝓕 (besselHessianL2 i j f) =
      spatialCoefficientL2 (hessianCoeff_memLp i j) (𝓕 f) :=
    fourier_fourierInv_eq _
  have hL : 𝓕 (besselHessianL2 i j f) = (A • 𝓕 f : SpatialL2) := by
    rw [hF]
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae (hessianCoeff_memLp i j) (𝓕 f),hMem.coeFn_toLp,
      Lp.coeFn_lpSMul (r := 2) A (𝓕 f)] with ξ h₁ h₂ h₃
    rw [h₁,h₃]
    change hessianSymbol i j ξ • (𝓕 f) ξ = A ξ • (𝓕 f) ξ
    rw [show A ξ = a ξ from h₂,← Complex.coe_smul] <;> rfl
  let g := hessianFrequency
  let d := inverseSymbol
  let K := derivativeFactor
  have hg (k : Fin 3) : (g k).HasTemperateGrowth := hessianFrequency_temperate k
  have hd : d.HasTemperateGrowth := inverseSymbol_temperate
  have hOp : ∂_{axis i} (physicalBesselDist (∂_{axis j} (f : Dist))) =
      TemperedDistribution.fourierMultiplierCLM ℂ a (f : Dist) := by
    rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
      TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,physicalBesselDist]
    change K • TemperedDistribution.fourierMultiplierCLM ℂ (g i)
      (TemperedDistribution.fourierMultiplierCLM ℂ d
        (K • TemperedDistribution.fourierMultiplierCLM ℂ (g j) (f : Dist))) = _
    rw [map_smul,map_smul,smul_smul,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (hg j) hd,
      fourierMultiplierCLM_fourierMultiplierCLM_apply ((hg j).mul hd) (hg i)]
    have hMap : TemperedDistribution.fourierMultiplierCLM ℂ ((K*K) • (g j*d*g i)) =
        (K*K) • TemperedDistribution.fourierMultiplierCLM ℂ (g j*d*g i) :=
      fourierMultiplierCLM_smul (((hg j).mul hd).mul (hg i)) (K*K)
    have hApply := congrArg (fun L : Dist →L[ℂ] Dist => L (f : Dist)) hMap
    exact hApply.symm.trans
      (congrArg (fun b : Space → ℂ => TemperedDistribution.fourierMultiplierCLM ℂ b (f : Dist))
        (hessianSymbol_eq_product i j))
  have he : 𝓕 (∂_{axis i} (physicalBesselDist (∂_{axis j} (f : Dist)))) =
      𝓕 (((besselHessianL2 i j f : SpatialL2) : Dist)) := by
    simp only [hOp,fourierMultiplierCLM_apply,fourier_fourierInv_eq,Lp.fourier_toTemperedDistribution_eq]
    rw [hL,Lp.toTemperedDistribution_smul_eq ha hMem]
  simpa only [fourierInv_fourier_eq] using congrArg (𝓕⁻ : Dist → Dist) he

end ChaplyginBlowup.Sobolev

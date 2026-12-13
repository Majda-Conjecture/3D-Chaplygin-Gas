import ChaplyginBlowup.AcousticBesselGain
import ChaplyginBlowup.NewtonianPoisson
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The manuscript's physical elliptic inverse acts on distributions,
so the same identity applies when the acoustic forcing contains derivatives. -/

noncomputable section

open ContinuousLinearMap FourierTransform MeasureTheory Filter TemperedDistribution
open scoped SchwartzMap FourierTransform Laplacian ENNReal LineDeriv

namespace ChaplyginBlowup.Sobolev

local notation "𝒟" => 𝓢'(Space,ℂ)

private def physicalBesselDenominator (ξ : Space) : ℝ := 1+‖(2*Real.pi) • ξ‖^2

private def physicalInverseSymbol (ξ : Space) : ℂ :=
  Complex.ofReal ((physicalBesselDenominator ξ)⁻¹)

private theorem physicalBesselDenominator_pos (ξ : Space) :
    0 < physicalBesselDenominator ξ := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

theorem complexifiedReal_hasTemperateGrowth {f : Space → ℝ} (hf : f.HasTemperateGrowth) :
    (fun ξ => Complex.ofReal (f ξ)).HasTemperateGrowth := by
  let J : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  have he : (fun ξ => Complex.ofReal (f ξ)) = (J : ℝ → ℂ) ∘ f := by
    funext ξ
    exact (Complex.ofRealCLM_apply (f ξ)).symm
  rw [he]
  exact J.hasTemperateGrowth.comp hf

theorem physicalInverseSymbol_temperate : physicalInverseSymbol.HasTemperateGrowth := by
  let L := (2*Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (-1)).comp L.hasTemperateGrowth
  have hb : (fun ξ => (physicalBesselDenominator ξ)⁻¹).HasTemperateGrowth := by
    simpa only [physicalBesselDenominator,Function.comp_def,L,smul_apply,id_apply,Real.rpow_neg_one] using h
  exact complexifiedReal_hasTemperateGrowth hb

private theorem physicalEllipticSymbol_temperate :
    (fun ξ => (physicalBesselDenominator ξ : ℂ)).HasTemperateGrowth := by
  let L := (2*Real.pi : ℝ) • ContinuousLinearMap.id ℝ Space
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space 1).comp L.hasTemperateGrowth
  simpa only [physicalBesselDenominator,Function.comp_def,L,smul_apply,id_apply,Real.rpow_one] using
    Function.HasTemperateGrowth.comp Function.Complex.hasTemperateGrowth_ofReal h

def physicalBesselDist : 𝒟 →L[ℂ] 𝒟 :=
  TemperedDistribution.fourierMultiplierCLM ℂ physicalInverseSymbol

private theorem fourierMultiplier_sub {g h : Space → ℂ}
    (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth) (u : 𝒟) :
    TemperedDistribution.fourierMultiplierCLM ℂ (g-h) u =
      TemperedDistribution.fourierMultiplierCLM ℂ g u-
        TemperedDistribution.fourierMultiplierCLM ℂ h u := by
  simp only [TemperedDistribution.fourierMultiplierCLM_apply,TemperedDistribution.smulLeftCLM_sub hg hh,
    sub_apply]
  simp [sub_eq_add_neg]

set_option maxHeartbeats 7400000 in
private theorem physicalElliptic_as_multiplier (u : 𝒟) :
    u-Δ u = TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ => (physicalBesselDenominator ξ : ℂ)) u := by
  let g (ξ : Space) : ℂ := (‖ξ‖^2 : ℝ)
  let c : ℂ := (-((2*Real.pi)^2) : ℝ)
  have hg : g.HasTemperateGrowth := by dsimp only [g]; fun_prop
  have hc : (c • g).HasTemperateGrowth := (Function.HasTemperateGrowth.const c).smul hg
  have hEq : (fun ξ => (physicalBesselDenominator ξ : ℂ)) =
      (fun _ => (1:ℂ)) - c • g := by
    funext ξ
    simp only [physicalBesselDenominator,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,g,c]
    push_cast
    ring
  rw [hEq,fourierMultiplier_sub (Function.HasTemperateGrowth.const _) hc,
    TemperedDistribution.fourierMultiplierCLM_const,TemperedDistribution.fourierMultiplierCLM_smul hg]
  simp only [smul_apply,one_smul,id_apply]
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,← Complex.coe_smul (-(2*Real.pi)^2)] <;> rfl

private theorem physicalSymbols_mul :
    (fun ξ => (physicalBesselDenominator ξ : ℂ))*physicalInverseSymbol = fun _ => 1 := by
  funext ξ
  change (physicalBesselDenominator ξ : ℂ)*((physicalBesselDenominator ξ)⁻¹ : ℝ) = 1
  rw [← Complex.ofReal_mul,mul_inv_cancel₀ (physicalBesselDenominator_pos ξ).ne',
    Complex.ofReal_one]

theorem physicalBesselDist_elliptic (u : 𝒟) : physicalBesselDist (u-Δ u) = u := by
  rw [physicalElliptic_as_multiplier,physicalBesselDist,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      physicalEllipticSymbol_temperate physicalInverseSymbol_temperate,
    physicalSymbols_mul,TemperedDistribution.fourierMultiplierCLM_const]
  simp

theorem physicalElliptic_besselDist (u : 𝒟) : physicalBesselDist u-Δ (physicalBesselDist u) = u := by
  rw [physicalElliptic_as_multiplier,physicalBesselDist,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      physicalInverseSymbol_temperate physicalEllipticSymbol_temperate,
    mul_comm physicalInverseSymbol,physicalSymbols_mul,TemperedDistribution.fourierMultiplierCLM_const]
  simp

theorem physicalBesselDist_commutator (A : 𝒟 →L[ℂ] 𝒟) (u : 𝒟) :
    A (physicalBesselDist u)-physicalBesselDist (A u) =
      physicalBesselDist (A (Δ (physicalBesselDist u))-Δ (A (physicalBesselDist u))) := by
  let z := physicalBesselDist u
  have hz : A z-A (Δ z) = A u := by
    rw [← map_sub,physicalElliptic_besselDist]
  calc
    _ = physicalBesselDist ((A z-Δ (A z))-A u) := by
      rw [map_sub,physicalBesselDist_elliptic]
    _ = _ := by
      rw [← hz]
      congr 1
      abel

private def physicalRegularizingRatio (ξ : Space) : ℂ :=
  ((1+‖ξ‖^2 : ℝ) : ℂ)*physicalInverseSymbol ξ

private theorem physicalRegularizingRatio_temperate : physicalRegularizingRatio.HasTemperateGrowth := by
  have h := Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (1:ℝ)
  have h₁ : (fun ξ : Space => ((1+‖ξ‖^2 : ℝ) : ℂ)).HasTemperateGrowth := by
    simpa only [Function.comp_def,Real.rpow_one] using
      Function.Complex.hasTemperateGrowth_ofReal.comp h
  exact h₁.mul physicalInverseSymbol_temperate

private theorem physicalRegularizingRatio_norm_le (ξ : Space) :
    ‖physicalRegularizingRatio ξ‖ ≤ 1 := by
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.one_le_pi_div_two]
  have hNorm : ‖ξ‖ ≤ ‖(2*Real.pi) • ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact le_mul_of_one_le_left (norm_nonneg _) hπ
  have hDen : 1+‖ξ‖^2 ≤ physicalBesselDenominator ξ :=
    add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
  rw [physicalRegularizingRatio,physicalInverseSymbol,← Complex.ofReal_mul,Complex.norm_real,
    Real.norm_eq_abs,← div_eq_mul_inv,
    abs_of_nonneg (div_nonneg (by positivity) (physicalBesselDenominator_pos ξ).le)]
  exact (div_le_one (physicalBesselDenominator_pos ξ)).2 hDen

/-- The actual inverse of (1-\Delta) gains two Sobolev orders even
for distributional sources. The Fourier normalization is handled
by a scalar multiplier bounded by one. -/
theorem physicalBesselDist_memSobolev {s : ℝ} {f : 𝒟} (hf : MemSobolev s 2 f) :
    MemSobolev (s+2) 2 (physicalBesselDist f) := by
  let M := TemperedDistribution.fourierMultiplierCLM ℂ physicalRegularizingRatio
  have hM : MemSobolev s 2 (M f) :=
    hf.fourierMultiplierCLM_of_bounded physicalRegularizingRatio_temperate
      ⟨1,physicalRegularizingRatio_norm_le⟩
  have hEq : physicalBesselDist f = besselPotential Space ℂ (-2) (M f) := by
    unfold physicalBesselDist besselPotential M
    rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      physicalRegularizingRatio_temperate (by fun_prop)]
    apply congrArg (fun m : Space → ℂ => TemperedDistribution.fourierMultiplierCLM ℂ m f)
    funext ξ
    let r : ℝ := 1+‖ξ‖^2
    have hr : 0 < r := by dsimp only [r]; positivity
    change physicalInverseSymbol ξ = ((r : ℂ)*physicalInverseSymbol ξ) *
      ((r^((-2:ℝ)/2):ℝ):ℂ)
    rw [show (-2:ℝ)/2 = -1 by norm_num,Real.rpow_neg_one,mul_right_comm,
      ← Complex.ofReal_mul,mul_inv_cancel₀ hr.ne',Complex.ofReal_one,one_mul]
  rw [hEq,memSobolev_besselPotential_iff,show (-2:ℝ)+(s+2) = s by ring]
  exact hM

theorem physicalBesselDist_lineDeriv_memSobolev {s : ℝ} {f : 𝒟}
    (hf : MemSobolev s 2 f) (d : Space) :
    MemSobolev (s+1) 2 (∂_{d} (physicalBesselDist f)) := by
  rw [show s+1 = s+2-1 by ring]
  exact (physicalBesselDist_memSobolev hf).lineDerivOp

/-- The divergence is taken on the actual weak components. Applying the
physical elliptic inverse gains one order relative to those components. -/
theorem physicalBesselDist_divergence_memSobolev {s : ℝ} {q : Fin 3 → 𝒟}
    (h : ∀ i, MemSobolev s 2 (q i)) :
    MemSobolev (s+1) 2 (physicalBesselDist (∑ i : Fin 3, ∂_{axis i} (q i))) := by
  have hDiv (I : Finset (Fin 3)) :
      MemSobolev (s-1) 2 (∑ i ∈ I, ∂_{axis i} (q i)) := by
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi hI =>
      rw [Finset.sum_insert hi]
      exact ((h i).lineDerivOp (m := axis i)).add hI
  rw [show s+1 = (s-1)+2 by ring]
  exact physicalBesselDist_memSobolev (hDiv Finset.univ)

set_option maxHeartbeats 8700000 in
theorem physicalBesselDist_of_L2 (f : SpatialL2) :
    physicalBesselDist (f : 𝒟) = ((besselL2 f : SpatialL2) : 𝒟) := by
  have hD (ξ : Space) : weight 2 ξ = physicalBesselDenominator ξ := by
    rw [weight,show (2:ℝ)/2 = 1 by norm_num,Real.rpow_one] <;> rfl
  have hW₀ : IsWeightedTransform 0 f (𝓕 f) := by
    filter_upwards with ξ
    simp [weight]
  have hW : IsWeightedTransform 2 (besselL2 f) (𝓕 f) := by
    simpa only [zero_add] using besselL2_gain hW₀
  have hMem : MemLp physicalInverseSymbol ∞ (volume : Measure Space) := by
    apply memLp_top_of_bound physicalInverseSymbol_temperate.1.continuous.aestronglyMeasurable 1
    filter_upwards with ξ
    rw [physicalInverseSymbol,Complex.norm_real,Real.norm_of_nonneg
      (inv_nonneg.mpr (physicalBesselDenominator_pos ξ).le)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  let a := hMem.toLp physicalInverseSymbol
  have hFourier : 𝓕 (besselL2 f) = (a • (𝓕 f) : SpatialL2) := by
    apply Lp.ext
    filter_upwards [hW,hMem.coeFn_toLp,Lp.coeFn_lpSMul (r := 2) a (𝓕 f)] with ξ h₁ h₂ h₃
    rw [h₃]
    change (𝓕 (besselL2 f) : SpatialL2) ξ = a ξ • (𝓕 f : SpatialL2) ξ
    change a ξ = physicalInverseSymbol ξ at h₂
    rw [h₂,h₁,hD,physicalInverseSymbol,← Complex.coe_smul (physicalBesselDenominator ξ),
      smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ (physicalBesselDenominator_pos ξ).ne',
      Complex.ofReal_one,one_smul]
  have h : 𝓕 (physicalBesselDist (f : 𝒟)) = 𝓕 (((besselL2 f : SpatialL2) : 𝒟)) := by
    simp only [physicalBesselDist,TemperedDistribution.fourierMultiplierCLM_apply,
      fourier_fourierInv_eq,Lp.fourier_toTemperedDistribution_eq]
    rw [hFourier,Lp.toTemperedDistribution_smul_eq physicalInverseSymbol_temperate hMem]
  simpa only [fourierInv_fourier_eq] using congrArg (𝓕⁻ : 𝒟 → 𝒟) h

set_option maxHeartbeats 8500000 in
theorem physicalBesselGradientDist_of_L2 (i : Fin 3) (f : SpatialL2) :
    ∂_{axis i} (physicalBesselDist (f : 𝒟)) = ((besselGradientL2 i f : SpatialL2) : 𝒟) := by
  let ℓ (ξ : Space) : ℂ := (inner ℝ ξ (axis i) : ℂ)
  let k : ℂ := 2*Real.pi*Complex.I
  let a : Space → ℂ := k • (physicalInverseSymbol*ℓ)
  have hℓ : ℓ.HasTemperateGrowth := by dsimp [ℓ]; fun_prop
  have ha : a.HasTemperateGrowth := (Function.HasTemperateGrowth.const k).smul
    (physicalInverseSymbol_temperate.mul hℓ)
  have haForm (ξ : Space) : a ξ =
      (((((2*Real.pi) • ξ) i / physicalBesselDenominator ξ : ℝ) : ℂ))*Complex.I := by
    simp only [a,k,ℓ,physicalInverseSymbol,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Newtonian.inner_axis,
      PiLp.smul_apply,div_eq_mul_inv]
    push_cast
    ring
  obtain ⟨A,hA,hF,hEval⟩ :
      ∃ (A : Space → ℂ →L[ℝ] ℂ) (hA : MemLp A ∞ (volume : Measure Space)),
        𝓕 (besselGradientL2 i f) = spatialCoefficientL2 hA (𝓕 f) ∧
        ∀ ξ w, A ξ w = ((((2*Real.pi) • ξ) i / physicalBesselDenominator ξ : ℝ)) • (Complex.I*w) := by
    unfold besselGradientL2
    exact ⟨_,_,fourier_fourierInv_eq _,fun _ _ => rfl⟩
  have hApply (ξ : Space) (w : ℂ) : A ξ w = a ξ • w := by
    rw [hEval,haForm,← Complex.coe_smul]
    simp only [smul_eq_mul]
    ring
  have haMem : MemLp a ∞ (volume : Measure Space) := by
    let E := ContinuousLinearMap.apply ℝ ℂ (1:ℂ)
    have he : (fun ξ => E (A ξ)) = a := by
      funext ξ
      change A ξ 1 = a ξ
      rw [hApply,smul_eq_mul,mul_one]
    rw [← he]
    exact E.lipschitz.comp_memLp E.map_zero hA
  let b := haMem.toLp a
  have hL : 𝓕 (besselGradientL2 i f) = (b • 𝓕 f : SpatialL2) := by
    rw [hF]
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae hA (𝓕 f),haMem.coeFn_toLp,
      Lp.coeFn_lpSMul (r := 2) b (𝓕 f)] with ξ h₁ h₂ h₃
    rw [h₁,h₃,hApply]
    change b ξ = a ξ at h₂
    change a ξ • (𝓕 f) ξ = b ξ • (𝓕 f) ξ
    rw [h₂]
  have hA' : ∂_{axis i} (physicalBesselDist (f : 𝒟)) =
      TemperedDistribution.fourierMultiplierCLM ℂ a (f : 𝒟) := by
    rw [lineDeriv_eq_fourierMultiplierCLM,physicalBesselDist,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        physicalInverseSymbol_temperate hℓ]
    exact congrArg (fun L : 𝒟 →L[ℂ] 𝒟 => L f)
      (TemperedDistribution.fourierMultiplierCLM_smul (physicalInverseSymbol_temperate.mul hℓ) k).symm
  have he : 𝓕 (∂_{axis i} (physicalBesselDist (f : 𝒟))) =
      𝓕 (((besselGradientL2 i f : SpatialL2) : 𝒟)) := by
    simp only [hA',TemperedDistribution.fourierMultiplierCLM_apply,fourier_fourierInv_eq,
      Lp.fourier_toTemperedDistribution_eq]
    rw [hL,Lp.toTemperedDistribution_smul_eq ha haMem]
  simpa only [fourierInv_fourier_eq] using congrArg (𝓕⁻ : 𝒟 → 𝒟) he

end ChaplyginBlowup.Sobolev

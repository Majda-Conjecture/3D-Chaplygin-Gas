import ChaplyginBlowup.AcousticIntegratedVectorTest
import ChaplyginBlowup.AcousticLaplacianTest
import Mathlib.MeasureTheory.Function.Holder

/-! The potential of the energy solution has the actual scalar flux
as its time derivative in local distributions. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

private abbrev laplacianDualExponent : ℝ≥0∞ := NNReal.conjExponent (6 : ℝ≥0)

local instance : ENNReal.HolderConjugate 6 laplacianDualExponent := by
  simpa only [laplacianDualExponent,ENNReal.coe_ofNat] using
    (NNReal.HolderConjugate.conjExponent (by norm_num : 1 < (6:ℝ≥0))).coe_ennreal

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ laplacianDualExponent) :=
  ⟨ENNReal.HolderConjugate.one_le laplacianDualExponent 6⟩

private theorem laplacianTest_dual_memLp (φ : ScalarTest) :
    MemLp (laplacianTest φ : Space → ℝ) laplacianDualExponent (volume : Measure Space) :=
  (laplacianTest φ).continuous.memLp_of_hasCompactSupport (laplacianTest φ).hasCompactSupport

private def laplacianPotentialPair (φ : ScalarTest) : Potential →L[ℝ] ℝ :=
  ((innerSL ℝ (E := ℝ)).lpPairing (volume : Measure Space) 6 laplacianDualExponent).flip
    ((laplacianTest_dual_memLp φ).toLp (laplacianTest φ))

set_option backward.isDefEq.respectTransparency false in
private theorem laplacianPotentialPair_apply (φ : ScalarTest) (u : Potential) :
    laplacianPotentialPair φ u = ∫ x, u x * laplacianTest φ x := by
  rw [laplacianPotentialPair,flip_apply,lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(laplacianTest_dual_memLp φ).coeFn_toLp] with x hx
  rw [hx,innerSL_apply_apply,Real.inner_apply]

set_option maxHeartbeats 7200000 in
/-- The continuous potential difference is the actual time integral of
the scalar transport flux and of the gradient-source potential. -/
theorem acousticPotential_sub_eq_integrated_flux {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T AcousticFibre)
    (U : Trace T EnergySpace) (ψ : Trace T Potential)
    (hψ : ∀ t, (ψ t,acousticVectorL2 (U t)) ∈ homogeneousSpace (volume : Measure Space))
    (F : TimeL2 T EnergySpace)
    (hu : S.IsWeakEvolution ⊤ (U (leftEndpoint hT.le)) F (traceToLp hT.le U))
    (A : TimeL2 T ScalarL2) {B : ℝ → Potential} (hB : MemLp B 2 (timeMeasure T))
    (hF : ∀ᵐ t ∂timeMeasure T, (B t,acousticVectorL2 (F t)) ∈ homogeneousSpace (volume : Measure Space))
    (hFlux : ∀ (w : SpatialL2) (dw : Fin 3 → SpatialL2),
      (∀ i, IsSpatialWeakDerivative (axis i) w (dw i)) →
      ∀ᵐ t ∂timeMeasure T,
        ⟪traceExtension hT.le U t,S.onSobolevTest ⊤ t
          (acousticVectorInsert w) (fun i => acousticVectorInsert (dw i))⟫ =
          -⟪A t,∑ i, spatialComponent i (dw i)⟫)
    (t : Icc 0 T) :
    ((ψ t-ψ (leftEndpoint hT.le) : Potential) : Space → ℝ) =ᵐ[volume]
      fun x => (∫ s in 0..(t : ℝ), A s) x + (∫ s in 0..(t : ℝ), B s) x := by
  let t₀ := leftEndpoint hT.le
  let a := ∫ s in 0..(t : ℝ), A s
  let b := ∫ s in 0..(t : ℝ), B s
  let μ := timeMeasure T
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ))
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure,Real.volume_Ioc]⟩
  have hν : ν ≤ μ := Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl
  have hAint : Integrable (A : ℝ → ScalarL2) ν :=
    ((Lp.memLp A).integrable (by norm_num)).mono_measure hν
  have hBint : Integrable B ν := (hB.integrable (by norm_num)).mono_measure hν
  have hp : (ψ t-ψ t₀,acousticVectorL2 (U t)-acousticVectorL2 (U t₀)) ∈ homogeneousSpace (volume : Measure Space) :=
    (homogeneousSpace (volume : Measure Space)).sub_mem (hψ t) (hψ t₀)
  change ((ψ t-ψ t₀ : Potential) : Space → ℝ) =ᵐ[volume] fun x => a x+b x
  apply potential_difference_of_integrated_flux hp a b
  intro φ
  let w := testGradient (volume : Measure Space) φ
  obtain ⟨dw,hw,hsum⟩ := exists_laplacian_test_derivatives φ
  let L : ScalarL2 →L[ℝ] ℝ := (innerSL ℝ (E := ScalarL2)).flip (laplacianTestL2 φ)
  let D : TimeL2 T ℝ := -(L.compLpL 2 μ A)
  have hD : (D : ℝ → ℝ) =ᵐ[μ] fun s => -L (A s) := by
    filter_upwards [Lp.coeFn_neg (L.compLpL 2 μ A),L.coeFn_compLpL (μ := μ) A] with s h₁ h₂
    change D s = -(L.compLpL 2 μ A) s at h₁
    rw [h₁,h₂]
  have hTest : ∀ᵐ s ∂μ,
      ⟪traceExtension hT.le U s,S.onSobolevTest ⊤ s
        (acousticVectorInsert w) (fun i => acousticVectorInsert (dw i))⟫ = D s := by
    filter_upwards [hFlux w dw hw,hD] with s h₁ h₂
    exact h₁.trans ((congrArg (fun z : ScalarL2 => -⟪A s,z⟫) hsum).trans h₂.symm)
  let J := (innerSL ℝ (E := EnergySpace)).flip (acousticVectorInsert w)
  let G := D + J.compLpL 2 μ F
  have hG : ∀ᵐ s ∂μ, G s = -L (A s) - laplacianPotentialPair φ (B s) := by
    filter_upwards [hD,hF,Lp.coeFn_add D (J.compLpL 2 μ F),J.coeFn_compLpL (μ := μ) F]
      with s h₁ h₂ h₃ h₄
    change G s = D s + (J.compLpL 2 μ F) s at h₃
    have hJ : J (F s) = ⟪acousticVectorL2 (F s),w⟫ := acousticVectorInner (F s) w
    have hP := potential_laplacian_test h₂ φ
    rw [h₃,h₁,h₄,hJ,laplacianPotentialPair_apply]
    linarith only [hP]
  have hI : (∫ s, G s ∂ν) =
      -(L a) - laplacianPotentialPair φ b := by
    rw [integral_congr_ae (ae_mono hν hG)]
    change (∫ s, -L (A s)-laplacianPotentialPair φ (B s) ∂ν) = _
    calc
      _ = (∫ s, -L (A s) ∂ν)-(∫ s, laplacianPotentialPair φ (B s) ∂ν) :=
        integral_sub (L.integrable_comp hAint).neg ((laplacianPotentialPair φ).integrable_comp hBint)
      _ = _ := by
        rw [integral_neg,L.integral_comp_comm hAint,(laplacianPotentialPair φ).integral_comp_comm hBint]
        simp only [a,b,ν,intervalIntegral.integral_of_le t.property.1]
  have h := weakEvolution_vectorTest_sub_eq_integral hT S U F hu hw D hTest t
  change ⟪acousticVectorL2 (U t)-acousticVectorL2 (U t₀),w⟫ = ∫ s in 0..(t : ℝ), G s at h
  rw [intervalIntegral.integral_of_le t.property.1,hI] at h
  have hLa : L a = ⟪a,laplacianTestL2 φ⟫ := rfl
  rw [hLa,scalarL2_inner_laplacianTest,laplacianPotentialPair_apply] at h
  linarith only [h]

end ChaplyginBlowup.Acoustic

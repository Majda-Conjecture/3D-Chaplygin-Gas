import ChaplyginBlowup.AcousticPotentialVectorPairing
import ChaplyginBlowup.AcousticWeakWeight

/-! The unweighted weak momentum equation follows by testing its
conjugate with the reciprocal spatial weight. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private theorem transportTest_scalar_mul {η : SpaceTime → ℝ} {v φ : SpaceTime → Space} {z : SpaceTime}
    (hη : DifferentiableAt ℝ η z) (hφ : DifferentiableAt ℝ φ z) :
    transportTest v (fun w => η w • φ w) z = η z • transportTest v φ z +
      fderiv ℝ η z (1,v z) • φ z := by
  simp only [transportTest,materialDerivative,fderiv_fun_smul hη hφ,add_apply,smul_apply,smulRight_apply,
    smul_add,smul_smul,mul_comm (spatialDivergence v z) (η z)]
  abel

set_option maxHeartbeats 14700000 in
theorem weak_momentum_unconjugate_of_contDiffTwo {T a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    {c P : SpaceTime → ℝ} {v F W : SpaceTime → Space}
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hW : MemLp W 2 (slabVolume T)) (hP : MemLp P 2 (slabVolume T))
    (hF : MemLp F 2 (slabVolume T)) :
    let χ := conjugatingWeight a R
    let η (z : SpaceTime) := conjugatingWeight (-a) R z.2
    let g := conjugatingLogGradient a R
    let b (z : SpaceTime) := ⟪v z,g z.2⟫
    MemLp b ⊤ (slabVolume T) →
    IsWeakLinearMomentum T c v (fun z => χ z.2 • F z+b z • W z-(c z^3*P z) • g z.2) W P →
    IsWeakLinearMomentum T c v F (fun z => η z • W z) (fun z => η z*P z) := by
  intro χ η g b hb h φ
  let μ := slabVolume T
  let w (z : SpaceTime) := η z • W z
  let p (z : SpaceTime) := η z*P z
  let J (z : SpaceTime) := χ z.2 • F z+b z • W z-(c z^3*P z) • g z.2
  have hηId (z : SpaceTime) : η z*χ z.2 = 1 := by
    change conjugatingWeight (-a) R z.2*conjugatingWeight a R z.2 = 1
    rw [conjugatingWeight_neg_eq_inv,inv_mul_cancel₀ (conjugatingWeight_pos a R z.2).ne']
  have hη : ContDiff ℝ ∞ η := (conjugatingWeight_contDiff (-a) R).comp contDiff_snd
  have hηLp : MemLp η ⊤ μ := by
    apply memLp_top_of_bound hη.continuous.aestronglyMeasurable 1
    filter_upwards with z
    change ‖conjugatingWeight (-a) R z.2‖ ≤ 1
    rw [Real.norm_of_nonneg (conjugatingWeight_pos (-a) R z.2).le]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (by linarith only [ha])
  let ψ₀ (z : SpaceTime) := η z • φ z
  have hψ₀ : ContDiff ℝ ∞ ψ₀ := hη.smul φ.contDiff
  have hψK : HasCompactSupport ψ₀ := by
    change HasCompactSupport (η • (φ : SpaceTime → Space))
    exact HasCompactSupport.smul_left (f := η) φ.hasCompactSupport
  have hψS : tsupport ψ₀ ⊆ slabInterior T :=
    (tsupport_smul_subset_right η (φ : SpaceTime → Space)).trans φ.tsupport_subset
  let ψ : 𝓓(slabInterior T, Space) := ⟨ψ₀,hψ₀,hψK,hψS⟩
  have hDη (z : SpaceTime) (d : SpaceTime) : fderiv ℝ η z d = -η z*⟪g z.2,d.2⟫ := by
    change fderiv ℝ (fun y : SpaceTime => conjugatingWeight (-a) R y.2) z d = _
    rw [fderiv_spatial_conjugatingWeight,conjugatingLogGradient_neg a hR,inner_neg_left]
    change η z * -⟪g z.2,d.2⟫ = _
    ring
  have hΨT (z : SpaceTime) :
      transportTest v ψ z = η z • transportTest v φ z-(η z*b z) • φ z := by
    change transportTest v (fun y => η y • φ y) z = _
    rw [transportTest_scalar_mul (hη.differentiable (by simp) z) (φ.contDiff.differentiable (by simp) z),hDη]
    simp only [real_inner_comm (g z.2) (v z),neg_mul,neg_smul,b,sub_eq_add_neg]
  have hΨD (z : SpaceTime) :
      spatialDivergence (ψ : SpaceTime → Space) z =
        η z*spatialDivergence (φ : SpaceTime → Space) z-η z*⟪g z.2,φ z⟫ := by
    change spatialDivergence (fun y => η y • φ y) z = _
    rw [spatialDivergence_test_product (hη.differentiable (by simp) z)
      (φ.contDiff.differentiable (by simp) z),hDη]
    ring
  let L (z : SpaceTime) := ⟪w z,transportTest v φ z⟫
  let D (z : SpaceTime) := ⟪b z • w z,φ z⟫
  let H (z : SpaceTime) :=
    ⟪velocityJacobian v z (w z)-F z,φ z⟫+c z^3*p z*spatialDivergence (φ : SpaceTime → Space) z
  have eL : (fun z => ⟪W z,transportTest v ψ z⟫) = L-D := by
    funext z
    simp only [hΨT,L,D,w,Pi.sub_apply,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,smul_smul]
    ring
  have eR : (fun z => ⟪velocityJacobian v z (W z)-J z,ψ z⟫+
      c z^3*P z*spatialDivergence (ψ : SpaceTime → Space) z) = H-D := by
    funext z
    have eψ : ψ z = η z • φ z := rfl
    rw [eψ,hΨD]
    simp only [H,D,w,p,J,Pi.sub_apply,map_smul,smul_smul,inner_sub_left,inner_add_left,
      real_inner_smul_right,real_inner_smul_left]
    linear_combination -(⟪F z,φ z⟫) * hηId z
  obtain ⟨hφ,hDiv,hTrans⟩ := momentumTest_memLp_of_contDiffTwo hv hV hM φ
  have hWl : MemLp w 2 μ := hW.smul (p := ⊤) (r := 2) hηLp
  have hPl : MemLp p 2 μ := hP.mul' (p := ⊤) (r := 2) hηLp
  have hD : Integrable D μ :=
    integrable_inner_of_memLp (hWl.smul (p := ⊤) (r := 2) hb) hφ
  have hL : Integrable L μ := integrable_inner_of_memLp hWl hTrans
  have hFirst := integrable_inner_of_memLp ((momentum_clm_memLp hM hWl).sub hF) hφ
  have hCPl : MemLp (fun z => c z^3*p z) 2 μ := hPl.mul' (p := ⊤) (r := 2) hC
  have hSecond : Integrable (fun z => c z^3*p z*spatialDivergence (φ : SpaceTime → Space) z) μ :=
    hCPl.integrable_mul hDiv
  have hH : Integrable H μ := hFirst.add hSecond
  have hEq := h ψ
  change (∫ z, ⟪W z,transportTest v ψ z⟫ ∂μ) =
    ∫ z, ⟪velocityJacobian v z (W z)-J z,ψ z⟫+
      c z^3*P z*spatialDivergence (ψ : SpaceTime → Space) z ∂μ at hEq
  rw [eL,eR] at hEq
  rw [integral_sub' hL hD,integral_sub' hH hD] at hEq
  change (∫ z, L z ∂μ) = ∫ z, H z ∂μ
  linarith only [hEq]

theorem weak_momentum_unconjugate {T a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    {c P : SpaceTime → ℝ} {v F W : SpaceTime → Space}
    (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hW : MemLp W 2 (slabVolume T)) (hP : MemLp P 2 (slabVolume T))
    (hF : MemLp F 2 (slabVolume T)) :
    let χ := conjugatingWeight a R
    let η (z : SpaceTime) := conjugatingWeight (-a) R z.2
    let g := conjugatingLogGradient a R
    let b (z : SpaceTime) := ⟪v z,g z.2⟫
    MemLp b ⊤ (slabVolume T) →
    IsWeakLinearMomentum T c v (fun z => χ z.2 • F z+b z • W z-(c z^3*P z) • g z.2) W P →
    IsWeakLinearMomentum T c v F (fun z => η z • W z) (fun z => η z*P z) :=
  weak_momentum_unconjugate_of_contDiffTwo ha hR (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hV hM hC hW hP hF

end ChaplyginBlowup.Acoustic

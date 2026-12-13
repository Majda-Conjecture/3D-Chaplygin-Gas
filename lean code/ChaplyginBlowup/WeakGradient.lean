import ChaplyginBlowup.HomogeneousPotential
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The closure definition of the potential gives its weak gradient with respect to Lebesgue measure while allowing the mass measure to control the gradient norm. -/
noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

namespace ChaplyginBlowup.Helmholtz

private def directional (φ : Space → ℝ) (e : Space) (x : Space) : ℝ := fderiv ℝ φ x e

private theorem directional_continuous {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (e : Space) :
    Continuous (directional φ e) :=
  (hφ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

private theorem directional_compact {φ : Space → ℝ} (hφ : HasCompactSupport φ) (e : Space) :
    HasCompactSupport (directional φ e) := hφ.fderiv_apply ℝ e

private theorem test_integration_by_parts (f : ScalarTest) {φ : Space → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) (e : Space) :
    ∫ x, f x * directional φ e x = - ∫ x, ⟪gradient f x,e⟫ * φ x := by
  simp only [inner_gradient_left, directional]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((directional_continuous (f.contDiff.of_le (by simp)) e).mul hφ.continuous).integrable_of_hasCompactSupport
      (hK.mul_left)
  · exact (f.continuous.mul (directional_continuous hφ e)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right)
  · exact (f.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right)
  · exact fun x _ => f.contDiff.differentiable (by simp) x
  · exact fun x _ => hφ.differentiable one_ne_zero x

private theorem potential_test_continuous {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hK : HasCompactSupport φ) (e : Space) :
    Continuous (fun u : Potential => ∫ x, u x * directional φ e x) := by
  let q : ℝ≥0∞ := NNReal.conjExponent (6 : ℝ≥0)
  let : ENNReal.HolderConjugate 6 q := by
    simpa only [ENNReal.coe_ofNat] using
      (NNReal.HolderConjugate.conjExponent (by norm_num : 1 < (6:ℝ≥0))).coe_ennreal
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q 6⟩
  have h : MemLp (directional φ e) q volume :=
    (directional_continuous hφ e).memLp_of_hasCompactSupport (directional_compact hK e)
  let g := h.toLp _
  let L := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure Space) 6 q
  have he : (fun u : Potential => ∫ x, u x * directional φ e x) = fun u => L.flip g u := by
    funext u
    change _ = (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 6 q u g
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    change _ = u x * g x
    rw [show g x = directional φ e x from hx]
  rw [he]
  exact (L.flip g).continuous

private theorem field_test_continuous {μ : Measure Space} {k : ℝ≥0}
    (hk : (volume : Measure Space) ≤ (k : ℝ≥0∞) • μ) {φ : Space → ℝ}
    (hφ : Continuous φ) (hK : HasCompactSupport φ) (e : Space) :
    Continuous (fun G : Fields μ => ∫ x, ⟪G x,e⟫ * φ x) := by
  let D : Fields μ →L[ℝ] Fields volume := Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hk
  have h : MemLp (fun x => φ x • e) 2 volume :=
    (hφ.smul continuous_const).memLp_of_hasCompactSupport hK.smul_right
  let b := h.toLp _
  have he : (fun G : Fields μ => ∫ x, ⟪G x,e⟫ * φ x) = fun G => ⟪b,D G⟫ := by
    funext G
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp, Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hk G] with x hx hx'
    change _ = ⟪h.toLp _ x, Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hk G x⟫
    rw [hx,hx',real_inner_smul_left,real_inner_comm e, mul_comm]
  rw [he]
  exact continuous_const.inner D.continuous

/-- Test the actual homogeneous weak gradient against a compact `C¹` scalar.
The closure argument uses its continuous first derivative and compact support. -/
theorem weak_gradient_of_contDiffOne {μ : Measure Space} [IsLocallyFiniteMeasure μ] {k : ℝ≥0}
    (hk : (volume : Measure Space) ≤ (k : ℝ≥0∞) • μ) {u : Potential} {G : Fields μ}
    (hpair : (u,G) ∈ homogeneousSpace μ) {φ : Space → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) (e : Space) :
    ∫ x, u x * fderiv ℝ φ x e = - ∫ x, ⟪G x,e⟫ * φ x := by
  let S : Set (Potential × Fields μ) :=
    {p | (∫ x, p.1 x * directional φ e x) = - ∫ x, ⟪p.2 x,e⟫ * φ x}
  have hcl : IsClosed S := isClosed_eq
    ((potential_test_continuous hφ hK e).comp continuous_fst)
    (((field_test_continuous hk hφ.continuous hK e).comp continuous_snd).neg)
  have hspan : ((testValue.prod (testGradient μ)).range : Set (Potential × Fields μ)) ⊆ S := by
    rintro _ ⟨f,rfl⟩
    change (∫ x, testValue f x * directional φ e x) = - ∫ x, ⟪testGradient μ f x,e⟫ * φ x
    have hu : (testValue f : Space → ℝ) =ᵐ[volume] f :=
      (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport : MemLp f 6 volume).coeFn_toLp
    have hG := (testGradient_ae μ f).filter_mono (Measure.absolutelyContinuous_of_le_smul hk).ae_le
    have he : (∫ x, testValue f x * directional φ e x) = ∫ x, f x * directional φ e x :=
      integral_congr_ae (hu.mono fun x hx => congrArg (· * directional φ e x) hx)
    rw [he, test_integration_by_parts f hφ hK e]
    congr 1
    exact integral_congr_ae (hG.mono fun x hx => congrArg (fun v => ⟪v,e⟫ * φ x) hx.symm)
  exact closure_minimal hspan hcl hpair

/-- For every direction e and test function φ, the weak gradient G satisfies ∫ u ∂ₑφ = −∫ (G · e) φ. -/
theorem weak_gradient {μ : Measure Space} [IsLocallyFiniteMeasure μ] {k : ℝ≥0}
    (hk : (volume : Measure Space) ≤ (k : ℝ≥0∞) • μ) {u : Potential} {G : Fields μ}
    (hpair : (u,G) ∈ homogeneousSpace μ) (φ : ScalarTest) (e : Space) :
    ∫ x, u x * fderiv ℝ φ x e = - ∫ x, ⟪G x,e⟫ * φ x :=
  weak_gradient_of_contDiffOne hk hpair (φ.contDiff.of_le (by simp)) φ.hasCompactSupport e

end ChaplyginBlowup.Helmholtz

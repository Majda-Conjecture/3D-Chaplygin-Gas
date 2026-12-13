import ChaplyginBlowup.ManuscriptNewtonPreparedCoercivity
import ChaplyginBlowup.ManuscriptNewtonTrialGeometryErrors

/-! The prepared profile's reserve passes to the actual trial using
its weighted correction derivatives and its physical mass trace. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 10000000 in
theorem preparedNewtonTrial_retains_coercivity_of_weighted_caps
    {T a R d V K δ Q m κ : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hd : 0 < d) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hQ : 0 ≤ Q) (hm : 0 ≤ m) (hm₂ : m ≤ 1/2)
    (c s : SpaceTime → ℝ) (v w : SpaceTime → Space)
    (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (G₀ G : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG₀ : ∀ t, HasSpatialWeakDerivativesTo 2 (fun l => G₀ l t))
    (hG : ∀ t, HasSpatialWeakDerivativesTo 2 (fun l => G l t)) :
    let I := Icc (0:ℝ) T
    let c' := c+s
    let v' := v+w
    let ρ₀ (z : SpaceTime) := (c z)⁻¹
    let ρ (z : SpaceTime) := (c' z)⁻¹
    let γ₀ := relativeMassResidual ρ₀ v
    let γ := relativeMassResidual ρ v'
    let H := 3+(1+V+K)/d+K*(1+V)/d^2
    let Δ := (H*(K+1)+4*K+V+2)*δ
    (∀ t : I, (G₀ [] t : Space → ℝ) =ᵐ[volume] fun x => γ₀ (t,x)) →
    (∀ t : I, (G [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      d ≤ c z ∧ d ≤ c' z ∧ ‖v z‖ ≤ V ∧ ‖v' z‖ ≤ V ∧ ‖fderiv ℝ c z‖ ≤ K ∧
        ‖velocityJacobian v z‖ ≤ K ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |γ₀ z| ≤ K) →
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      let χ := conjugatingWeight a R x
      χ*|s z| ≤ δ ∧ χ*‖w z‖ ≤ δ ∧ χ*‖fderiv ℝ s z‖ ≤ δ ∧ χ*‖fderiv ℝ w z‖ ≤ δ ∧
        χ*‖fderiv ℝ (velocityJacobian w) z‖ ≤ δ) →
    ManuscriptNewtonTrialLowGeometry.massIntegral T c v+T*(H*δ) ≤ m →
    (Q+Δ)*T^2/Real.pi^2 ≤ (1-κ)*(1-m) →
    (∀ᵐ z ∂slabVolume T, ∀ p : Space, ⟪effectiveJacobiCurvature ρ₀ v z p,p⟫ ≤ Q*‖p‖^2) →
    (∀ᵐ z ∂slabVolume T, ∀ p : Space, ⟪effectiveJacobiCurvature ρ v' z p,p⟫ ≤ (Q+Δ)*‖p‖^2) ∧
    let M := ManuscriptNewtonTrialLowGeometry.massIntegral T c' v'
    Real.exp M ≤ 2 ∧ (T/Real.pi)*Real.exp (M/2) ≤ T ∧
      κ ≤ 1-((Q+Δ)*T^2/Real.pi^2)*Real.exp M ∧
      (∀ (t : I) x, |γ (t,x)-γ₀ (t,x)| ≤ H*δ) := by
  intro I c' v' ρ₀ ρ γ₀ γ H Δ hG₀Rep hGRep hBase hTrial hMass hReserve hSign
  have hΔ : 0 ≤ Δ := by dsimp only [Δ,H]; positivity
  have hOld := massResidual_slice_lpNorm_of_finiteTrace c v G₀ hG₀ hG₀Rep
  have hNew := massResidual_slice_lpNorm_of_finiteTrace c' v' G hG hGRep
  have hError (t : I) (x : Space) : |γ (t,x)-γ₀ (t,x)| ≤ H*δ ∧
      ‖jacobiCurvature ρ v' (t,x)-jacobiCurvature ρ₀ v (t,x)‖ ≤ Δ := by
    obtain ⟨hC,hC',hV₀,hV',hDc,hJ,hDJ,hγ⟩ := hBase t x
    obtain ⟨hS,hW,hDs,hDw,hD₂⟩ := hTrial t x
    exact @manuscriptNewtonTrial_geometry_errors_of_weighted_caps c s v w (t,x) a R d V K δ
      ha hd hδ hδ₁ hc hs hv hw hC hC' hV₀ hV' hDc hJ hDJ hγ hS hW hDs hDw hD₂
  have hSlab : ∀ᵐ z ∂slabVolume T, z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hCurve : ∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z-jacobiCurvature ρ₀ v z‖ ≤ Δ := by
    filter_upwards [hSlab] with z hz
    exact (hError ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).2
  obtain ⟨bound,exponent,poincare,margin⟩ :=
    @preparedNewtonTrial_coercivity_retains_margin T Q (H*δ) Δ m κ
    hT.le hQ hΔ hm hm₂ c c' v v' hMass hReserve hOld.1 hNew.1
    (hOld.2.intervalIntegrable_of_Icc hT.le) (hNew.2.intervalIntegrable_of_Icc hT.le)
    (fun t ht x => (hError ⟨t,ht⟩ x).1) hSign hCurve
  exact ⟨bound,exponent,poincare,margin,fun t x => (hError t x).1⟩

end ChaplyginBlowup.Acoustic

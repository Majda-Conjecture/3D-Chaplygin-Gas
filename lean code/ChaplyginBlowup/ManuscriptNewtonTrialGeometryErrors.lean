import ChaplyginBlowup.ManuscriptNewtonFirstOrderEnvelopeVariation
import ChaplyginBlowup.ManuscriptNewtonTrialCurvatureCaps
import ChaplyginBlowup.ManuscriptNewtonVelocityIntegral

/-! The actual mass and signed-curvature perturbations used in the
closed trial have a common bound from the physical correction jets. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem manuscriptNewtonTrial_geometry_errors_of_weighted_caps
    {c s : SpaceTime → ℝ} {v w : SpaceTime → Space} {z : SpaceTime}
    {a R d V K δ : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hC₀ : d ≤ c z) (hC₁ : d ≤ (c+s) z) (hV₀ : ‖v z‖ ≤ V) (hV₁ : ‖(v+w) z‖ ≤ V)
    (hKc : ‖fderiv ℝ c z‖ ≤ K) (hKv : ‖velocityJacobian v z‖ ≤ K)
    (hKv₁ : ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K) :
    let χ := conjugatingWeight a R z.2
    let γ := relativeMassResidual (fun y => (c y)⁻¹) v z
    let Γ := relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+w) z
    let H := 3+(1+V+K)/d+K*(1+V)/d^2
    |γ| ≤ K → χ*|s z| ≤ δ → χ*‖w z‖ ≤ δ →
    χ*‖fderiv ℝ s z‖ ≤ δ → χ*‖fderiv ℝ w z‖ ≤ δ →
    χ*‖fderiv ℝ (velocityJacobian w) z‖ ≤ δ →
    |Γ-γ| ≤ H*δ ∧
    ‖jacobiCurvature (fun y => ((c+s) y)⁻¹) (v+w) z-jacobiCurvature (fun y => (c y)⁻¹) v z‖ ≤
      (H*(K+1)+4*K+V+2)*δ := by
  intro χ γ Γ H hγ hS hW hCs hCw hCw₁
  have hχ : 1 ≤ χ := by
    dsimp only [χ,conjugatingWeight]
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hK : 0 ≤ K := (norm_nonneg _).trans hKc
  have hV : 0 ≤ V := (norm_nonneg _).trans hV₁
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hwD := hw.differentiable (by norm_num) z
  have hΓweighted : χ*|Γ-γ| ≤ H*δ :=
    @weighted_relativeMassResidual_add_sub_le c s v w z a R d V K δ
      (hc.differentiable (by norm_num) z) (hs.differentiable (by norm_num) z)
      (hv.differentiable (by norm_num) z) hwD hd hC₀ hC₁ hV₀ hV₁ hKc hδ hS hW hCs hCw
  have hΓ : |Γ-γ| ≤ H*δ :=
    (le_mul_of_one_le_left (abs_nonneg _) hχ).trans hΓweighted
  have hVδ : ‖w z‖ ≤ δ := (le_mul_of_one_le_left (norm_nonneg _) hχ).trans hW
  have hDδ : ‖fderiv ℝ w z‖ ≤ δ := (le_mul_of_one_le_left (norm_nonneg _) hχ).trans hCw
  have hJδ : ‖velocityJacobian w z‖ ≤ δ := by
    apply opNorm_le_bound _ hδ
    intro p
    rw [velocityJacobian_apply hwD]
    change ‖fderiv ℝ w z (0,p)‖ ≤ δ*‖p‖
    have h := ((fderiv ℝ w z).le_opNorm (0,p)).trans
      (mul_le_mul_of_nonneg_right hDδ (norm_nonneg _))
    simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg p)] using h
  have hJ₂ : ‖fderiv ℝ (velocityJacobian w) z‖ ≤ δ :=
    (le_mul_of_one_le_left (norm_nonneg (fderiv ℝ (velocityJacobian w) z)) hχ).trans hCw₁
  exact ⟨hΓ,norm_jacobiCurvature_invSound_add_sub_le_of_trialCaps hv hw hc hs
    (hd.trans_le hC₀).ne' (hd.trans_le hC₁).ne' hδ hδ₁ hV₁ hH hKv hKv₁ hVδ hJδ hJ₂ hγ hΓ⟩

set_option maxHeartbeats 12500000 in
theorem preparedNewtonTrial_coercivity_of_weighted_caps_and_residual_traces
    {T a R d V K δ η Q₀ : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hd : 0 < d)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hη : 0 < η) (hη' : η < 1/8)
    (hQ₀ : 0 ≤ Q₀) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (c s : SpaceTime → ℝ) (v w : SpaceTime → Space)
    (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (G₀ G : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG₀ : ∀ t, HasSpatialWeakDerivativesTo 2 (fun l => G₀ l t))
    (hG : ∀ t, HasSpatialWeakDerivativesTo 2 (fun l => G l t)) :
    let I := Icc (0:ℝ) T
    let ρ₀ (z : SpaceTime) := (c z)⁻¹
    let ρ (z : SpaceTime) := ((c+s) z)⁻¹
    let v' := v+w
    let γ := relativeMassResidual ρ₀ v
    let Γ := relativeMassResidual ρ v'
    let H := 3+(1+V+K)/d+K*(1+V)/d^2
    let δQ := (H*(K+1)+4*K+V+2)*δ
    (∀ t : I, (G₀ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ t : I, (G [] t : Space → ℝ) =ᵐ[volume] fun x => Γ (t,x)) →
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      d ≤ c z ∧ d ≤ (c+s) z ∧ ‖v z‖ ≤ V ∧ ‖v' z‖ ≤ V ∧
        ‖fderiv ℝ c z‖ ≤ K ∧ ‖velocityJacobian v z‖ ≤ K ∧
        ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |γ z| ≤ K) →
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      let χ := conjugatingWeight a R x
      χ*|s z| ≤ δ ∧ χ*‖w z‖ ≤ δ ∧ χ*‖fderiv ℝ s z‖ ≤ δ ∧ χ*‖fderiv ℝ w z‖ ≤ δ ∧
        χ*‖fderiv ℝ (velocityJacobian w) z‖ ≤ δ) →
    ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ η/2 →
    T*(H*δ) ≤ η/2 → Q₀*T^2/Real.pi^2 ≤ 1-4*η → δQ*T^2/Real.pi^2 ≤ η →
    (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ₀ v z q,q⟫ ≤ Q₀*‖q‖^2) →
    let M := ManuscriptNewtonTrialLowGeometry.massIntegral T (c+s) v'
    M ≤ η ∧
    (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v' z q,q⟫ ≤ (Q₀+δQ)*‖q‖^2) ∧
    2*η ≤ 1-((Q₀+δQ)*T^2/Real.pi^2)*Real.exp M ∧ (T/Real.pi)*Real.exp (M/2) ≤ T := by
  intro I ρ₀ ρ v' γ Γ H δQ hRep₀ hRep hBase hCorr hMass hMassδ hCurve hCurveδ hSign M
  have hδQ : 0 ≤ δQ := by dsimp only [δQ,H]; positivity
  have hBasePath := massResidual_slice_lpNorm_of_finiteTrace c v G₀ hG₀ hRep₀
  have hTrialPath := massResidual_slice_lpNorm_of_finiteTrace (c+s) v' G hG hRep
  have hError (t : I) (x : Space) :
      |Γ (t,x)-γ (t,x)| ≤ H*δ ∧
        ‖jacobiCurvature ρ v' (t,x)-jacobiCurvature ρ₀ v (t,x)‖ ≤ δQ := by
    obtain ⟨hc₀,hc₁,hv₀,hv₁,hKc,hKv,hKv₁,hγ⟩ := hBase t x
    obtain ⟨hS,hW,hDs,hDw,hDJ⟩ := hCorr t x
    exact @manuscriptNewtonTrial_geometry_errors_of_weighted_caps c s v w (t,x) a R d V K δ
      ha hd hδ hδ₁ hc hs hv hw hc₀ hc₁ hv₀ hv₁ hKc hKv hKv₁ hγ hS hW hDs hDw hDJ
  have hSlab : ∀ᵐ z ∂slabVolume T, z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hCurveError : ∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z-jacobiCurvature ρ₀ v z‖ ≤ δQ := by
    filter_upwards [hSlab] with z hz
    exact (hError ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).2
  exact preparedNewtonTrial_coercivity_margin_of_small_differences hT.le hη hη' hQ₀ hδQ
    c (c+s) v v' hMass hMassδ hCurve hCurveδ hBasePath.1 hTrialPath.1
    (hBasePath.2.intervalIntegrable_of_Icc hT.le) (hTrialPath.2.intervalIntegrable_of_Icc hT.le)
    (fun t ht x => (hError ⟨t,ht⟩ x).1) hSign hCurveError

end ChaplyginBlowup.Acoustic

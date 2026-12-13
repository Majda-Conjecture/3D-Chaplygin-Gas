import ChaplyginBlowup.ManuscriptNewtonTrialClosedState
import ChaplyginBlowup.ManuscriptNewtonTrialSlabCaps
import ChaplyginBlowup.ManuscriptNewtonTrialRetainedCoercivity
import ChaplyginBlowup.ManuscriptNewtonBoundedRadialReserve
import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometryAssembly

/-! Assemble one physical trial's low geometry from the prepared
profile's original reserves, the correction derivatives, and the
actual Sobolev and particle-flow readouts of that trial. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev

set_option maxHeartbeats 18000000 in
theorem exists_manuscriptNewtonTrialLowGeometry_of_prepared_profile
    {T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R P K δ e m κ Q₀ η : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hD : 0 ≤ D) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hInv : 1 ≤ Cinv) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ ≤ κ)
    (ha : 1 < a) (hR : 0 < R) (hTR : T ≤ R)
    (hP : 2 ≤ P) (hLog : Real.log P ≤ Bphys*G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδe : δ ≤ e)
    (hm : 0 ≤ m) (hm₂ : m ≤ 1/2) (hQ₀ : 0 ≤ Q₀)
    (hη : 0 ≤ η) (hηε : η ≤ ε) (hQmax : ε^(4/3:ℝ) ≤ Qmax)
    (bLin : ℕ) (c s : SpaceTime → ℝ) (v w : SpaceTime → Space)
    (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (Bg : List Space → Trace T EnergySpace) (Γ₀ Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (Φ : ℝ → Space ≃ₜ Space) (F : ℝ) (B : ℝ → ℝ) :
    let I := Icc (0:ℝ) T
    let c' := c+s
    let v' := v+w
    let ρ₀ (z : SpaceTime) := (c z)⁻¹
    let ρ (z : SpaceTime) := (c' z)⁻¹
    let M := ManuscriptNewtonTrialLowGeometry.massIntegral T c' v'
    let H := 3+(1+D+K)/d+K*(1+D)/d^2
    let Δ := (H*(K+1)+4*K+D+2)*δ
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      d+e ≤ c z ∧ c z ≤ D-e ∧ ‖v z‖+(1+ν)*e ≤ ν*c z ∧
        ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧
        ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |relativeMassResidual ρ₀ v z| ≤ K) →
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      let χ := conjugatingWeight a R x
      χ*|s z| ≤ δ ∧ χ*‖w z‖ ≤ δ ∧ χ*‖fderiv ℝ s z‖ ≤ δ ∧ χ*‖fderiv ℝ w z‖ ≤ δ ∧
        χ*‖fderiv ℝ (velocityJacobian w) z‖ ≤ δ) →
    ManuscriptNewtonTrialLowGeometry.massIntegral T c v+T*(H*δ) ≤ m →
    (Q₀+Δ)*T^2/Real.pi^2 ≤ (1-κ)*(1-m) →
    (∀ᵐ z ∂slabVolume T, ∀ p : Space, ⟪effectiveJacobiCurvature ρ₀ v z p,p⟫ ≤ Q₀*‖p‖^2) →
    Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
    (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ B ‖x‖) →
    eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ ≤ ENNReal.ofReal (ε-η) →
    ((2+H)*δ)*(R*(1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ))) ≤ η/2 →
    (∀ x, Φ 0 x = x) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => Φ s x) (v' (t,Φ t x)) I t) →
    1 ≤ F → F ≤ P^dLow →
    (∀ t : I, eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal F) →
    (∀ t : I, eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal F) →
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Γ₀ l t)) →
    (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Γ l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (bLin+3) (fun l => E l t)) →
    (∀ t : I, (Γ₀ [] t : Space → ℝ) =ᵐ[volume] fun x => relativeMassResidual ρ₀ v (t,x)) →
    (∀ t : I, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => relativeMassResidual ρ v' (t,x)) →
    (∀ t : I, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
      fun x => spatialOperatorEntries (velocityJacobian (momentumResidual ρ v') (t,x))) →
    ENNReal.ofReal (1+angularFourierFactor*‖spatialSobolevTraceSize Bg (bLin+6)‖+
      angularFourierFactor*‖residualPairSobolevTraceSize (bLin+3) Γ E‖)+
      eLpNorm (momentumResidual ρ v') ⊤ (slabVolume T) ≤ ENNReal.ofReal (P^dLow) →
    1+D+d⁻¹+(1-ν)⁻¹ ≤ P^dLow → 1+T+T⁻¹ ≤ P^dLow →
    ((∀ (t : I) x, |relativeMassResidual ρ v' (t,x)-relativeMassResidual ρ₀ v (t,x)| ≤ H*δ) →
      Real.exp M ≤ 2 →
      let cap := (eLpNorm v' ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
      let β (z : SpaceTime) := ⟪v' z,conjugatingLogGradient a R z.2⟫
      ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c' v'*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
        Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*lpNorm
          (fun z => β z • velocityJacobian v' z) ⊤ (slabVolume T) ≤ κ/4) →
    Nonempty (ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c' v' Bg) := by
  intro I c' v' ρ₀ ρ M H Δ μ hBase hCorr hMass hQ hSign hB hBmono hB₀ hBR hBudget hRadial
    hInit hODE hF hFP hXF hYF hΓ₀ hΓ hE hΓ₀Rep hΓRep hERep hSob hSound hTime hRadius
  let A := K+(H+1)*δ
  have ha₀ : 0 ≤ a := zero_le_one.trans ha.le
  have hA : 0 ≤ A := by dsimp only [A,H]; positivity
  have hΔ : 0 ≤ Δ := by dsimp only [Δ,H]; positivity
  have hPoint (t : I) (x : Space) :
      let z : SpaceTime := (t,x)
      (d ≤ c' z ∧ c' z ≤ D ∧ ‖v' z‖ ≤ ν*c' z) ∧
        ‖v' z‖ ≤ D ∧ ‖fderiv ℝ c' z‖ ≤ A ∧ ‖fderiv ℝ v' z‖ ≤ A ∧
        ‖velocityJacobian v' z‖ ≤ A ∧ ‖fderiv ℝ (velocityJacobian v') z‖ ≤ A ∧
        |relativeMassResidual ρ v' z| ≤ A ∧ ‖jacobiCurvature ρ v' z‖ ≤ 2*A^2+A*(1+D) := by
    obtain ⟨hLo,hHi,hSub,hDc,hDv,hD₂,hΓz⟩ := hBase t x
    obtain ⟨hS,hW,hDs,hDw,hDJ⟩ := hCorr t x
    exact @manuscriptNewtonTrial_closedState_of_weighted_caps c s v w (t,x) a R d D ν K δ e
      ha₀ hd hD hν hν₁ hK hδ hδ₁ hδe hc hs hv hw hLo hHi hSub hDc hDv hD₂ hΓz hS hW hDs hDw hDJ
  have hOld (t : I) (x : Space) : let z : SpaceTime := (t,x)
      d ≤ c z ∧ ‖v z‖ ≤ D ∧ ‖velocityJacobian v z‖ ≤ K := by
    intro z
    have he : 0 ≤ e := hδ.trans hδe
    obtain ⟨hLo,hHi,hSub,_,hDv,_,_⟩ := hBase t x
    have hLo' : d ≤ c z := (le_add_of_nonneg_right he).trans hLo
    have hV : ‖v z‖ ≤ D := by
      have hνc : ν*c z ≤ D :=
        (mul_le_of_le_one_left (hd.le.trans hLo') hν₁).trans (hHi.trans (sub_le_self _ he))
      exact (le_add_of_nonneg_right (by positivity)).trans (hSub.trans hνc)
    refine ⟨hLo',hV,?_⟩
    apply opNorm_le_bound _ hK
    intro q
    rw [velocityJacobian_apply (hv.differentiable (by norm_num) z)]
    exact ((fderiv ℝ v z).le_opNorm (0,q)).trans (by
      simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg q)] using
        mul_le_mul_of_nonneg_right hDv (norm_nonneg ((0,q) : SpaceTime)))
  have hForFeedback (t : I) (x : Space) : let z : SpaceTime := (t,x)
      d ≤ c z ∧ d ≤ c' z ∧ ‖v z‖ ≤ D ∧ ‖v' z‖ ≤ D ∧
        ‖fderiv ℝ c z‖ ≤ K ∧ ‖velocityJacobian v z‖ ≤ K ∧
        ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |relativeMassResidual ρ₀ v z| ≤ K := by
    obtain ⟨hLo,hV,hJ⟩ := hOld t x
    obtain ⟨hRange,hV',_,_,_,_,_,_⟩ := hPoint t x
    obtain ⟨_,_,_,hDc,_,hDJ,hγ⟩ := hBase t x
    exact ⟨hLo,hRange.1,hV,hV',hDc,hJ,hDJ,hγ⟩
  obtain ⟨hBoundQ,hExp,hPoincare,hCurve,hGamma⟩ :=
    @preparedNewtonTrial_retains_coercivity_of_weighted_caps T a R d D K δ Q₀ m κ
      hT ha₀ hd hD hK hδ hδ₁ hQ₀ hm hm₂ c s v w hc hs hv hw Γ₀ Γ hΓ₀ (hΓ 2)
      hΓ₀Rep hΓRep hForFeedback hCorr hMass hQ hSign
  have hOnSlab : ∀ᵐ z ∂slabVolume T, z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hAbs : ∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v' z‖ ≤ 2*A^2+A*(1+D) := by
    filter_upwards [hOnSlab] with z hz
    obtain ⟨_,_,_,_,_,_,_,h⟩ := hPoint ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2
    exact h
  let L := (5+(1+D)/d)*max D A
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨hFirst,_,_,_,_,_⟩ := @manuscriptNewtonTrial_slabCaps_of_closedState T d D A
      hd hD hA c' v' ((hc.add hs).of_le (by norm_num)) ((hv.add hw).of_le (by norm_num))
      (fun t x => by
        obtain ⟨hRange,hV',hDc,hDv,hJ,_,hMass',_⟩ := hPoint t x
        exact ⟨hRange.1,hRange.2.1,hV',hDc,hDv,hJ,hMass'⟩)
  have hCoeffs (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      conjugatingWeight a R x*‖newtonFirstOrderCoefficients c' v' (t,x)-newtonFirstOrderCoefficients c v (t,x)‖ ≤
        (2+H)*δ := by
    let p : I := ⟨t,Ioo_subset_Icc_self ht⟩
    obtain ⟨hLo,hLo',hV₀,hV',hDc,_,_,_⟩ := hForFeedback p x
    obtain ⟨hS,hW,hDs,hDw,_⟩ := hCorr p x
    have h := @weighted_newtonFirstOrderCoefficients_add_sub_le c s v w (t,x) a R d D K δ
      (hc.differentiable (by norm_num) _) (hs.differentiable (by norm_num) _)
      (hv.differentiable (by norm_num) _) (hw.differentiable (by norm_num) _)
      hd hLo hLo' hV₀ hV' hDc hδ hS hW hDs hDw
    convert h using 1
    dsimp only [H]
    ring
  have hAmp : 0 ≤ (2+H)*δ := by dsimp only [H]; positivity
  obtain ⟨B',hB',hB'Mono,hB'₀,hB'L,hB'Point,hB'Budget,hB'Moment⟩ :=
    @exists_preparedNewtonTrial_bounded_radialReserve T a R ((2+H)*δ) L ε η Qmax hT ha hR hTR
      hAmp hL hη hηε hQmax c c' v v' B hB hBmono hB₀ hBR hFirst hCoeffs hRadial hBudget
  have hB'Full := hB'Budget.trans (ENNReal.ofReal_le_ofReal (show ε-η/2 ≤ ε by linarith only [hη]))
  obtain ⟨hNeumann,hDrift⟩ := hRadius hGamma hExp
  exact @manuscriptNewtonTrialLowGeometry_of_closed_flow_and_residuals T d D ν Cinv κ₀ Qmax ε C
    dLow Bphys G a R P F κ (2*A^2+A*(1+D)) (Q₀+Δ) L hT hInv hκ₀ hκ bLin c' v' Bg Γ E Φ B'
    (fun t ht x => (hPoint ⟨t,ht⟩ x).1) hB' hB'Mono hB'₀ (fun r _ => hB'L r)
    hB'Point hB'Full hB'Moment hInit hODE hF hFP hXF hYF (by positivity) (add_nonneg hQ₀ hΔ)
    hAbs hBoundQ hPoincare hCurve hP hLog hSound hTime (hΓ (bLin+3)) hE hΓRep hERep
    hSob hNeumann hDrift

end ChaplyginBlowup.Acoustic

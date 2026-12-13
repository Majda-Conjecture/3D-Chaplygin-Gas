import ChaplyginBlowup.ManuscriptNewtonUniformRadiusSelection
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! Choose the general packet's correction weight from first-order
physical caps before the trial and the high-frequency derivatives. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational Helmholtz

private theorem lpNorm_top_le_of_ae_norm_le {E : Type*} [NormedAddCommGroup E]
    {f : SpaceTime → E} {T L : ℝ} (hL : 0 ≤ L)
    (h : ∀ᵐ z ∂slabVolume T, ‖f z‖ ≤ L) :
    lpNorm f ⊤ (slabVolume T) ≤ L := by
  by_cases meas : AEStronglyMeasurable f (slabVolume T)
  · simpa only [lpNorm,if_pos meas,eLpNorm_exponent_top,ENNReal.toReal_ofReal hL] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)
  · simpa only [lpNorm_of_not_aestronglyMeasurable meas] using hL

set_option maxHeartbeats 12000000 in
theorem exists_preparedPacket_radius_before_weighted_trials_with_existing_radii
    {P T d D C Cinv κmin a Rprev Rmean : ℝ}
    (hP : 2 ≤ P) (hT : 0 ≤ T) (hd : 0 < d) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hCinv : 0 ≤ Cinv) (hκ : 0 < κmin)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hTcap : T ≤ P) (hdcap : d⁻¹ ≤ P) (hDcap : D ≤ P) (hCcap : C ≤ P)
    (hCinvCap : Cinv ≤ P) (hκcap : κmin⁻¹ ≤ P) (hmcap : massEstimateConstant ≤ P)
    (hPrev : Rprev ≤ P^276) (hMean : Rmean ≤ P^276) :
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P^276 ∧
      ∀ (c₀ : SpaceTime → ℝ) (v₀ : SpaceTime → Space), ContDiff ℝ 2 v₀ →
      let I := Icc (0:ℝ) T
      let γ₀ := relativeMassResidual (fun z => (c₀ z)⁻¹) v₀
      (∀ (t : I) x, ‖v₀ (t,x)‖+1 ≤ P ∧
        ‖velocityJacobian v₀ (t,x)‖+1 ≤ P ∧ |γ₀ (t,x)|+1 ≤ P) →
      ∀ {κ δ Δmass : ℝ}, κmin ≤ κ → 0 ≤ δ → δ ≤ 1 → Δmass ≤ 1 →
      ∀ (s : SpaceTime → ℝ) (w : SpaceTime → Space), ContDiff ℝ 2 w →
      (∀ (t : I) x,
        conjugatingWeight a R x*‖w (t,x)‖ ≤ δ ∧
        conjugatingWeight a R x*‖fderiv ℝ w (t,x)‖ ≤ δ) →
      let c := c₀+s
      let v := v₀+w
      let γ := relativeMassResidual (fun z => (c z)⁻¹) v
      (∀ (t : I) x, |γ (t,x)-γ₀ (t,x)| ≤ Δmass) →
      Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ 2 →
      let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
      let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
      ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
        Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*
          lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  obtain ⟨R,hR,hUpper,radius⟩ := exists_manuscriptNewtonRadius_before_trials_with_existing_radii
    hP hT hd hD hC hCinv hκ (by rwa [abs_of_nonneg ha])
    hTcap hdcap hDcap hCcap hCinvCap hκcap hmcap hPrev hMean
  refine ⟨R,hR,hUpper,?_⟩
  intro c₀ v₀ hv₀ I γ₀ base κ δ Δmass κmin_le δ₀ δ₁ Δmass₁ s w hw correction
    c v γ changeMass expMass
  have P₀ := zero_le_two.trans hP
  have weight (x : Space) : 1 ≤ conjugatingWeight a R x :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have point (t : I) (x : Space) :
      ‖v (t,x)‖ ≤ P ∧ ‖velocityJacobian v (t,x)‖ ≤ P ∧ ‖γ (t,x)‖ ≤ P := by
    let z : SpaceTime := (t,x)
    obtain ⟨hw₁,hw₂⟩ := correction t x
    obtain ⟨hv,zJ,zγ⟩ := base t x
    have wSmall : ‖w z‖ ≤ 1 :=
      ((le_mul_of_one_le_left (norm_nonneg _) (weight x)).trans hw₁).trans δ₁
    have wDiff : DifferentiableAt ℝ w z := hw.differentiable (by norm_num) z
    have vDiff : DifferentiableAt ℝ v₀ z := hv₀.differentiable (by norm_num) z
    have wGrad : ‖fderiv ℝ w z‖ ≤ δ := (le_mul_of_one_le_left (norm_nonneg _) (weight x)).trans hw₂
    have wJacobi : ‖velocityJacobian w z‖ ≤ 1 := by
      apply opNorm_le_bound _ zero_le_one
      intro q
      rw [velocityJacobian_apply wDiff]
      exact ((fderiv ℝ w z).le_opNorm (0,q)).trans (by
        simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg q),one_mul] using
          mul_le_mul_of_nonneg_right (wGrad.trans δ₁) (norm_nonneg ((0,q) : SpaceTime)))
    have sumJacobi : velocityJacobian v z = velocityJacobian v₀ z+velocityJacobian w z := by
      apply ContinuousLinearMap.ext
      intro q
      change velocityJacobian (v₀+w) z q = (velocityJacobian v₀ z+velocityJacobian w z) q
      rw [velocityJacobian_apply (vDiff.add wDiff),add_apply,velocityJacobian_apply vDiff,
        velocityJacobian_apply wDiff]
      simp only [directional,fderiv_add vDiff wDiff,add_apply]
    refine ⟨(norm_add_le _ _).trans ((add_le_add le_rfl wSmall).trans hv),?_,?_⟩
    · rw [show (t.val,x) = z from rfl,sumJacobi]
      exact (norm_add_le _ _).trans ((add_le_add le_rfl wJacobi).trans zJ)
    · rw [Real.norm_eq_abs,show γ z = γ₀ z+(γ z-γ₀ z) by ring]
      exact (abs_add_le ..).trans
        ((add_le_add le_rfl ((changeMass t x).trans Δmass₁)).trans zγ)
  have all : ∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ P ∧ ‖velocityJacobian v z‖ ≤ P ∧ ‖γ z‖ ≤ P :=
    ae_slab_of_forall_interior fun z hz => point ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2
  exact radius c v κ κmin_le (all.mono fun _ h => h.1) (all.mono fun _ h => h.2.1)
    (lpNorm_top_le_of_ae_norm_le P₀ (all.mono fun _ h => h.2.1))
    (lpNorm_top_le_of_ae_norm_le P₀ (all.mono fun _ h => h.2.2)) (expMass.trans hP)

theorem exists_preparedPacket_radius_before_weighted_trials
    {P T d D C Cinv κmin a Rprev Rmean : ℝ}
    (hP : 2 ≤ P) (hT : 0 ≤ T) (hd : 0 < d) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hCinv : 0 ≤ Cinv) (hκ : 0 < κmin)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hTcap : T ≤ P) (hdcap : d⁻¹ ≤ P) (hDcap : D ≤ P) (hCcap : C ≤ P)
    (hCinvCap : Cinv ≤ P) (hκcap : κmin⁻¹ ≤ P) (hmcap : massEstimateConstant ≤ P)
    (hPrev : Rprev ≤ P^39) (hMean : Rmean ≤ P^39) :
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P^276 ∧
      ∀ (c₀ : SpaceTime → ℝ) (v₀ : SpaceTime → Space), ContDiff ℝ 2 v₀ →
      let I := Icc (0:ℝ) T
      let γ₀ := relativeMassResidual (fun z => (c₀ z)⁻¹) v₀
      (∀ (t : I) x, ‖v₀ (t,x)‖+1 ≤ P ∧
        ‖velocityJacobian v₀ (t,x)‖+1 ≤ P ∧ |γ₀ (t,x)|+1 ≤ P) →
      ∀ {κ δ Δmass : ℝ}, κmin ≤ κ → 0 ≤ δ → δ ≤ 1 → Δmass ≤ 1 →
      ∀ (s : SpaceTime → ℝ) (w : SpaceTime → Space), ContDiff ℝ 2 w →
      (∀ (t : I) x,
        conjugatingWeight a R x*‖w (t,x)‖ ≤ δ ∧
        conjugatingWeight a R x*‖fderiv ℝ w (t,x)‖ ≤ δ) →
      let c := c₀+s
      let v := v₀+w
      let γ := relativeMassResidual (fun z => (c z)⁻¹) v
      (∀ (t : I) x, |γ (t,x)-γ₀ (t,x)| ≤ Δmass) →
      Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ 2 →
      let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
      let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
      ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
        Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*
          lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  have hPow : P^39 ≤ P^276 := pow_le_pow_right₀ (one_le_two.trans hP) (by decide)
  exact exists_preparedPacket_radius_before_weighted_trials_with_existing_radii
    hP hT hd hD hC hCinv hκ ha ha' hTcap hdcap hDcap hCcap hCinvCap hκcap hmcap
    (hPrev.trans hPow) (hMean.trans hPow)

end ChaplyginBlowup.Acoustic

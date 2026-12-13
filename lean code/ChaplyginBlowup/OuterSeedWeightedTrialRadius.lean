import ChaplyginBlowup.OuterSharpSeedPhysicalRadius
import ChaplyginBlowup.AcousticMassTransport

/-! The radius selected from the seed's Mach grades pays the same two
quarter-margins on every weighted Newton trial. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

set_option maxHeartbeats 5500000 in
theorem exists_seed_weighted_trial_radius_at_mach
    {d D C Cinv κmin Av : ℝ}
    (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C) (hi : 0 ≤ Cinv)
    (hκ : 0 < κmin) (hAv : 0 ≤ Av) (k : ℕ) :
    ∃ Xmin : ℝ, 2 ≤ Xmin ∧ ∀ {X μ T a : ℝ}, Xmin ≤ X → 0 < μ → μ ≤ 1 →
    0 ≤ T → T ≤ 6/μ → 1 < a → a ≤ (3:ℝ)/2 →
    let R := μ⁻¹*X^(3*k+1)
    let I := Icc (0:ℝ) T
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    max (max 1 T) (2+(Av+1)*(1+T)) ≤ R ∧
    ∀ (c₀ : SpaceTime → ℝ) (v₀ : SpaceTime → Space),
    let γ₀ := relativeMassResidual (fun z => (c₀ z)⁻¹) v₀
    ContDiff ℝ 2 v₀ →
    (∀ z ∈ O, ‖v₀ z‖ ≤ Av*μ ∧ ‖velocityJacobian v₀ z‖ ≤ (Av*μ)*X^k) →
    ∀ {κ M H δ : ℝ}, κmin ≤ κ → 0 ≤ M → 0 ≤ H → 0 ≤ δ → δ ≤ μ →
    (∀ z ∈ O, |γ₀ z| ≤ M) → T*(M+H*δ) ≤ Av+1 →
    ∀ (s : SpaceTime → ℝ) (w : SpaceTime → Space), ContDiff ℝ 2 w →
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      let χ := conjugatingWeight a R x
      χ*‖w z‖ ≤ δ ∧ χ*‖fderiv ℝ w z‖ ≤ δ) →
    let c := c₀+s
    let v := v₀+w
    let γ := relativeMassResidual (fun z => (c z)⁻¹) v
    (∀ (t : I) x, |γ (t,x)-γ₀ (t,x)| ≤ H*δ) →
    Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ 2 →
    let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
    ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
      Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*
        lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  obtain ⟨Xmin,base,radius⟩ := exists_seed_radius_at_physical_mach_power hd hD hC hi hκ
    (E := 2) (by norm_num) (add_nonneg hAv zero_le_one) k
  refine ⟨Xmin,base,?_⟩
  intro X μ T a hx hμ hu hT hTime ha ha' R I O
  have ha₀ := zero_le_one.trans ha.le
  obtain ⟨cover,pay⟩ := radius hx hμ hu hT hTime (by rwa [abs_of_nonneg ha₀])
  refine ⟨cover,?_⟩
  intro c₀ v₀ γ₀ hv₀ bv κ M H δ hk hM hH hδ δμ oldMass budget s w hw correction c v γ hGamma hExp
  have x1 := one_le_two.trans (base.trans hx)
  have pow1 : 1 ≤ X^k := one_le_pow₀ x1
  have point (z : SpaceTime) (hz : z ∈ O) :
      ‖v z‖ ≤ (Av+1)*μ ∧ ‖velocityJacobian v z‖ ≤ ((Av+1)*μ)*X^k := by
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    have hχ : 1 ≤ conjugatingWeight a R z.2 := by
      unfold conjugatingWeight
      exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    obtain ⟨hW,hDW⟩ := correction t z.2
    have hW₀ : ‖w z‖ ≤ δ := (le_mul_of_one_le_left (norm_nonneg _) hχ).trans hW
    have hDW₀ : ‖fderiv ℝ w z‖ ≤ δ := (le_mul_of_one_le_left (norm_nonneg _) hχ).trans hDW
    have wDiff := hw.differentiable (by norm_num) z
    have vDiff := hv₀.differentiable (by norm_num) z
    have sum : velocityJacobian v z = velocityJacobian v₀ z+velocityJacobian w z := by
      apply ContinuousLinearMap.ext
      intro p
      change velocityJacobian (v₀+w) z p = (velocityJacobian v₀ z+velocityJacobian w z) p
      rw [velocityJacobian_apply (vDiff.add wDiff),add_apply,velocityJacobian_apply vDiff,
        velocityJacobian_apply wDiff]
      simp only [directional,fderiv_add vDiff wDiff,add_apply]
    have wJac : ‖velocityJacobian w z‖ ≤ δ := by
      apply opNorm_le_bound _ hδ
      intro p
      rw [velocityJacobian_apply wDiff]
      exact ((fderiv ℝ w z).le_opNorm (0,p)).trans (by
        simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg p)] using
          mul_le_mul_of_nonneg_right hDW₀ (norm_nonneg ((0,p) : SpaceTime)))
    constructor
    · change ‖v₀ z+w z‖ ≤ _
      exact ((norm_add_le _ _).trans (add_le_add (bv z hz).1 (hW₀.trans δμ))).trans_eq (by ring)
    · rw [sum]
      exact ((norm_add_le _ _).trans (add_le_add (bv z hz).2
        (wJac.trans (δμ.trans (le_mul_of_one_le_right hμ.le pow1))))).trans_eq (by ring)
  have gammaBound : ∀ᵐ z ∂slabVolume T, ‖γ z‖ ≤ M+H*δ := ae_slab_of_forall_interior fun z hz => by
    have ht : z.1 ∈ I := Ioo_subset_Icc_self hz.1
    rw [Real.norm_eq_abs,show γ z = (γ z-γ₀ z)+γ₀ z from (sub_add_cancel _ _).symm]
    exact ((abs_add_le ..).trans (add_le_add (hGamma ⟨z.1,ht⟩ z.2) (oldMass z hz))).trans_eq (add_comm _ _)
  have lp : lpNorm γ ⊤ (slabVolume T) ≤ M+H*δ := by
    by_cases meas : AEStronglyMeasurable γ (slabVolume T)
    · simpa only [lpNorm,if_pos meas,eLpNorm_exponent_top,ENNReal.toReal_ofReal
        (add_nonneg hM (mul_nonneg hH hδ))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound gammaBound)
    · rw [lpNorm_of_not_aestronglyMeasurable meas]
      positivity
  exact pay c v κ hk (ae_slab_of_forall_interior fun z hz => (point z hz).1)
    (ae_slab_of_forall_interior fun z hz => (point z hz).2)
    ((mul_le_mul_of_nonneg_left lp hT).trans budget) hExp

end ChaplyginBlowup.Seed

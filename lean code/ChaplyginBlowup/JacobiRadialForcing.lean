import ChaplyginBlowup.JacobiOrdinaryKinematics
import ChaplyginBlowup.AcousticRadialFeedback

/-! The two physical displacement terms have different radial source
costs. The first uses the L² radial envelope and the second its square. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Dyadic

theorem slabVolume_le_massMeasure {T c : ℝ} {ρ : SpaceTime → ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ z ∂slabVolume T, c ≤ ρ z) :
    slabVolume T ≤ ENNReal.ofReal (c⁻¹) • slabMassMeasure T ρ := by
  rw [slabMassMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := slabVolume T)]
  apply withDensity_mono
  filter_upwards [hLower] with z hz
  change 1 ≤ ENNReal.ofReal (c⁻¹)*ENNReal.ofReal (ρ z)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hc).mpr (by simpa using hz))

set_option maxHeartbeats 5300000 in
theorem PhysicalJacobiKinematics.radial_force_bound {T c : ℝ} {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} {η dη : TimeL2 T SpatialL2} {u : MassSlabL2 T ρ}
    (Z : PhysicalJacobiKinematics X v ρ η dη u)
    (hc : 0 < c) (hρm : AEMeasurable ρ (slabVolume T))
    (hLower : ∀ᵐ z ∂slabVolume T, c ≤ ρ z)
    {B : ℝ → ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hB : ∀ r ∈ Ioi 0, 0 ≤ B r) (hMono : AntitoneOn B (Ioi 0))
    (hAm : AEStronglyMeasurable A (slabVolume T))
    (hVm : AEStronglyMeasurable (velocityJacobian v) (slabVolume T))
    (hA : ∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖A z‖ ≤ B ‖z.2‖)
    (hM : ∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖velocityJacobian v z‖ ≤ B ‖z.2‖) :
    let τ := timeMeasure T
    let C := (2:ℝ≥0∞)^((2:ℝ)⁻¹) * (ENNReal.ofReal (c⁻¹))^((2:ℝ)⁻¹)
    sourceNorm τ (fun z => A z (u z)) ≤ C * (
      eLpNorm B 2 (volume.restrict (Ioi 0))*‖dη‖ₑ +
      eLpNorm (fun r => B r^2) 2 (volume.restrict (Ioi 0))*‖η‖ₑ) := by
  intro τ C
  let μ := slabMassMeasure T ρ
  let ν := slabVolume T
  have hν : ν = τ.prod (volume : Measure Space) := slabVolume_eq_prod T
  have hAC : ν ≪ μ := withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp_aemeasurable hρm)
    (hLower.mono fun _ hz => (ENNReal.ofReal_pos.mpr (hc.trans_le hz)).ne')
  have hCompare (w : MassSlabL2 T ρ) :
      eLpNorm (w : SpaceTime → Space) 2 (τ.prod volume) ≤
        (ENNReal.ofReal (c⁻¹))^((2:ℝ)⁻¹) * ‖w‖ₑ := by
    rw [← hν]
    have h := eLpNorm_mono_measure (p := 2) (w : SpaceTime → Space)
      (slabVolume_le_massMeasure hc hLower)
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num),← Lp.enorm_def] at h
    simpa only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_inv,ENNReal.toReal_ofNat,one_div,smul_eq_mul] using h
  let F (z : SpaceTime) := A z (Z.Dξ z)
  let G (z : SpaceTime) := -(A z (velocityJacobian v z (Z.ξ z)))
  have hEval : Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hF : AEStronglyMeasurable F (τ.prod volume) := by
    rw [← hν]
    exact hEval.comp_aestronglyMeasurable
      (hAm.prodMk ((Lp.aestronglyMeasurable Z.Dξ).mono_ac hAC))
  have hG : AEStronglyMeasurable G (τ.prod volume) := by
    rw [← hν]
    have hVξ : AEStronglyMeasurable (fun z => velocityJacobian v z (Z.ξ z)) ν :=
      hEval.comp_aestronglyMeasurable (hVm.prodMk ((Lp.aestronglyMeasurable Z.ξ).mono_ac hAC))
    exact (hEval.comp_aestronglyMeasurable (hAm.prodMk hVξ)).neg
  have hEq : (fun z => A z (u z)) =ᵐ[τ.prod volume] F+G := by
    rw [← hν]
    filter_upwards [hAC.ae_le Z.velocity_ae] with z hz
    change A z (u z) = A z (Z.Dξ z) - A z (velocityJacobian v z (Z.ξ z))
    rw [hz,map_sub]
  have hBound₁ : ∀ᵐ z ∂τ.prod volume, 0 < ‖z.2‖ → ‖F z‖ ≤ B ‖z.2‖*‖Z.Dξ z‖ := by
    rw [← hν]
    exact hA.mono (fun z hz hp => (A z).le_of_opNorm_le (hz hp) (Z.Dξ z))
  have hBound₂ : ∀ᵐ z ∂τ.prod volume, 0 < ‖z.2‖ →
      ‖G z‖ ≤ (B ‖z.2‖)^2*‖Z.ξ z‖ := by
    rw [← hν]
    filter_upwards [hA,hM] with z ha hm hz
    have hp := hB _ hz
    calc
      ‖G z‖ ≤ B ‖z.2‖*‖velocityJacobian v z (Z.ξ z)‖ := by
        rw [show G z = -(A z (velocityJacobian v z (Z.ξ z))) from rfl,norm_neg]
        exact (A z).le_of_opNorm_le (ha hz) _
      _ ≤ B ‖z.2‖*(B ‖z.2‖*‖Z.ξ z‖) :=
        mul_le_mul_of_nonneg_left ((velocityJacobian v z).le_of_opNorm_le (hm hz) _) hp
      _ = _ := by ring
  have hB₂ : AntitoneOn (fun r => B r^2) (Ioi 0) := by
    intro r hr s hs hrs
    exact pow_le_pow_left₀ (hB _ hs) (hMono hr hs hrs) 2
  have hCost₁ := (envelope_multipliers τ hMono hB hBound₁).2.1.trans
    (mul_le_mul_right (hCompare Z.Dξ) _)
  have hCost₂ := (envelope_multipliers τ hB₂ (fun r _ => sq_nonneg (B r)) hBound₂).2.1.trans
    (mul_le_mul_right (hCompare Z.ξ) _)
  have hd : ‖Z.Dξ‖ₑ = ‖dη‖ₑ := enorm_eq_iff_norm_eq.mpr Z.Dξ_norm
  have hx : ‖Z.ξ‖ₑ = ‖η‖ₑ := enorm_eq_iff_norm_eq.mpr Z.ξ_norm
  rw [hd] at hCost₁
  rw [hx] at hCost₂
  have hCollapse : sourceNorm τ (fun z => A z (u z)) = sourceNorm τ (F+G) := by
    unfold sourceNorm shellL2
    apply tsum_congr
    intro j
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hEq)]
  rw [hCollapse]
  apply (sourceNorm_add_on_slab τ hF hG).trans
  calc
    _ ≤ _ := add_le_add hCost₁ hCost₂
    _ = _ := by
      unfold C
      rw [mul_add]
      congr 1 <;> ac_rfl

end ChaplyginBlowup.Acoustic

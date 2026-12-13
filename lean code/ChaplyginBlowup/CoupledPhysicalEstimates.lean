import ChaplyginBlowup.CoupledPhysicalContraction
import ChaplyginBlowup.CoupledInverseBound

/-!
For the actual coupled response the ordinary part of the acoustic source
is the physical forcing, and the Jacobi part is estimated in the radial
dual energy norm. This keeps the uniform estimate independent of the
pointwise maximum of the velocity gradient.
-/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Dyadic

theorem coupledVelocityCoefficient_norm_le (v : SpaceTime → Space) (γ : SpaceTime → ℝ)
    (z : SpaceTime) :
    ‖velocityJacobian v z+velocityJacobian v z-(γ z/2) • (1:Space →L[ℝ] Space)-
      (γ z/2) • (1:Space →L[ℝ] Space)‖ ≤ 2*‖velocityJacobian v z‖+|γ z| := by
  let A := velocityJacobian v z
  let E := (γ z/2) • (1:Space →L[ℝ] Space)
  have he : ‖E‖ ≤ |γ z|/2 := by
    have hId : ‖(1:Space →L[ℝ] Space)‖ ≤ 1 := norm_id_le
    rw [show ‖E‖ = |γ z|/2 * ‖(1:Space →L[ℝ] Space)‖ by
      simp only [E,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hId (show 0 ≤ |γ z|/2 by positivity)
  change ‖A+A-E-E‖ ≤ 2*‖A‖+|γ z|
  calc
    ‖A+A-E-E‖ ≤ ‖A+A‖+‖E+E‖ := by rw [sub_sub]; exact norm_sub_le _ _
    _ ≤ (‖A‖+‖A‖)+(|γ z|/2+|γ z|/2) :=
      add_le_add (norm_add_le _ _) ((norm_add_le _ _).trans (add_le_add he he))
    _ = _ := by ring

set_option maxHeartbeats 11500000 in
theorem AcousticDriveSolution.mixedCost_of_jacobiKinematics {T a : ℝ} {hT : 0 < T}
    (ha : 0 < a) {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hc : Measurable c) {B : ℝ → ℝ} (hB : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hMono : AntitoneOn B (Ioi 0)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let r := volume.restrict (Ioi (0:ℝ))
    let A (z : SpaceTime) := velocityJacobian v z+velocityJacobian v z -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space) -
      (relativeMassResidual ρ v z/2) • (1:Space →L[ℝ] Space)
    (∀ᵐ z ∂slabVolume T, a ≤ ρ z) →
    MemLp A ⊤ σ →
    AEStronglyMeasurable (velocityJacobian v) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖A z‖ ≤ B ‖z.2‖ ∧ ‖velocityJacobian v z‖ ≤ B ‖z.2‖) →
    ∀ (f : SlabEnergy T) (F u : MassSlabL2 T ρ) {ξ dξ : TimeL2 T SpatialL2},
      (F : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] (fun z => (f z).snd) →
      PhysicalJacobiKinematics X v ρ ξ dξ u →
      ∀ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst)
        (ordinaryJacobiPressureForcing v ρ 0 F u),
      ∀ (C P : ℝ≥0∞),
      (∀ J : SpaceTime → Space, MemLp J 2 σ →
        ∀ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(f z).fst) (fun z => (f z).snd+J z),
        (⨆ t : Icc 0 T, Y.state.kineticSliceNorm t)+localEnergy τ Y.state.size ≤
          C*((1+P)*(ENNReal.ofReal T)^(1/2:ℝ)*‖f‖ₑ+P*sourceNorm τ J)) →
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy τ Z.state.size ≤
        C*((1+P)*(ENNReal.ofReal T)^(1/2:ℝ)*‖f‖ₑ +
          (P*((2:ℝ≥0∞)^((2:ℝ)⁻¹)*(ENNReal.ofReal (a⁻¹))^((2:ℝ)⁻¹)))*
          (eLpNorm B 2 r*‖dξ‖ₑ+eLpNorm (fun t => B t^2) 2 r*‖ξ‖ₑ)) := by
  intro ρ τ σ r A hLower hA hDv hEnv f F u ξ dξ hF hKin Z C P hSound
  have hVolume : slabVolume T = σ := slabVolume_eq_prod T
  have hVol := slabVolume_le_massMeasure ha hLower
  rw [hVolume] at hVol
  have hAc : σ ≪ slabMassMeasure T ρ := Measure.absolutelyContinuous_of_le_smul hVol
  have hU : MemLp (u : SpaceTime → Space) 2 σ :=
    ((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).mono_measure hVol
  let J (z : SpaceTime) := -A z (u z)
  have hJ : MemLp J 2 σ := (momentum_clm_memLp hA hU).neg
  have hRhs : ordinaryJacobiPressureForcing v ρ 0 F u =ᵐ[σ] (fun z => (f z).snd+J z) := by
    filter_upwards [hAc.ae_le hF] with z hz
    have hZero : ((0 : SpaceTime → ℝ) z) • (1 : Space →L[ℝ] Space) = 0 := by
      ext1 x
      change ((0 : SpaceTime → ℝ) z) • x = (0 : Space)
      simp only [Pi.zero_apply,zero_smul]
    rw [ordinaryJacobiPressureForcing,hz,hZero,add_zero]
    dsimp only [J,A]
    rw [← sub_eq_add_neg,sub_sub]
  let Y := Z.congr_rhs EventuallyEq.rfl hRhs
  have h₁ : ∀ᵐ z ∂slabVolume T, 0 < ‖z.2‖ → ‖(-A) z‖ ≤ B ‖z.2‖ := by
    filter_upwards [hEnv] with z hz hp
    simpa only [Pi.neg_apply,norm_neg] using (hz hp).1
  have h₂ := hEnv.mono fun z hz hp => (hz hp).2
  have hAm : AEStronglyMeasurable (-A) (slabVolume T) := by
    rw [hVolume]
    exact hA.1.neg
  have hJCost := hKin.radial_force_bound ha hc.inv.aemeasurable hLower hB hMono hAm hDv h₁ h₂
  have h := hSound J hJ Y
  change (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy τ Z.state.size ≤
    C*((1+P)*(ENNReal.ofReal T)^(1/2:ℝ)*‖f‖ₑ+P*sourceNorm τ J) at h
  exact (h.trans (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hJCost)))).trans_eq
    (by simp only [r,mul_assoc])

end ChaplyginBlowup.Acoustic

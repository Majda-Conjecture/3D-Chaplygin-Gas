import ChaplyginBlowup.SoundProfileExpansion
import ChaplyginBlowup.ProfileAngularPrimitive

/-! The first longitudinal profile cancels exactly the slow residual
of the transverse packet, with the original Chaplygin coefficients. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def firstAcousticDrive (v : SpaceTime → Space) (c : SpaceTime → ℝ) (a : SpaceTime → Space)
    (m : Space) (z : SpaceTime) : SoundState :=
  ((2*⟪m,velocityJacobian v z (a z)⟫/‖m‖^2) • m,
    fderiv ℝ c z (0,a z)-c z*spatialDivergence a z)

set_option maxHeartbeats 4200000 in
theorem soundLinearization_transverse_profile
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} {a : SpaceTime → Space} {m : Space} {z : SpaceTime}
    (ha : DifferentiableAt ℝ a z)
    (hAmp : materialDerivative v a z+velocityJacobian v z (a z) = (firstAcousticDrive v c a m z).fst)
    (r : ℝ) :
    soundLinearization v c (fun y => r • a y) 0 z = r • firstAcousticDrive v c a m z := by
  let b (y : SpaceTime) := r • a y
  have hb : DifferentiableAt ℝ b z := (ha.hasFDerivAt.const_smul r).differentiableAt
  have hd : fderiv ℝ b z = r • fderiv ℝ a z := (ha.hasFDerivAt.const_smul r).fderiv
  have hD : materialDerivative v b z = r • materialDerivative v a z := by
    change fderiv ℝ b z (1,v z) = r • fderiv ℝ a z (1,v z)
    rw [hd,smul_apply]
  have hDiv : spatialDivergence b z = r*spatialDivergence a z := by
    change divergence (fun x => b (z.1,x)) z.2 =
      r*divergence (fun x => a (z.1,x)) z.2
    rw [divergence_spatial_eq hb,divergence_spatial_eq ha,hd]
    simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  have hZero : spatialGradient (fun y => c y*(0:SpaceTime → ℝ) y) z = 0 := by
    rw [show (fun y => c y*(0:SpaceTime → ℝ) y) = (fun _ : SpaceTime => (0:ℝ)) from
      funext fun y => mul_zero (c y)]
    apply ext_inner_right ℝ
    intro e
    rw [spatialGradient_inner (differentiableAt_const _),inner_zero_left]
    simp
  have hMat : materialDerivative v (0:SpaceTime → ℝ) z = 0 := by
    change fderiv ℝ (fun _ : SpaceTime => (0:ℝ)) z (1,v z) = 0
    simp
  apply Prod.ext
  · change materialDerivative v b z+velocityJacobian v z (b z)-
      spatialGradient (fun y => c y*(0:SpaceTime → ℝ) y) z =
        r • (firstAcousticDrive v c a m z).fst
    rw [hZero,sub_zero,hD,show b z = r • a z from rfl,map_smul,← smul_add,hAmp]
  · change materialDerivative v (0:SpaceTime → ℝ) z+fderiv ℝ c z (0,b z)-
      c z*spatialDivergence b z-(0:ℝ)*spatialDivergence v z =
        r*(fderiv ℝ c z (0,a z)-c z*spatialDivergence a z)
    have he : ((0,b z):SpaceTime) = r • ((0,a z):SpaceTime) := by simp [b]
    rw [hMat,zero_add,zero_mul,sub_zero,he,map_smul,smul_eq_mul,hDiv]
    ring

private theorem firstAcousticDrive_longitudinal_inverse {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {a : SpaceTime → Space} {m : Space} {z : SpaceTime} (hc : c z ≠ 0) (hm : m ≠ 0) :
    -(c z) • soundExchange m (phaseAcousticInverse (c z) m (firstAcousticDrive v c a m z)) =
      firstAcousticDrive v c a m z := by
  rw [soundFast_acousticInverse hc hm]
  let d := 2*⟪m,velocityJacobian v z (a z)⟫/‖m‖^2
  apply Prod.ext
  · change (⟪m,d • m⟫ / ‖m‖^2) • m = d • m
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hm))]
  · rfl

private theorem soundExchange_smul (m : Space) (r : ℝ) (w : SoundState) :
    soundExchange m (r • w) = r • soundExchange m w := by
  apply Prod.ext
  · simp only [soundExchange,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_smul]
  · simp only [soundExchange,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]

set_option maxHeartbeats 5300000 in
theorem firstAcousticProfile_cancels
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} {a : SpaceTime → Space} {m : Space} {z : SpaceTime}
    (ha : DifferentiableAt ℝ a z) (hc : c z ≠ 0) (hm : m ≠ 0)
    (hAmp : materialDerivative v a z+velocityJacobian v z (a z) = (firstAcousticDrive v c a m z).fst)
    (P : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (θ : ℝ) :
    let F := firstAcousticDrive v c a m z
    let A := phaseAcousticInverse (c z) m F
    let profile : ℝ → SoundState := fun t => -(Angle.normalizedPrimitive P f t) • A
    HasDerivAt profile (-(f θ) • A) θ ∧
      soundLinearization v c (fun y => f θ • a y) 0 z +
        (-(c z)) • soundExchange m (deriv profile θ) = 0 := by
  intro F A profile
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  have hD : HasDerivAt profile (-(f θ) • A) θ :=
    L.hasFDerivAt.comp_hasDerivAt θ (Angle.normalizedPrimitive_hasDerivAt P hf θ).neg
  have hLin := soundLinearization_transverse_profile ha hAmp (f θ)
  let g := -(c z)
  have he : g • soundExchange m A = F := firstAcousticDrive_longitudinal_inverse hc hm
  refine ⟨hD,?_⟩
  change soundLinearization v c (fun y => f θ • a y) 0 z+g • soundExchange m (deriv profile θ) = 0
  rw [hLin,hD.deriv,soundExchange_smul,smul_comm g (-(f θ)),he,neg_smul,add_neg_cancel]

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.SoundFirstAcousticProfile
import ChaplyginBlowup.SoundProfileAcousticTransverseBudget
import ChaplyginBlowup.SoundProfileAcousticProjectionOnLabels
import ChaplyginBlowup.SoundLongitudinalProfile

/-! The first acoustic source factors into the initial angular profile
and a coefficient with purely spatial derivatives. This is the closed
slice version of the source of the second profile in the supplement. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray

/-- The coefficient of the leading angular profile in the actual acoustic source. -/
def closedFirstAcousticDrive (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (b a : SpaceTime → Space) (z : SpaceTime) : SoundState :=
  ((2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (a z)),
    fderiv ℝ (fun x => c (z.1,x)) z.2 (a z)-c z*spatialDivergence a z)

set_option maxHeartbeats 8000000 in
theorem closedFirstAcousticDrive_readout {T : ℝ}
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (b a : SpaceTime → Space) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1)
      (closedProfileAcousticTransverseInput T Z κ z)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    EqOn R (fun w => f w.2 • closedFirstAcousticDrive v c b a w.1) Ω := by
  intro I S Ω Z κ R hv hc ha
  have hκ : ContDiffOn ℝ ∞ κ Ω :=
    ((hf.comp contDiff_snd).contDiffOn).smul (ha.comp contDiff_fst.contDiffOn (fun _ h => h.1))
  rintro ⟨⟨s,x⟩,β⟩ hw
  let t : I := ⟨s,hw.1.1⟩
  let z : SpaceTime := (t,x)
  have hPath : ContDiff ℝ ∞ (fun y : Space => ((t:ℝ),y)) := contDiff_const.prodMk contDiff_id
  have haX : Differentiable ℝ (fun y : Space => a (t,y)) := differentiableOn_univ.mp
    ((ha.differentiableOn (by simp)).comp (hPath.differentiable (by simp)).differentiableOn
      (fun y _ => ⟨t.property,mem_univ y⟩))
  have hD : fderiv ℝ (fun y : Space => f β • a (t,y)) x =
      f β • fderiv ℝ (fun y : Space => a (t,y)) x :=
    ((haX x).hasFDerivAt.const_smul (f β)).fderiv
  have hDiv : spatialDivergence (fun w => κ (w,β)) z = f β*spatialDivergence a z := by
    change divergence (fun y : Space => f β • a (t,y)) x = f β*divergence (fun y : Space => a (t,y)) x
    unfold divergence
    rw [hD]
    simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  change profileAcousticPhaseProjection (b z) (closedProfileAcousticTransverseInput T Z κ (z,β)) =
    f β • closedFirstAcousticDrive v c b a z
  rw [closedProfileAcousticTransverseInput_eq_closedSlice v c κ hv hc hκ t x β]
  apply Prod.ext
  · change phaseLongitudinal (b z) ((2:ℝ) • velocityJacobian v z (f β • a z)) =
      f β • ((2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (a z)))
    rw [map_smul,map_smul,map_smul,smul_comm (2:ℝ) (f β)]
  · change fderiv ℝ (fun y => c (t,y)) x (f β • a z)-c z*spatialDivergence (fun w => κ (w,β)) z =
      f β*(fderiv ℝ (fun y => c (t,y)) x (a z)-c z*spatialDivergence a z)
    rw [hDiv,map_smul,smul_eq_mul]
    ring

private theorem normalizedPrimitive_smul_soundState (p : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (D : SoundState) (θ : ℝ) :
    normalizedPrimitive p (fun β => f β • D) θ = normalizedPrimitive p f θ • D := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight D
  let H (r : ℝ) := ∫ s in 0..r, f s
  have hH : Continuous H := continuous_iff_continuousAt.2 fun r =>
    ((hf.integral_hasStrictDerivAt 0 r).hasDerivAt).continuousAt
  have hInt (r : ℝ) : (∫ s in 0..r, f s • D) = L (H r) :=
    L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)
  change (∫ s in 0..θ, f s • D)-p⁻¹ • (∫ r in 0..p, ∫ s in 0..r, f s • D) =
    L (H θ-p⁻¹ • (∫ r in 0..p, H r))
  simp_rw [hInt]
  rw [L.intervalIntegral_comp_comm (hH.intervalIntegrable _ _),map_sub,map_smul]

set_option maxHeartbeats 7000000 in
theorem closedFirstLongitudinalProfile_eq_angularPrimitive {T p : ℝ}
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (b a : SpaceTime → Space) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1)
      (closedProfileAcousticTransverseInput T Z κ z)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ∀ z ∈ S, ∀ θ,
      longitudinalProfile p (c z) (b z) (fun β => R (z,β)) θ =
        -(normalizedPrimitive p f θ) • phaseAcousticInverse (c z) (b z) (closedFirstAcousticDrive v c b a z) := by
  intro I S Z κ R hv hc ha z hz θ
  have hRead : (fun β => R (z,β)) = fun β => f β • closedFirstAcousticDrive v c b a z :=
    funext fun β => closedFirstAcousticDrive_readout (T := T) v c b a f hf hv hc ha ⟨hz,mem_univ β⟩
  rw [hRead,longitudinalProfile_eq,normalizedPrimitive_smul_soundState p hf.continuous]
  let ρ := normalizedPrimitive p f θ
  let D := closedFirstAcousticDrive v c b a z
  change -phaseAcousticInverse (c z) (b z) (ρ • D) = (-ρ) • phaseAcousticInverse (c z) (b z) D
  apply Prod.ext
  · simp only [phaseAcousticInverse,Prod.fst_neg,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
      neg_smul,smul_smul]
    congr 1
    ring
  · simp only [phaseAcousticInverse,Prod.snd_neg,Prod.smul_snd,Prod.smul_fst,
      real_inner_smul_right,smul_eq_mul]
    ring

end ChaplyginBlowup.Acoustic

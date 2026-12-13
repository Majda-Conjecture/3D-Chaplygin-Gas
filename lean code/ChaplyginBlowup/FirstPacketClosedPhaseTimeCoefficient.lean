import ChaplyginBlowup.OuterSeedFirstRayPhysicalFlow
import ChaplyginBlowup.ProfileGeometryTotalJetReadout

/-! The phase time coefficient belongs to the original particle flow.
The transport equation includes both closed time faces, and its mixed
derivative estimate keeps the same total derivative grade. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Read the actual phase time derivative from its material equation. -/
theorem FirstOuterRayPhysicalFlow.closed_phase_time_coefficient
    {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (m₀ : Space) :
    let slab := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let φ (z : SpaceTime) := innerSL ℝ m₀ (Y z)
    let normal (z : SpaceTime) := (velocityJacobian Y z).adjoint m₀
    let ψ (z : SpaceTime) := -⟪normal z,v z⟫_ℝ
    ContDiffOn ℝ ∞ ψ slab ∧
      EqOn (fun z => fderivWithin ℝ φ slab z (1,0)) ψ slab := by
  intro slab Y φ normal ψ
  obtain ⟨hφ,hm,_,hGradient,_,hMaterial,_⟩ := ray.closed_material_phase m₀
  refine ⟨(hm.inner (𝕜 := ℝ) ray.smooth_velocity).neg,?_⟩
  intro z hz
  have hSpace : fderivWithin ℝ φ slab z (0,v z) = ⟪normal z,v z⟫_ℝ := by
    calc
      _ = fderiv ℝ (fun x => φ (z.1,x)) z.2 (v z) :=
        (congrArg (fun L : Space →L[ℝ] ℝ => L (v z))
          (fderiv_spaceSlice (hφ.differentiableOn (by simp)) hz.1 z.2)).symm
      _ = _ := by rw [(hGradient ⟨z.1,hz.1⟩ z.2).fderiv]; rfl
  have hSum : fderivWithin ℝ φ slab z (1,0)+⟪normal z,v z⟫_ℝ = 0 := by
    have h : fderivWithin ℝ φ slab z (1,v z) = 0 := hMaterial hz
    rwa [show ((1:ℝ),v z) = (1,0)+(0,v z) by simp,map_add,hSpace] at h
  exact add_eq_zero_iff_eq_neg.mp hSum

/-- The actual phase time coefficient uses the same total-order weight.
Only the finite time-order convolution enters its amplitude budget. -/
theorem FirstOuterRayPhysicalFlow.closed_phase_time_total_jets
    {μ S ℓ K A r H : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (m₀ : Space)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hH : 0 ≤ H) :
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let normal (z : SpaceTime) := (velocityJacobian Y z).adjoint m₀
    let ψ (z : SpaceTime) := -⟪normal z,v z⟫_ℝ
    ProfileTotalJetBound (S/μ) normal 2 0 A r (fun _ => H) →
    ProfileTotalJetBound (S/μ) v 2 0 A r (fun _ => H) →
    ProfileTotalJetBound (S/μ) ψ 2 0 A r (fun _ => 9*H^2) := by
  intro Y normal ψ hn hv
  have bound := hn.bilinear ray.time_pos (-((innerSL ℝ) : Space →L[ℝ] Space →L[ℝ] ℝ))
    (by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro y
      simpa only [neg_apply,innerSL_apply_apply,norm_neg,one_mul]
        using norm_inner_le_norm x y)
    hA hr (fun _ => hH) (fun _ => hH) (ray.closed_material_phase m₀).2.1
    ray.smooth_velocity hv
  refine bound.mono_budget hr ?_
  intro k hk
  calc
    _ = ((k:ℝ)+1)*(3*(H*H)) := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ 3*(3*(H*H)) := mul_le_mul_of_nonneg_right
      (show (k:ℝ)+1 ≤ 3 from by exact_mod_cast (show k+1 ≤ 3 from by omega)) (by positivity)
    _ = _ := by ring

end ChaplyginBlowup.Seed

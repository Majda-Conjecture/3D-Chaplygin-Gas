import ChaplyginBlowup.JointFromTimeDerivatives
import ChaplyginBlowup.LagrangianFlow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The joint C² regularity of the actual particle flow follows from its
first variation and path equation, on the same time interval. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff NNReal Topology

namespace ChaplyginBlowup.Acoustic

/-- The next joint derivative of the flow is obtained from the actual path
rate and the first spatial variation. The interval may straddle time zero. -/
theorem flow_contDiffOn_two_of_path_and_spatialVariation {a b : ℝ} (hab : a < b)
    {X v : SpaceTime → Space}
    (hX : ContDiffOn ℝ 1 X (Icc a b ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc a b ×ˢ (univ : Set Space)))
    (hJ : ContDiffOn ℝ 1 (velocityJacobian X) (Icc a b ×ˢ (univ : Set Space)))
    (hXs : ∀ t ∈ Icc a b, Differentiable ℝ (fun x => X (t,x)))
    (hPath : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => X (s,x))
      (v (t,X (t,x))) (Icc a b) t) :
    ContDiffOn ℝ 2 X (Icc a b ×ˢ (univ : Set Space)) := by
  let S := Icc a b ×ˢ (univ : Set Space)
  let V := v ∘ flowLift X
  let L := smulRightL ℝ SpaceTime Space (fst ℝ ℝ Space)
  let D (z : SpaceTime) := L (V z)+(velocityJacobian X z).comp (snd ℝ ℝ Space)
  have hLift : ContDiffOn ℝ 1 (flowLift X) S := contDiffOn_fst.prodMk hX
  have hMap : MapsTo (flowLift X) S S := fun z hz => ⟨hz.1,mem_univ (X z)⟩
  have hV : ContDiffOn ℝ 1 V S := hv.comp hLift hMap
  have hD : ContDiffOn ℝ 1 D S := (L.contDiff.comp_contDiffOn hV).add
    (hJ.clm_comp contDiffOn_const)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  change ContDiffOn ℝ ((1:ℕ∞ω)+1) X S
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS).mpr ⟨by simp,D,hD,?_⟩
  intro z hz
  exact hasFDerivWithinAt_of_time_and_space (X := fun t x => X (t,x)) (convex_Icc a b)
    hV.continuousOn hPath hz.1 ((hXs z.1 hz.1 z.2).hasFDerivAt)

/-- The Jacobian of an antilipschitz particle map is invertible. The same
constant controls the inverse Jacobian, by taking slopes along a line. -/
theorem jacobian_isUnit_of_antilipschitz {f : Space → Space} {a : Space}
    (hf : DifferentiableAt ℝ f a) {K : ℝ≥0} (hK : AntilipschitzWith K f) :
    IsUnit (fderiv ℝ f a) ∧ ‖Ring.inverse (fderiv ℝ f a)‖ ≤ K := by
  let D := fderiv ℝ f a
  have hNorm (u : Space) : ‖u‖ ≤ (K:ℝ)*‖D u‖ := by
    let g (r : ℝ) := f (a+r • u)
    have hLine : HasDerivAt (fun r : ℝ => a+r • u) u 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add a
    have hDer : HasDerivAt g (D u) 0 := by
      apply HasFDerivAt.comp_hasDerivAt _ _ hLine
      simpa only [zero_smul,add_zero] using hf.hasFDerivAt
    have hLimit := hDer.tendsto_slope.norm.const_mul (K:ℝ)
    have hPunctured : ∀ᶠ r in 𝓝[≠] (0:ℝ), r ≠ 0 := self_mem_nhdsWithin
    exact ge_of_tendsto hLimit (by
      filter_upwards [hPunctured] with r hr
      have h := (antilipschitzWith_iff_le_mul_dist.mp hK) (a+r • u) a
      rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul] at h
      have hg₀ : g 0 = f a := by simp only [g,zero_smul,add_zero]
      rw [← hg₀] at h
      change ‖r‖*‖u‖ ≤ (K:ℝ)*‖g r-g 0‖ at h
      rw [slope,sub_zero,norm_smul,norm_inv,← mul_assoc,mul_comm (K:ℝ) ‖r‖⁻¹,mul_assoc]
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hr)).mpr h)
  have hInjective : Function.Injective D := by
    intro x y h
    have hzero : D (x-y) = 0 := by rw [map_sub,h,sub_self]
    have hb := hNorm (x-y)
    rw [hzero,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at hb
    exact hb
  have hUnit : IsUnit D := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hInjective,LinearMap.injective_iff_surjective.mp hInjective⟩
  refine ⟨hUnit,opNorm_le_bound _ K.coe_nonneg fun x => ?_⟩
  have he : D (Ring.inverse D x) = x := by
    have hh := congrArg (fun A : Space →L[ℝ] Space => A x) (Ring.mul_inverse_cancel D hUnit)
    exact hh
  exact (hNorm (Ring.inverse D x)).trans_eq (by rw [he])

end ChaplyginBlowup.Acoustic

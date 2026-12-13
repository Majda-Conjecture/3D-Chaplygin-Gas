import ChaplyginBlowup.PacketHessianIncrementOnSeedClock
import ChaplyginBlowup.OuterClosedJointCoefficientExtension

/-! Recover the physical Jacobi coefficient of an exact closed solution
from its slow pressure Hessian on the original seed clock. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem SlowPacketHistoryCurvature.physical_enthalpy
    {μ T seedTime A : ℝ} {f : Flow}
    (slow : SlowPacketHistoryCurvature μ (μ*T) seedTime A 1 f)
    (hμ : 0 < μ) (hT : 0 ≤ T) (clock : μ*T ≤ seedTime) :
    ExactPacketEnthalpyBounds T (μ^2*A) (1/8) f := by
  obtain ⟨K,hK,paid,spatial⟩ := slow
  have htμ := mul_nonneg hμ.le hT
  have time : (μ^2*K)*T^2 ≤ 1 := calc
    _ = (μ*T)^2*K := by ring
    _ ≤ seedTime^2*K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htμ clock 2) hK
    _ ≤ 1 := paid
  have hπ : (8:ℝ) ≤ Real.pi^2 := (by norm_num : (8:ℝ) ≤ 3^2).trans
    (pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2)
  refine ⟨μ^2*K,mul_nonneg (sq_nonneg _) hK,?_,?_⟩
  · exact (div_le_div_of_nonneg_right time (sq_nonneg _)).trans (one_div_le_one_div_of_le (by norm_num) hπ)
  · intro t x H
    let τ : Icc (0:ℝ) (μ*T) := ⟨μ*t,mul_nonneg hμ.le t.2.1,mul_le_mul_of_nonneg_left t.2.2 hμ.le⟩
    have same : (τ:ℝ)/μ = (t:ℝ) := mul_div_cancel_left₀ _ hμ.ne'
    have eq : H = μ^2 • slowPressureSpatialHessian μ f (τ,x) := by
      rw [slowPressureSpatialHessian_eq_scaled,same,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hμ.ne'),one_smul]
    obtain ⟨absolute,signed⟩ := spatial τ x
    rw [eq,norm_smul,Real.norm_of_nonneg (sq_nonneg μ)]
    refine ⟨mul_le_mul_of_nonneg_left absolute (sq_nonneg μ),fun e => ?_⟩
    rw [smul_apply,real_inner_smul_left,mul_assoc]
    exact mul_le_mul_of_nonneg_left (signed e) (sq_nonneg μ)

/-- The exact equations annihilate both residuals, including their
one-sided time traces. Thus the same signed Hessian controls every
shorter physical Jacobi problem. -/
theorem SlowPacketHistoryCurvature.physical_curvature_on_exact_solution
    {μ T seedTime A : ℝ} {f : Flow}
    (slow : SlowPacketHistoryCurvature μ (μ*T) seedTime A 1 f)
    (hμ : 0 < μ) (clock : μ*T ≤ seedTime) (solves : SolvesOn f T)
    (smooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (f.v w.1 w.2,(f.ρ w.1 w.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)))
    (positiveSound : ∀ (t : Icc (0:ℝ) T) x, 0 < (f.ρ t x)⁻¹) :
    ExactPhysicalPacketCurvature T (μ^2*A) (1/8) f := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have hT := solves.positiveTime
  obtain ⟨c,hc,_,readC⟩ := exists_joint_contDiffTwo_extension_of_closed_smooth hT smooth.snd
  obtain ⟨v,hv,_,readV⟩ := exists_joint_contDiffTwo_extension_of_closed_smooth hT smooth.fst
  have field (t : Icc (0:ℝ) T) (x : Space) : c (t,x) = (f.ρ t x)⁻¹ ∧ v (t,x) = f.v t x :=
    ⟨readC ⟨t.2,mem_univ _⟩,readV ⟨t.2,mem_univ _⟩⟩
  have pos (w : SpaceTime) (hw : w ∈ S) : 0 < c w := by
    rw [readC hw]
    exact positiveSound ⟨w.1,hw.1⟩ w.2
  obtain ⟨mass,mom,dmom,_⟩ := exactClosedBackground_inverse_residuals hT isOpen_univ
    hc.contDiffOn hv.contDiffOn (subset_univ S) pos (soundEquations_of_exactClosedState solves field)
  obtain ⟨K,hK,paid,slices⟩ := slow.physical_enthalpy hμ hT.le clock
  refine ⟨c,v,K,hc,hv,smooth.snd.congr readC,smooth.fst.congr readV,field,mass,mom,dmom,hK,paid,?_,?_⟩
  · intro U hU inside
    have times : Icc (0:ℝ) U ⊆ Icc 0 T := Icc_subset_Icc_right inside
    have sub := Set.prod_mono times (Subset.rfl : (univ : Set Space) ⊆ univ)
    have zero := (exactClosedBackground_massCaps_zero hU (mass.mono sub)).2
    have payU := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU inside 2) hK)
      (sq_nonneg Real.pi)).trans paid
    exact ⟨zero,by rw [zero,Real.exp_zero,mul_one]; linarith only [payU]⟩
  · intro t x H
    have member : ((t:ℝ),x) ∈ S := ⟨t.2,mem_univ _⟩
    have m : relativeMassResidual (fun w => (c w)⁻¹) v (t,x) = 0 := mass member
    have dm : velocityJacobian (momentumResidual (fun w => (c w)⁻¹) v) (t,x) = 0 := dmom member
    have eq := velocityJacobian_spatialGradient_enthalpy_of_slice_representative
      (c := fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (representative := c) (t:ℝ) x
      (fun _ => (hc.differentiable (by norm_num)).differentiableAt) (fun y => (field t y).1)
    refine ⟨?_,?_,slices t x⟩
    · refine Eq.trans ?_ eq
      ext e
      simp [jacobiCurvature,m,dm]
    · refine Eq.trans ?_ eq
      ext e
      simp [effectiveJacobiCurvature,m,dm]

end ChaplyginBlowup.Seed

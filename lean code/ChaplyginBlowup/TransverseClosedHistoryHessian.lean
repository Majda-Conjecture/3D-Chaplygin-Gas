import ChaplyginBlowup.TransverseClosedFrameTraces
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.AcousticIntegralBalance

/-! The history curvature in the transverse Gram equation is the
spatial enthalpy Hessian on the same closed particle flow. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 9500000 in
theorem exists_transverseClosedHistoryHessian_of_momentum
    {T : ℝ} (hT : 0 < T) {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hFlow : ClosedSlabFlowRegularity T X v) (s : Icc (0:ℝ) T)
    (hX : ContDiffOn ℝ ∞ X (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    (hMom : ∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun y => (c y)⁻¹) v (t,x) = 0)
    (R : E →L[ℝ] Space) (Q Q₁ : Space → Trace T (E →L[ℝ] Space))
    (hQ : ∀ x (t : Icc (0:ℝ) T), Q x t = (velocityJacobian X (t,x)).comp R)
    (hQ₁ : ∀ x (t : Icc (0:ℝ) T), Q₁ x t =
      (velocityJacobian v (flowLift X (t,x))).comp (Q x t)) :
    let h := chaplyginEnthalpy (fun z => (c z)⁻¹)
    let G (z : SpaceTime) := (toDual ℝ Space).symm (fderiv ℝ (fun x => h (z.1,x)) z.2)
    ∃ H : Space → Trace T (Space →L[ℝ] Space), ContDiff ℝ ∞ H ∧
      (∀ x (t : Icc (0:ℝ) T), H x t = velocityJacobian G (flowLift X (t,x))) ∧
      ∀ x t, t ∈ Ioo 0 (s:ℝ) →
        HasDerivAt (traceExtension hT.le (Q₁ x))
          (-((traceExtension hT.le (H x) t).comp (traceExtension hT.le (Q x) t))) t := by
  intro h G
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hTwo : (2:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)
  have hv₂ : ContDiffOn ℝ 2 v O := (hv.mono hOS).of_le hTwo
  have hc₂ : ContDiffOn ℝ 2 c O := (hc.mono hOS).of_le hTwo
  have hh : ContDiffOn ℝ ∞ h S := by
    have he : h = fun y => (1-c y^2)/2 := funext fun _ => by simp [h,chaplyginEnthalpy]
    rw [he]
    exact (contDiffOn_const.sub (hc.pow 2)).div_const 2
  let Hf := velocityJacobian G ∘ flowLift X
  have hG : ContDiffOn ℝ ∞ G S :=
    (toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (profile_timeJet_spatialSliceDerivative hT isOpen_univ hh 0).1
  have hLift : ContDiffOn ℝ ∞ (flowLift X) S := contDiff_fst.contDiffOn.prodMk hX
  have hHf : ContDiffOn ℝ ∞ Hf S :=
    (profile_timeJet_spatialSliceDerivative hT isOpen_univ hG 0).1.comp hLift
      (fun _ hz => ⟨hz.1,mem_univ _⟩)
  obtain ⟨H,hH,hValue⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ Hf hHf
  refine ⟨H,contDiffOn_univ.mp hH,fun x t => hValue x (mem_univ _) t,?_⟩
  intro x t ht
  have htT : t < T := ht.2.trans_le s.property.2
  have htI : t ∈ I := ⟨ht.1.le,htT.le⟩
  have hN : I ∈ nhds t := Icc_mem_nhds ht.1 htT
  let τ : I := ⟨t,htI⟩
  let z := flowLift X (t,x)
  have hz : z ∈ O := ⟨⟨ht.1,htT⟩,mem_univ _⟩
  let A := velocityJacobian v
  let F := velocityJacobian X
  have hPath : HasDerivAt (fun u => flowLift X (u,x)) (1,v z) t :=
    ((hasDerivAt_id t).hasDerivWithinAt.prodMk (hFlow.path_rate τ x)).hasDerivAt hN
  have hAc : ContDiffAt ℝ 1 A z :=
    (velocityJacobian_contDiffOn_one_of_two hO hv₂).contDiffAt (hO.mem_nhds hz)
  have hA : HasDerivAt (fun u => A (flowLift X (u,x))) (materialDerivative v A z) t := by
    change HasDerivAt (A ∘ fun u => flowLift X (u,x)) (fderiv ℝ A z (1,v z)) t
    exact (hAc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hPath
  have hF : HasDerivAt (fun u => F (u,x)) (A z*F (t,x)) t :=
    (hFlow.jacobian_rate τ x).hasDerivAt hN
  have hAF : HasDerivAt (fun u => A (flowLift X (u,x))*F (u,x))
      ((materialDerivative v A z+A z*A z)*F (t,x)) t :=
    (hA.mul hF).congr_deriv (by rw [add_mul,mul_assoc])
  let e := momentumResidual (fun y => (c y)⁻¹) v
  have he : velocityJacobian e z = 0 := by
    change fderiv ℝ (fun y => e (t,y)) (X (t,x)) = 0
    rw [show (fun y => e (t,y)) = fun _ : Space => (0:Space) from funext (hMom t ht)]
    simp only [fderiv_fun_const,Pi.zero_apply]
  have hG' : (fun y => G (t,y)) = fun y => spatialGradient h (t,y) := by
    funext y
    have hy : (t,y) ∈ O := ⟨⟨ht.1,htT⟩,mem_univ _⟩
    exact (spatialGradient_slice
      (((hh.mono hOS).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))).symm
  have hHess : velocityJacobian (spatialGradient h) z = velocityJacobian G z := by
    change fderiv ℝ (fun y => spatialGradient h (t,y)) (X (t,x)) = fderiv ℝ (fun y => G (t,y)) (X (t,x))
    rw [hG']
  have hJac := materialVelocityJacobian_eq_momentumResidual_of_contDiffTwo hO hv₂ hc₂ hz
  change materialDerivative v A z = velocityJacobian e z-velocityJacobian (spatialGradient h) z-A z*A z at hJac
  rw [he,zero_sub,hHess] at hJac
  have hSign : (-velocityJacobian G z)*F (t,x) = -(velocityJacobian G z*F (t,x)) :=
    ContinuousLinearMap.neg_comp (velocityJacobian G z) (F (t,x))
  rw [hJac,sub_add_cancel,hSign] at hAF
  let pre := (compL ℝ E Space Space).flip R
  have hD := pre.hasFDerivAt.comp_hasDerivAt t hAF
  have hval : pre (-(velocityJacobian G z*F (t,x))) = -((H x τ).comp (Q x τ)) := by
    rw [hQ,hValue x (mem_univ _) τ,map_neg]
    rfl
  rw [hval] at hD
  simp only [traceExtension,projIcc_of_mem hT.le htI]
  change HasDerivAt (traceExtension hT.le (Q₁ x)) (-((H x τ).comp (Q x τ))) t
  apply hD.congr_of_eventuallyEq
  filter_upwards [hN] with u hu
  change Q₁ x (projIcc 0 T hT.le u) = pre (A (flowLift X (u,x))*F (u,x))
  rw [projIcc_of_mem hT.le hu,hQ₁,hQ]
  rfl

end ChaplyginBlowup.Ray

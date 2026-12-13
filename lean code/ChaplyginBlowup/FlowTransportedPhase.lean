import ChaplyginBlowup.SmoothParticleJacobian
import ChaplyginBlowup.Equation
import Mathlib.Analysis.ODE.Gronwall

/-! The phase is the affine initial phase evaluated on the actual
inverse particle flow. Its gradient is given by the inverse transpose
of the Jacobian of that same flow. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace ChaplyginBlowup

private theorem smoothParticle_spatial_jacobian_norm {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {P : Space → TimeSobolev.Trace T Space} (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ a, P a = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) a +
      EulerContinuousTimeIntegral.integral T hT (A.superposition (P a)))
    (a : Space) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fderiv ℝ (fun x => TimeSobolev.traceExtension hT (P x) t) a‖ ≤
      Real.exp (‖A.derivative.field‖*t) := by
  let X (s : ℝ) (x : Space) := TimeSobolev.traceExtension hT (P x) s
  let v (s : ℝ) (x : Space) := A.field (projIcc 0 T hT s) x
  let F (s : ℝ) := fderiv ℝ (X s) a
  let M (s : ℝ) := fderiv ℝ (v s) (X s a)
  obtain ⟨hF₀,hF,_⟩ := smoothParticle_jacobian_evolution hT A hP hEq a
  have hM (s : ℝ) : ‖M s‖ ≤ ‖A.derivative.field‖ := by
    change ‖fderiv ℝ (v s) (X s a)‖ ≤ _
    rw [show fderiv ℝ (v s) (X s a) = A.derivativeField (projIcc 0 T hT s) (X s a) from
      (A.derivativeField_eq _ _).symm]
    exact ((A.derivative.field (projIcc 0 T hT s)).norm_coe_le_norm (X s a)).trans
      (A.derivative.field.norm_coe_le_norm _)
  have hD (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt F ((M s).comp (F s)) (Ici s) s :=
    (hF s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  have hOne : ‖F 0‖ ≤ 1 := by
    have h₀ : F 0 = ContinuousLinearMap.id ℝ Space := hF₀
    rw [h₀]
    exact norm_id_le
  have hBound (s : ℝ) (_hs : s ∈ Ico 0 T) :
      ‖(M s).comp (F s)‖ ≤ ‖A.derivative.field‖*‖F s‖+0 :=
    ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _))).trans_eq
      (add_zero _).symm
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hF s hs).continuousWithinAt) hD hOne hBound t ht
  simpa only [gronwallBound_ε0,one_mul,sub_zero,F,X] using h

set_option maxHeartbeats 10500000 in
/-- Along the original path the phase equals the affine initial datum.
The lower bound holds uniformly for every spatial point, since every
closed-time flow slice is a homeomorphism. -/
theorem exists_flowTransportedPhase {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (x₀ : Space) :
    let v (t : ℝ) (x : Space) := A.field (projIcc 0 T hT t) x
    ∃ (X : ℝ → ℝ → Space → Space) (φ : ℝ → Space → ℝ)
      (F : ℝ → Space → Space ≃L[ℝ] Space) (P : Space → TimeSobolev.Trace T Space),
      (∀ t a, X t t a = a) ∧
      (∀ t s a, HasDerivAt (fun r => X r s a) (v t (X t s a)) t) ∧
      (∀ t s r a, X t s (X s r a) = X t r a) ∧
      (∀ t, Function.Surjective (X t 0)) ∧
      Continuous (fun z : ℝ × ℝ × Space => X z.1 z.2.1 z.2.2) ∧
      Continuous (Function.uncurry φ) ∧
      (∀ t x, φ t x = ⟪m₀,X 0 t x-x₀⟫_ℝ) ∧
      (∀ a, φ 0 a = ⟪m₀,a-x₀⟫_ℝ) ∧
      (∀ t a, φ t (X t 0 a) = ⟪m₀,a-x₀⟫_ℝ) ∧
      ContDiff ℝ ∞ P ∧ (∀ a (t : Icc (0:ℝ) T), P a t = X t 0 a) ∧
      (∀ a, P a = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) a +
        EulerContinuousTimeIntegral.integral T hT (A.superposition (P a))) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (φ t) ∧
        ∀ a, HasFDerivAt (X t 0) (F t a : Space →L[ℝ] Space) a ∧
          gradient (φ t) (X t 0 a) = ((F t a).symm : Space →L[ℝ] Space).adjoint m₀ ∧
          ‖m₀‖*Real.exp (-‖A.derivative.field‖*t) ≤ ‖gradient (φ t) (X t 0 a)‖ := by
  classical
  intro v
  obtain ⟨Y,P,hInit,hODE,hComp,hCont,_,hP,hPY,hEq⟩ := exists_smooth_particleFlowPaths hT A
  let L := innerSL ℝ m₀
  let φ (t : ℝ) (x : Space) := L (Y 0 t x-x₀)
  have hSame (t : ℝ) (ht : t ∈ Icc 0 T) :
      Y t 0 = fun a => TimeSobolev.traceExtension hT (P a) t := by
    funext a
    change Y t 0 a = P a (projIcc 0 T hT t)
    rw [projIcc_of_mem hT ht]
    exact (hPY a ⟨t,ht⟩).symm
  have hFind (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      ∃ J : Space ≃L[ℝ] Space, (J : Space →L[ℝ] Space) = fderiv ℝ (Y t 0) a := by
    rw [hSame t ht]
    exact (smoothParticle_jacobian_evolution hT A hP hEq a).2.2 t ht
  let F (t : ℝ) (a : Space) : Space ≃L[ℝ] Space :=
    if ht : t ∈ Icc 0 T then Classical.choose (hFind t ht a) else ContinuousLinearEquiv.refl ℝ Space
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      (F t a : Space →L[ℝ] Space) = fderiv ℝ (Y t 0) a := by
    simpa only [F,dif_pos ht] using Classical.choose_spec (hFind t ht a)
  have hContY (t s : ℝ) : Continuous (Y t s) :=
    hCont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hSurj (t : ℝ) : Function.Surjective (Y t 0) := fun x =>
    ⟨Y 0 t x,(hComp t 0 t x).trans (hInit t x)⟩
  have hSamePhase (t : ℝ) (a : Space) : φ t (Y t 0 a) = ⟪m₀,a-x₀⟫_ℝ := by
    change L (Y 0 t (Y t 0 a)-x₀) = _
    simp only [hComp,hInit,L,innerSL_apply_apply]
  have hφ : Continuous (Function.uncurry φ) :=
    L.continuous.comp ((hCont.comp (continuous_const.prodMk continuous_id)).sub continuous_const)
  refine ⟨Y,φ,F,P,hInit,hODE,hComp,hSurj,hCont,hφ,fun _ _ => rfl,fun a => ?_,hSamePhase,hP,hPY,hEq,?_⟩
  · change L (Y 0 0 a-x₀) = _
    simp only [hInit,L,innerSL_apply_apply]
  intro t ht
  have hY : ContDiff ℝ ∞ (Y t 0) := by
    rw [hSame t ht]
    exact (ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)).contDiff.comp hP
  have hD (a : Space) : HasFDerivAt (Y t 0) (F t a : Space →L[ℝ] Space) a := by
    rw [hF t ht a]
    exact (hY.differentiable (by simp) a).hasFDerivAt
  let H := particleFlowHomeomorph Y hInit hComp hContY t 0
  have hInv : ContDiff ℝ ∞ (Y 0 t) := H.contDiff_symm hD hY
  refine ⟨L.contDiff.comp (hInv.sub contDiff_const),fun a => ⟨hD a,?_⟩⟩
  let B := (F t a).symm
  have hBack : HasFDerivAt (Y 0 t) (B : Space →L[ℝ] Space) (Y t 0 a) := by
    apply HasFDerivAt.of_local_left_inverse (f' := F t a) (hContY 0 t).continuousAt
    · rw [hComp,hInit]
      exact hD a
    · exact Eventually.of_forall fun x => (hComp t 0 t x).trans (hInit t x)
  have hDer := L.hasFDerivAt.comp (Y t 0 a) (hBack.sub_const x₀)
  change HasFDerivAt (φ t) (L.comp (B : Space →L[ℝ] Space)) (Y t 0 a) at hDer
  have hGrad : gradient (φ t) (Y t 0 a) = (B : Space →L[ℝ] Space).adjoint m₀ := by
    apply ext_inner_right ℝ
    intro d
    rw [inner_gradient_left,adjoint_inner_left,hDer.fderiv,comp_apply]
    simp only [L,innerSL_apply_apply]
  refine ⟨hGrad,?_⟩
  have hOp : ‖(F t a : Space →L[ℝ] Space)‖ ≤ Real.exp (‖A.derivative.field‖*t) := by
    rw [hF t ht a,hSame t ht]
    exact smoothParticle_spatial_jacobian_norm hT A hP hEq a ht
  let m := (B : Space →L[ℝ] Space).adjoint m₀
  have hInner : ⟪m,(F t a) m₀⟫_ℝ = ‖m₀‖^2 := by
    rw [show m = (B : Space →L[ℝ] Space).adjoint m₀ from rfl,adjoint_inner_left]
    change ⟪m₀,(F t a).symm ((F t a) m₀)⟫_ℝ = _
    rw [ContinuousLinearEquiv.symm_apply_apply,real_inner_self_eq_norm_sq]
  have hm : 0 < ‖m₀‖ := norm_pos_iff.mpr hm₀
  have hCauchy : ‖m₀‖^2 ≤ (‖m‖*Real.exp (‖A.derivative.field‖*t))*‖m₀‖ := by
    calc
      _ = ‖⟪m,(F t a) m₀⟫_ℝ‖ := by rw [hInner,Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ ‖m‖*‖(F t a) m₀‖ := norm_inner_le_norm _ _
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (((F t a : Space →L[ℝ] Space).le_opNorm m₀).trans
            (mul_le_mul_of_nonneg_right hOp hm.le)) (norm_nonneg _)
  rw [pow_two] at hCauchy
  have h := (mul_le_mul_iff_left₀ hm).mp hCauchy
  rw [hGrad,neg_mul,Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h

end ChaplyginBlowup

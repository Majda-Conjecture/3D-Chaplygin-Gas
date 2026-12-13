import ChaplyginBlowup.CutoffForcingLimit
import ChaplyginBlowup.AcousticWeakCutPressureSource

/-! Pointwise size of the actual weak cutoff sources, using the original
potential value and weak gradient from the same physical fields. -/

noncomputable section

open Set InnerProductSpace MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian Helmholtz

set_option maxHeartbeats 1900000 in
/-- The actual weak pressure source has the same expanded algebraic
formula as the pressure cutoff estimate, with the original weak gradient. -/
theorem pressureCutError_eq_of_weakGradient {c G : SpaceTime → ℝ} {v : SpaceTime → Space}
    {U : Variables ℝ} {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (t : ℝ) (x : Space)
    (hc : DifferentiableAt ℝ c (t,x)) (hn : c (t,x) ≠ 0) :
    cutPressureSourceOfWeakGradient χ c U G v (t,x)-χ x*G (t,x) =
      pressureCutError χ (fun y => (c (t,y))⁻¹) (U.p (t,x)) (U.potential (t,x))
        (v (t,x)) (U.q (t,x)) x := by
  let a (z : SpaceTime) := (c z)⁻¹
  let χg (y : Space) := gradient χ y
  let F (z : SpaceTime) := a z • χg z.2
  let H (i : Fin 3) (z : SpaceTime) := -((c z)⁻¹*gradient χ z.2 i)
  have hχg : ContDiff ℝ ∞ χg := smooth_gradient hχ
  have hF : DifferentiableAt ℝ F (t,x) := (hc.inv hn).smul
    (((hχg.comp contDiff_snd).differentiable (by simp)) (t,x))
  have hD (i : Fin 3) : directional (0,axis i) (H i) (t,x) =
      -(fderiv ℝ (fun y => F (t,y)) x (axis i) i) := by
    let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have hEq : H i = fun z => -(P (F z)) := by
      funext z
      change -((c z)⁻¹*gradient χ z.2 i) = -(((c z)⁻¹ • gradient χ z.2) i)
      rw [PiLp.smul_apply,smul_eq_mul]
    rw [hEq,directional]
    have h0 := (P.hasFDerivAt.comp (t,x) hF.hasFDerivAt).neg
    have h1 := hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    change HasFDerivAt (fun z => -(P (F z))) _ (t,x) at h0
    change HasFDerivAt (fun y => F (t,y)) _ x at h1
    rw [h0.fderiv,h1.fderiv]
    rfl
  have hQ : (∑ i : Fin 3, ⟪U.q (t,x),axis i⟫ * H i (t,x)) =
      -((c (t,x))⁻¹*⟪χg x,U.q (t,x)⟫) := by
    simp_rw [inner_axis]
    simp only [H,PiLp.inner_apply,Real.inner_apply,χg,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdiv : (∑ i : Fin 3, directional (0,axis i) (H i) (t,x)) =
      -((c (t,x))⁻¹*divergence χg x + fderiv ℝ (fun y => (c (t,y))⁻¹) x (χg x)) := by
    simp only [hD,Finset.sum_neg_distrib]
    change -divergence (fun y => F (t,y)) x = _
    have ha : DifferentiableAt ℝ (fun y => (c (t,y))⁻¹) x :=
      (hc.inv hn).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
    exact congrArg Neg.neg (divergence_scalar_velocity ha (hχg.differentiable (by simp) x))
  change χ x*G (t,x)-⟪χg x,vectorFlux (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))⟫+
    (∑ i : Fin 3, (⟪U.q (t,x),axis i⟫*H i (t,x)+U.potential (t,x)*directional (0,axis i) (H i) (t,x)))
    -χ x*G (t,x) = _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hQ,hdiv]
  simp only [pressureCutError,vectorFlux,inner_sub_right,real_inner_smul_right,χg]
  ring

/-- The gradient of the actual cutoff correction to the potential source,
written with the original weak gradient and one coefficient derivative. -/
def weakPotentialCutGradient (χ : Space → ℝ) (U : Variables ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) : Space :=
  ⟪v z,gradient χ z.2⟫ • U.q z +
    U.potential z • gradient (fun y => ⟪v (z.1,y),gradient χ y⟫) z.2

private theorem cutJet {z : SpaceTime} (U : Variables ℝ) :
    ∃ w : Space → ℝ, DifferentiableAt ℝ w z.2 ∧ w z.2 = U.potential z ∧ gradient w z.2 = U.q z := by
  let L := innerSL ℝ (U.q z)
  let w (x : Space) := L x + (U.potential z-L z.2)
  have hW : HasFDerivAt w L z.2 := L.hasFDerivAt.add_const _
  refine ⟨w,hW.differentiableAt,?_,?_⟩
  · dsimp [w]
    ring
  · apply ext_inner_right ℝ
    intro e
    rw [inner_gradient_left,hW.fderiv]
    rfl

/-- The ordinary cutoff source estimate uses the true pressure, weak
gradient and potential values. The annular localization and the cutoff's
first and second derivatives are exactly those in the manuscript. -/
theorem weakCutForcing_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {R L t : ℝ}, 0 < R → 0 ≤ L →
      ∀ {c G : SpaceTime → ℝ} {v : SpaceTime → Space} (U : Variables ℝ) (x : Space),
      DifferentiableAt ℝ c (t,x) → c (t,x) ≠ 0 → DifferentiableAt ℝ (fun y => v (t,y)) x →
      |(c (t,x))⁻¹| ≤ L → ‖v (t,x)‖ ≤ L →
      ‖x‖*‖fderiv ℝ (fun y => (c (t,y))⁻¹) x‖ ≤ L →
      ‖x‖*‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L →
      let χ := outerCutoff R
      let E := |cutPressureSourceOfWeakGradient χ c U G v (t,x)-cutField χ G (t,x)|+
        ‖weakPotentialCutGradient χ U v (t,x)‖
      E ≤ K*L/R*(|U.p (t,x)|+‖U.q (t,x)‖+|U.radial (t,x)|) ∧
        (‖x‖ < R ∨ 2*R < ‖x‖ → E = 0) := by
  obtain ⟨K,hK,hEst⟩ := cutForcingError_bound
  refine ⟨K,hK,?_⟩
  intro R L t hR hL c G v U x hc hn hv ha hV hDa hDv χ E
  let z : SpaceTime := (t,x)
  obtain ⟨w,hw,hw₀,hw₁⟩ := cutJet (z := z) U
  have hβ : DifferentiableAt ℝ (fun y => ⟪v (t,y),gradient χ y⟫) x :=
    hv.inner ℝ ((smooth_gradient (outerCutoff_smooth R)).differentiable (by simp) x)
  have hψ : gradient (fun y => w y * ⟪v (t,y),gradient χ y⟫) x = weakPotentialCutGradient χ U v z := by
    rw [gradient_product hw hβ]
    change w x = U.potential (t,x) at hw₀
    change gradient w x = U.q (t,x) at hw₁
    rw [hw₀,hw₁]
    exact add_comm _ _
  have he : E = cutForcingError R (fun y => (c (t,y))⁻¹) (U.p z) w (fun y => v (t,y)) x := by
    dsimp only [E,cutField,cutForcingError]
    rw [pressureCutError_eq_of_weakGradient (outerCutoff_smooth R) t x hc hn,← hψ,hw₀,hw₁]
  rw [he]
  constructor
  · have h := hEst hR hL (fun y => (c (t,y))⁻¹) w (fun y => v (t,y)) (U.p z) x hw hv ha hV hDa hDv
    rw [hw₀,hw₁] at h
    exact h
  · exact cutForcingError_flat hR _ _ hw hv

end ChaplyginBlowup.Acoustic

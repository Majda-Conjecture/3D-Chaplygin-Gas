import ChaplyginBlowup.RayParticleHistoryTwoLabels
import Mathlib.Analysis.Calculus.MeanValue

/-! The history coefficient differences follow from actual first label
derivatives on the common label ball. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- Apply the finite first-label derivative bounds to the actual flow
Jacobian, its physical time derivative M F, and the transported enthalpy
Hessian. The same label segment is used for all three coefficients. -/
theorem particleFlow_history_coefficients_label_difference {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    {t ℓ L : ℝ} (hℓ : 0 ≤ ℓ)
    (hLabel : ∀ b ∈ Metric.closedBall (0 : Space) ℓ, (t,b) ∈ O)
    {a : Space} (ha : ‖a‖ ≤ ℓ) :
    let F (b : Space) := velocityJacobian X (t,b)
    let Ft (b : Space) := velocityJacobian v (flowLift X (t,b))*F b
    let H (b : Space) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,b))
    (∀ b ∈ Metric.closedBall (0 : Space) ℓ,
      ‖fderiv ℝ F b‖ ≤ L ∧ ‖fderiv ℝ Ft b‖ ≤ L ∧ ‖fderiv ℝ H b‖ ≤ L) →
    ‖F a-F 0‖ ≤ L*‖a‖ ∧ ‖Ft a-Ft 0‖ ≤ L*‖a‖ ∧ ‖H a-H 0‖ ≤ L*‖a‖ := by
  intro F Ft H hBound
  have hLift : ContDiffOn ℝ ∞ (flowLift X) O := contDiffOn_fst.prodMk hX
  have hF := velocityJacobian_contDiffOn hO hX
  have hM := (velocityJacobian_contDiffOn hU hv).comp hLift hmap
  have hFt := hM.clm_comp hF
  have hh : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) U :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hH := (velocityJacobian_contDiffOn hU (spatialGradient_contDiffOn hU hh)).comp hLift hmap
  have hDiff (W : SpaceTime → Space →L[ℝ] Space) (hW : ContDiffOn ℝ ∞ W O)
      (b : Space) (hb : b ∈ Metric.closedBall (0 : Space) ℓ) :
      DifferentiableAt ℝ (fun x => W (t,x)) b :=
    ((hW.contDiffAt (hO.mem_nhds (hLabel b hb))).differentiableAt (by simp)).comp b
      (hasFDerivAt_prodMk_right t b).differentiableAt
  have hzero : (0 : Space) ∈ Metric.closedBall (0 : Space) ℓ := Metric.mem_closedBall_self hℓ
  have ha' : a ∈ Metric.closedBall (0 : Space) ℓ := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha
  refine ⟨?_,?_,?_⟩
  · simpa only [F,sub_zero] using (convex_closedBall (0 : Space) ℓ).norm_image_sub_le_of_norm_fderiv_le
      (hDiff _ hF) (fun b hb => (hBound b hb).1) hzero ha'
  · simpa only [Ft,F,Function.comp_apply,mul_def,sub_zero] using (convex_closedBall (0 : Space) ℓ).norm_image_sub_le_of_norm_fderiv_le
      (hDiff _ hFt) (fun b hb => (hBound b hb).2.1) hzero ha'
  · simpa only [H,Function.comp_apply,sub_zero] using (convex_closedBall (0 : Space) ℓ).norm_image_sub_le_of_norm_fderiv_le
      (hDiff _ hH) (fun b hb => (hBound b hb).2.2) hzero ha'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Construct the same physical history paths from the actual first-label
coefficient bounds. The coordinate and physical L² amplitude differences
are linear in the label displacement, with only polynomial constants. -/
theorem particleFlow_exists_twoLabel_history_from_label_derivatives {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (hinit : ∀ a, X (0,a) = a)
    {T C D B : ℝ} (hT : 0 < T) (hC : 0 < C) (hD : 0 ≤ D)
    (hB : 0 ≤ B)
    {ℓ Λ : ℝ} (hℓ : 0 ≤ ℓ) (hΛ : 0 ≤ Λ)
    (a : Fin 2 → Space) (ha₀ : a 0 = 0) (ha₁ : ‖a 1‖ ≤ ℓ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hLabel : ∀ t ∈ Icc 0 T, ∀ b ∈ Metric.closedBall (0 : Space) ℓ, (t,b) ∈ O)
    (Q : E →ₗᵢ[ℝ] Space) (hQ : ∀ z, ⟪m₀,Q z⟫ = 0)
    (hOnto : ∀ z : Space, ⟪m₀,z⟫ = 0 → ∃ y : E, Q y = z)
    (hInvBound : ∀ i t, t ∈ Icc 0 T → ‖inverseFlowJacobian X (t,a i)‖ ≤ C)
    (hMBound : ∀ i t, t ∈ Icc 0 T → ‖velocityJacobian v (flowLift X (t,a i))‖ ≤ D)
    (hCoercive : ∀ i, ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2-
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a i))
            (traceExtension hT.le (trace hT w) t),traceExtension hT.le (trace hT w) t⟫)
    (ξT : E) :
    let F (i : Fin 2) (t : ℝ) := velocityJacobian X (t,a i)
    let M (i : Fin 2) (t : ℝ) := velocityJacobian v (flowLift X (t,a i))
    let H (i : Fin 2) (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a i))
    let m (i : Fin 2) (t : ℝ) := transportedPhaseCovector X m₀ (t,a i)
    let K := 2*(1+T^2)*(C*(1+D*T))^2
    (∀ i t, t ∈ Icc 0 T → ‖F i t‖ ≤ B ∧ ‖M i t*F i t‖ ≤ B ∧ ‖H i t‖ ≤ B) →
    (∀ t ∈ Icc 0 T, ∀ b ∈ Metric.closedBall (0 : Space) ℓ,
      ‖fderiv ℝ (fun x => velocityJacobian X (t,x)) b‖ ≤ Λ ∧
      ‖fderiv ℝ (fun x => velocityJacobian v (flowLift X (t,x))*velocityJacobian X (t,x)) b‖ ≤ Λ ∧
      ‖fderiv ℝ (fun x => velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,x))) b‖ ≤ Λ) →
    ∃ hH : ∀ i, ContinuousOn (H i) (Icc 0 T),
    ∃ (L : Fin 2 → H1 (E := E) T →L[ℝ] H1 (E := Space) T)
      (z : Fin 2 → H1 (E := E) T) (u : Fin 2 → ℝ → Space),
      (∀ i y, ∀ t : Icc (0:ℝ) T, trace hT (L i y) t = F i t (Q (trace hT y t))) ∧
      (∀ i, trace hT (z i) (leftEndpoint hT.le) = 0 ∧ trace hT (z i) (rightEndpoint hT.le) = ξT) ∧
      (∀ i t, t ∈ Icc 0 T → HasDerivAt (u i) (Ray.amplitudeRhs (M i t) (m i t) (u i t)) t) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, F i t (Q ((z i : Graph T E).snd t)) = u i t) ∧
      (∀ i, ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = F i T (Q ξT) →
        (∀ t : Icc (0:ℝ) T, ⟪m i t,trace hT η t⟫ = 0) →
        Ray.historyForm hT (hH i) (L i (z i)) (L i (z i)) ≤ Ray.historyForm hT (hH i) η η ∧
          (Ray.historyForm hT (hH i) η η = Ray.historyForm hT (hH i) (L i (z i)) (L i (z i)) ↔ η = L i (z i))) ∧
      ‖z 1-z 0‖ ≤ K*((2*B*(1+T)^2+3*B^2*T^2)*(Λ*‖a 1‖)*‖(z 0 : Graph T E).snd‖) ∧
      ∃ W : Fin 2 → TimeL2 T Space,
        (∀ i, (W i : ℝ → Space) =ᵐ[timeMeasure T] u i) ∧
        ‖W 1-W 0‖ ≤ (B*K*(2*B*(1+T)^2+3*B^2*T^2)+1)*(Λ*‖a 1‖)*‖(z 0 : Graph T E).snd‖ := by
  intro F M H m K hBounds hDerivative
  have hMem (i : Fin 2) : a i ∈ Metric.closedBall (0 : Space) ℓ := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with hi | hi
    · rw [hi,ha₀]
      exact Metric.mem_closedBall_self hℓ
    · rw [hi]
      simpa only [Metric.mem_closedBall,dist_zero_right] using ha₁
  have hSlab (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) : (t,a i) ∈ O :=
    hLabel t ht (a i) (hMem i)
  have hVariation (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖F 1 t-F 0 t‖ ≤ Λ*‖a 1‖ ∧
      ‖M 1 t*F 1 t-M 0 t*F 0 t‖ ≤ Λ*‖a 1‖ ∧ ‖H 1 t-H 0 t‖ ≤ Λ*‖a 1‖ := by
    have h := particleFlow_history_coefficients_label_difference hO hU hX hv hρ hρ₀ hmap
      hℓ (hLabel t ht) ha₁ (hDerivative t ht)
    simpa only [F,M,H,ha₀] using h
  exact particleFlow_exists_twoLabel_history_comparison hO hU hX hv hρ hρ₀ hmap hflow hMom hinit
    hT hC hD hB (mul_nonneg hΛ (norm_nonneg _)) a hm₀ hSlab Q hQ hOnto
    hInvBound hMBound hCoercive ξT hBounds hVariation

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.RayFromParticleFlow
import ChaplyginBlowup.RayFlowRiccati
import ChaplyginBlowup.RayHistoryH1Endpoint

/-! The history minimizer on one actual Chaplygin particle trajectory.
The matrix equation, Hessian symmetry and nonvanishing ray are produced from
the original flow and momentum equations. Only the manuscript's H¹ history
coercivity is retained as the history hypothesis. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- For every terminal displacement in the actual transported plane,
construct the actual ray amplitude and displacement, together with the
unique minimizer over all H¹ competitors. The physical Hessian is formed
from the same density that appears in the exact momentum equation. -/
theorem particleFlow_exists_historyH1_minimizer {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (hinit : ∀ a, X (0, a) = a)
    {T : ℝ} (hT : 0 < T) {a m₀ : Space}
    (hSlab : ∀ t ∈ Icc 0 T, (t, a) ∈ O) (hm₀ : m₀ ≠ 0)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ) * ‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2 -
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))
              (traceExtension hT.le (trace hT w) t), traceExtension hT.le (trace hT w) t⟫)
    (Y : Space) (hY : ⟪transportedPhaseCovector X m₀ (T, a), Y⟫ = 0) :
    let M (t : ℝ) := velocityJacobian v (flowLift X (t, a))
    let H (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t, a)
    ∃ hH : ContinuousOn H (Icc 0 T), ∃ ξ u : ℝ → Space, ∃ w : H1 (E := Space) T,
      ξ 0 = 0 ∧ ξ T = Y ∧
      (∀ t ∈ Icc 0 T, HasDerivAt ξ (M t (ξ t)+u t) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u (Ray.amplitudeRhs (M t) (m t) (u t)) t) ∧
      (∀ t ∈ Icc 0 T, ⟪m t, ξ t⟫ = 0 ∧ ⟪m t, u t⟫ = 0) ∧
      (∀ t : Icc (0 : ℝ) T, trace hT w t = ξ t) ∧
      ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T] (fun t => M t (ξ t)+u t) ∧
      (∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) →
        Ray.historyForm hT hH w η = ⟪M T Y+u T, trace hT η (rightEndpoint hT.le)⟫) ∧
      ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = Y →
        (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) →
        Ray.historyForm hT hH w w ≤ Ray.historyForm hT hH η η ∧
          (Ray.historyForm hT hH η η = Ray.historyForm hT hH w w ↔ η = w) := by
  intro M H m
  have hh : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) U :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hHfield := velocityJacobian_contDiffOn hU (spatialGradient_contDiffOn hU hh)
  have hH : ContinuousOn H (Icc 0 T) := fun t ht =>
    (hasDerivAt_flowLift hO hU hX hmap hflow hHfield (hSlab t ht)).continuousAt.continuousWithinAt
  have hSym (t : ℝ) (ht : t ∈ Icc 0 T) : (H t).adjoint = H t :=
    spatialHessian_adjoint_eq hU hh (hmap (hSlab t ht))
  have hM (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt M (-(H t+(M t).comp (M t))) t :=
    particleFlow_velocityJacobian_riccati hO hU hX hv hρ hρ₀ hmap hflow hMom (hSlab t ht)
  have hRay := particleFlow_ray hO hU hX hv hmap hflow hinit hSlab hm₀
  have hCoercive' (w : H1 (E := Space) T)
      (hw₀ : trace hT w (leftEndpoint hT.le) = 0) :
      (1/2:ℝ) * ‖(w : Graph T Space).snd‖^2 ≤ Ray.historyForm hT hH w w := by
    rw [Ray.historyForm_self_eq_integral]
    exact hCoercive w hw₀
  exact ⟨hH, Ray.exists_transverseHistoryH1_minimizer hT hH hSym hM
    (fun t ht => (hRay.2 t ht).2) (fun t ht => (hRay.2 t ht).1) hCoercive' Y hY⟩

end ChaplyginBlowup.Acoustic

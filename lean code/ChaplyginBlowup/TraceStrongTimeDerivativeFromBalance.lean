import ChaplyginBlowup.AcousticWeakTensorTesting
import ChaplyginBlowup.ClosedTraceStrongTimeDerivative
import ChaplyginBlowup.TimeWeakCauchyTrace
import ChaplyginBlowup.SpatialWeakGradientCurl

/-! A continuous representative of the original balance source and
flux divergence is the strong time derivative of the original trace. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Distributions ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 6500000 in
/-- Retain the true source and flux in the spatial pairings, then
identify the strong derivative of the same trace at every slab time. -/
theorem WeakBalanceOn.trace_hasDerivWithinAt_of_flux_pairings
    {T : ℝ} (hT : 0 < T) {u b : SpaceTime → ℝ} {V : SpaceTime → Space}
    (h : WeakBalanceOn (Ioo 0 T) u V b)
    (U G : Trace T ScalarL2) (B : TimeL2 T ScalarL2) (A : TimeL2 T (HilbertSpatialL2 Space))
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT.le U t)
    (hV : ∀ᵐ t ∂timeMeasure T, (fun x => V (t,x)) =ᵐ[volume] A t)
    (hB : ∀ᵐ t ∂timeMeasure T, (fun x => b (t,x)) =ᵐ[volume] B t)
    (hRate : ∀ ψ : SpatialTest ℝ, ∀ᵐ t ∂timeMeasure T,
      ⟪traceToLp hT.le G t,spatialTestL2 ψ⟫ =
        ⟪B t,spatialTestL2 ψ⟫-⟪A t,testGradient volume ψ⟫)
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT.le U) (G t) (Icc 0 T) t := by
  refine traceExtension_hasDerivWithinAt_of_weak_time_test hT U G ?_ t
  intro χ
  let τ := timeMeasure T
  let M := traceToLp hT.le U
  let N := traceToLp hT.le G
  let d := deriv (χ : ℝ → ℝ)
  let _ : IsFiniteMeasure τ := ⟨by simp [τ,timeMeasure,Real.volume_Ioc]⟩
  have hdc : Continuous d :=
    (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
  have hχm : MemLp (χ : ℝ → ℝ) ∞ τ :=
    χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  have hdm : MemLp d ∞ τ := hdc.memLp_of_hasCompactSupport χ.hasCompactSupport.deriv
  apply ext_inner_right ℝ
  intro q
  rw [inner_zero_left]
  refine (denseRange_spatialTestL2 (K := ℝ)).induction_on q
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ?_
  intro ψ
  let y := spatialTestL2 ψ
  have hM : Integrable (fun s => d s * ⟪M s,y⟫) τ :=
    (((Lp.memLp M).inner_const (𝕜 := ℝ) y).integrable (by norm_num)).mul_of_top_right hdm
  have hN : Integrable (fun s => χ s * ⟪N s,y⟫) τ :=
    (((Lp.memLp N).inner_const (𝕜 := ℝ) y).integrable (by norm_num)).mul_of_top_right hχm
  rw [inner_add_left,timeIntegral_smul_inner M hdc.continuousOn y,
    timeIntegral_smul_inner N χ.contDiff.continuous.continuousOn y,← integral_add hM hN]
  refine (integral_congr_ae ?_).trans (h.tensor_test M B A hU hV hB χ ψ)
  filter_upwards [hRate ψ] with s hs
  change ⟪N s,y⟫ = ⟪B s,y⟫-⟪A s,testGradient volume ψ⟫ at hs
  change d s*⟪M s,y⟫+χ s*⟪N s,y⟫ =
    d s*⟪M s,y⟫-χ s*⟪A s,testGradient volume ψ⟫+χ s*⟪B s,y⟫
  rw [hs]
  ring

end ChaplyginBlowup.Acoustic

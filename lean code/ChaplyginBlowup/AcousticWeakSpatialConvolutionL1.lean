import ChaplyginBlowup.AcousticWeakSpatialTestL1
import ChaplyginBlowup.NewtonianConvolution

/-! The original continuous trace and actual pure spatial convolution rate
agree on the closed interval with merely integrable time sources. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

/-- Use a reflected kernel as the actual spatial test. The observation
gradient has the opposite sign to the testing gradient. -/
theorem WeakBalanceOn.spatial_convolution_timeCalculus_of_integrable
    {T : ℝ} (hT : 0 < T) {u b : SpaceTime → ℝ} {V : SpaceTime → Space}
    (h : WeakBalanceOn (Ioo 0 T) u V b) (U : Trace T ScalarL2)
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT.le U t)
    (κ : ScalarTest) (x : Space)
    (hu : Integrable (fun z : SpaceTime => κ (x-z.2) * u z) ((timeMeasure T).prod volume))
    (hb : Integrable (fun z : SpaceTime => κ (x-z.2) * b z) ((timeMeasure T).prod volume))
    (hV : Integrable (fun z : SpaceTime => ⟪V z,gradient κ (x-z.2)⟫) ((timeMeasure T).prod volume)) :
    let uκ (t : ℝ) := ∫ y, κ (x-y) * traceExtension hT.le U t y
    let rate (t : ℝ) := (∫ y, κ (x-y) * b (t,y)) + ∫ y, ⟪V (t,y),gradient κ (x-y)⟫
    (∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, s ≤ t →
      uκ t-uκ s = ∫ r in s..t, rate r) ∧
    ∀ᵐ t ∂timeMeasure T, HasDerivAt uκ (rate t) t := by
  intro uκ rate
  let φ := Newtonian.reflected κ x
  have hPair (a : ScalarL2) : ⟪a,spatialTestL2 φ⟫ = ∫ y, κ (x-y) * a y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [spatialTestL2_ae φ] with y hy
    rw [hy,Newtonian.reflected_apply,Real.inner_apply,mul_comm]
  have hCont : ContinuousOn uκ (Icc 0 T) := by
    change ContinuousOn (fun t => ∫ y, κ (x-y) * traceExtension hT.le U t y) (Icc 0 T)
    simp only [← hPair]
    exact ((U.continuous.comp continuous_projIcc).inner continuous_const).continuousOn
  have hRep : ∀ᵐ t ∂timeMeasure T, uκ t = ∫ y, φ y * u (t,y) := by
    filter_upwards [hU,traceToLp_ae hT.le U] with t hUt hTt
    apply integral_congr_ae
    filter_upwards [hUt] with y hy
    rw [Newtonian.reflected_apply,hy,hTt]
  have hV' : Integrable (fun z : SpaceTime => ⟪V z,gradient φ z.2⟫) ((timeMeasure T).prod volume) := by
    have he : (fun z : SpaceTime => ⟪V z,gradient φ z.2⟫) =
        -(fun z : SpaceTime => ⟪V z,gradient κ (x-z.2)⟫) := by
      funext z
      change ⟪V z,gradient (Newtonian.reflected κ x) z.2⟫ = -⟪V z,gradient κ (x-z.2)⟫
      rw [Newtonian.reflected_gradient,inner_neg_right]
    rw [he]
    exact hV.neg
  simpa only [φ,Newtonian.reflected_apply,Newtonian.reflected_gradient,inner_neg_right,
    integral_neg,sub_neg_eq_add,rate] using
    h.spatial_test_timeCalculus_of_integrable hT φ hCont hRep hu hb hV'

end ChaplyginBlowup.Acoustic

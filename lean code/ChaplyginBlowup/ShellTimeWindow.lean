import ChaplyginBlowup.DyadicSourcePieces

/-! Compute the length of the time interval in the convolution estimate between two annuli using the spacetime measure. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal
namespace ChaplyginBlowup.Dyadic
open Acoustic

def timeWindow (t r : ℝ) : Set SpaceTime := Prod.fst ⁻¹' closedBall t r

theorem measurable_timeWindow (t r : ℝ) : MeasurableSet (timeWindow t r) :=
  measurableSet_closedBall.preimage measurable_fst

instance (i : ℤ) : SFinite (shellMeasure i) :=
  inferInstanceAs (SFinite ((volume : Measure SpaceTime).restrict (cylinder i)))

theorem window_measure (i : ℤ) (t r : ℝ) :
    shellMeasure i (timeWindow t r) = ENNReal.ofReal (2*r) * volume (shell i) := by
  have e : timeWindow t r = closedBall t r ×ˢ (univ : Set Space) := by ext; simp [timeWindow]
  rw [e,shellMeasure_prod,Measure.prod_prod,Real.volume_closedBall,Measure.restrict_apply_univ]

theorem lintegral_square_le_mass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} (hm : AEMeasurable f μ) :
    (∫⁻ w, f w ∂μ)^2 ≤ μ univ * ∫⁻ w, (f w)^2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := f) aemeasurable_const hm
  have root (x : ℝ≥0∞) : (x^((2:ℝ)⁻¹))^(2:ℕ) = x :=
    ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) x
  simpa only [Pi.mul_apply,one_mul,ENNReal.rpow_two,one_pow,lintegral_const,one_div,mul_pow,root]
    using pow_le_pow_left' h 2

theorem window_lintegral (i j : ℤ) (r : ℝ) {f : SpaceTime → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, ∫⁻ w in timeWindow z.1 r, f w ∂shellMeasure i ∂shellMeasure j) =
      (ENNReal.ofReal (2*r)*volume (shell j)) * ∫⁻ w, f w ∂shellMeasure i := by
  classical
  let K (p : SpaceTime × SpaceTime) := if dist p.2.1 p.1.1 ≤ r then f p.2 else 0
  have hK : Measurable K := (hf.comp measurable_snd).ite
    ((isClosed_le (continuous_snd.fst.dist continuous_fst.fst) continuous_const).measurableSet) measurable_const
  have hin (z : SpaceTime) : (∫⁻ w in timeWindow z.1 r, f w ∂shellMeasure i) =
      ∫⁻ w, K (z,w) ∂shellMeasure i := by
    rw [← lintegral_indicator (measurable_timeWindow z.1 r)]
    rfl
  have hout (w : SpaceTime) : (∫⁻ z, K (z,w) ∂shellMeasure j) =
      (ENNReal.ofReal (2*r)*volume (shell j))*f w := by
    have e : (fun z => K (z,w)) = (timeWindow w.1 r).indicator (fun _ => f w) := by
      funext z
      simp only [K,Set.indicator,timeWindow,Set.mem_preimage,mem_closedBall,dist_comm w.1 z.1]
    rw [e,lintegral_indicator (measurable_timeWindow _ _),setLIntegral_const,window_measure,mul_comm]
  simp_rw [hin]
  rw [lintegral_lintegral_swap (f := fun z w => K (z,w)) hK.aemeasurable]
  simp_rw [hout]
  exact lintegral_const_mul _ hf

end ChaplyginBlowup.Dyadic

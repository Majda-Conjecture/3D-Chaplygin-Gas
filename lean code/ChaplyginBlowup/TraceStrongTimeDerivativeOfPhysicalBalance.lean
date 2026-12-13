import ChaplyginBlowup.TraceStrongTimeDerivativeAllWords
import ChaplyginBlowup.AcousticWeakBalanceCongr
import ChaplyginBlowup.ProductL2Swap

/-! Identify physical spacetime representatives before deriving the strong
time rates of the same continuous spatial traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

theorem eq_jointTraceL2_of_slices {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    {T : ℝ} (hT : 0 ≤ T) (U : Trace T (HilbertSpatialL2 K)) {P : SpaceTime → K}
    (hP : AEStronglyMeasurable P ((timeMeasure T).prod (volume : Measure Space)))
    (h : ∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
      (traceExtension (E := HilbertSpatialL2 K) hT U t : Space → K)) :
    P =ᵐ[(timeMeasure T).prod (volume : Measure Space)] jointTraceL2 hT U := by
  apply ae_eq_of_ae_ae_eq hP (Lp.aestronglyMeasurable (jointTraceL2 hT U))
  filter_upwards [h,jointTraceL2_slice_ae hT U,traceToLp_ae hT U] with t ht hs hU
  rw [hU] at hs
  exact ht.trans hs.symm

theorem eq_jointTraceL2_of_closed_slices {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    {T : ℝ} (hT : 0 ≤ T) (U : Trace T (HilbertSpatialL2 K)) {P : SpaceTime → K}
    (hP : AEStronglyMeasurable P ((timeMeasure T).prod (volume : Measure Space)))
    (h : ∀ t : Icc (0:ℝ) T, (U t : Space → K) =ᵐ[volume] fun x => P (t,x)) :
    P =ᵐ[(timeMeasure T).prod (volume : Measure Space)] jointTraceL2 hT U := by
  apply eq_jointTraceL2_of_slices hT U hP
  have hI : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hI] with t ht
  have ht' : t ∈ Icc (0:ℝ) T := ⟨ht.1.le,ht.2⟩
  rw [traceExtension,projIcc_of_mem hT ht']
  exact (h ⟨t,ht'⟩).symm

set_option maxHeartbeats 6500000 in
/-- Apply the strong time readout directly to physical fields when the same
solution, flux and source are represented by their continuous spatial traces. -/
theorem WeakBalanceOn.trace_allSpatialWords_of_physical_balance {T : ℝ} (hT : 0 < T)
    {u b : SpaceTime → ℝ} {a : SpaceTime → Space} (h : WeakBalanceOn (Ioo 0 T) u a b)
    (U B : List Space → Trace T ScalarL2) (A : List Space → Trace T (HilbertSpatialL2 Space))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hA : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => A w t))
    (hB : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => B w t))
    (hum : AEStronglyMeasurable u ((timeMeasure T).prod (volume : Measure Space)))
    (ham : AEStronglyMeasurable a ((timeMeasure T).prod (volume : Measure Space)))
    (hbm : AEStronglyMeasurable b ((timeMeasure T).prod (volume : Measure Space)))
    (hu : ∀ t : Icc (0:ℝ) T, (U [] t : Space → ℝ) =ᵐ[volume] fun x => u (t,x))
    (ha : ∀ t : Icc (0:ℝ) T, (A [] t : Space → Space) =ᵐ[volume] fun x => a (t,x))
    (hb : ∀ t : Icc (0:ℝ) T, (B [] t : Space → ℝ) =ᵐ[volume] fun x => b (t,x)) :
    ∀ (w : List Space) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w))
      (B w t+∑ i : Fin 3, spatialComponent i (A (axis i::w) t)) (Icc 0 T) t :=
  (h.congr_slab (eq_jointTraceL2_of_closed_slices hT.le (U []) hum hu)
    (eq_jointTraceL2_of_closed_slices hT.le (A []) ham ha)
    (eq_jointTraceL2_of_closed_slices hT.le (B []) hbm hb)).trace_allSpatialWords_hasDerivWithinAt
      hT U B A hU hB hA

end ChaplyginBlowup.Acoustic

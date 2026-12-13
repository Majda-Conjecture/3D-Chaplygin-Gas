import ChaplyginBlowup.SoundConservativeStrongTime
import ChaplyginBlowup.TraceStrongTimeDerivativeOfPhysicalBalance

/-! Link the same physical spacetime solution and its actual columns to
the strong derivative of the continuous solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13000000 in
theorem soundConservativeRateTrace_hasDerivWithinAt_of_physical {T : ℝ} (hT : 0 < T)
    (U B : List Space → Trace T EnergySpace) (A : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hB : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => B w t))
    (hA : ∀ (i : Fin 3) m t, HasSpatialWeakDerivativesTo m (fun w => A i w t))
    (u b : SpaceTime → AcousticFibre) (a : Fin 3 → SpaceTime → AcousticFibre)
    (h : ∀ i, WeakBalanceOn (Ioo 0 T) (fun z => soundFibreCoordinate i (u z))
      (fun z => ∑ j : Fin 3, soundFibreCoordinate i (a j z) • axis j)
      (fun z => soundFibreCoordinate i (b z)))
    (hum : AEStronglyMeasurable u ((timeMeasure T).prod (volume : Measure Space)))
    (hbm : AEStronglyMeasurable b ((timeMeasure T).prod (volume : Measure Space)))
    (ham : ∀ i, AEStronglyMeasurable (fun z => ∑ j : Fin 3, soundFibreCoordinate i (a j z) • axis j)
      ((timeMeasure T).prod (volume : Measure Space)))
    (hu : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (U []) t : Space → AcousticFibre))
    (hb : ∀ᵐ t ∂timeMeasure T, (fun x => b (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (B []) t : Space → AcousticFibre))
    (ha : ∀ j, ∀ᵐ t ∂timeMeasure T, (fun x => a j (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (A j []) t : Space → AcousticFibre)) :
    ∀ (w : List Space) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w))
      (soundConservativeRateTrace B A w t) (Icc 0 T) t := by
  apply soundConservativeRateTrace_hasDerivWithinAt hT U B A hU hB hA
  intro i
  let P := soundFibreCoordinate i
  let aRow := soundConservativeFluxRowTrace i (fun j => A j [])
  have hComp (V : Trace T EnergySpace) (v : SpaceTime → AcousticFibre)
      (hvm : AEStronglyMeasurable v ((timeMeasure T).prod (volume : Measure Space)))
      (hv : ∀ᵐ t ∂timeMeasure T, (fun x => v (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT.le V t : Space → AcousticFibre)) :
      (fun z => P (v z)) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
        jointTraceL2 hT.le (soundFibreCoordinateTrace i V) := by
    apply eq_jointTraceL2_of_slices hT.le _ (P.continuous.comp_aestronglyMeasurable hvm)
    filter_upwards [hv] with t ht
    let s := projIcc 0 T hT.le t
    change (fun x => P (v (t,x))) =ᵐ[volume] (soundFibreCoordinateTrace i V s : Space → ℝ)
    filter_upwards [ht,soundFibreCoordinateTrace_ae i V s] with x hx hC
    exact (congrArg P hx).trans hC.symm
  have hRow : (fun z => ∑ j : Fin 3, P (a j z) • axis j) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      jointTraceL2 hT.le aRow := by
    apply eq_jointTraceL2_of_slices hT.le aRow (ham i)
    filter_upwards [ae_all_iff.mpr ha] with t ht
    let s := projIcc 0 T hT.le t
    change (fun x => ∑ j : Fin 3, P (a j (t,x)) • axis j) =ᵐ[volume] (aRow s : Space → Space)
    filter_upwards [ae_all_iff.mpr ht,soundConservativeFluxRowTrace_ae i (fun j => A j []) s]
      with x hx hR
    rw [show aRow s x = ∑ j : Fin 3, P (A j [] s x) • axis j from hR]
    exact Finset.sum_congr rfl fun j _ => by rw [show a j (t,x) = A j [] s x from hx j]
  exact (h i).congr_slab (hComp (U []) u hum hu) hRow (hComp (B []) b hbm hb)

end ChaplyginBlowup.Acoustic

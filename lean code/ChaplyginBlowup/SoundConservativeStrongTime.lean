import ChaplyginBlowup.SoundConservativeFluxTrace

/-! Read the time derivative in the full physical fibre from the four
actual conservative scalar balances. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 10000000 in
theorem soundConservativeRateTrace_hasDerivWithinAt {T : ℝ} (hT : 0 < T)
    (U B : List Space → Trace T EnergySpace) (A : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hB : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => B w t))
    (hA : ∀ (i : Fin 3) m t, HasSpatialWeakDerivativesTo m (fun w => A i w t))
    (h : ∀ i, WeakBalanceOn (Ioo 0 T) (jointTraceL2 hT.le (soundFibreCoordinateTrace i (U [])))
      (jointTraceL2 hT.le (soundConservativeFluxRowTrace i (fun j => A j [])))
      (jointTraceL2 hT.le (soundFibreCoordinateTrace i (B [])))) :
    ∀ (w : List Space) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w))
      (soundConservativeRateTrace B A w t) (Icc 0 T) t := by
  intro w t
  apply trace_hasDerivWithinAt_of_fibreCoordinates hT.le soundFibreCoordinate
    soundFibreCoordinateInsert sum_soundFibreCoordinateInsert
  intro i
  let P := soundFibreCoordinate i
  let p (X : List Space → Trace T EnergySpace) (l : List Space) :=
    soundFibreCoordinateTrace i (X l)
  let v (l : List Space) := soundConservativeFluxRowTrace i (fun j => A j l)
  have hp (X : List Space → Trace T EnergySpace)
      (hX : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => X l t)) (m : ℕ) (s : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo m (fun l => p X l s) :=
    fun l d hl => (hX m s l d hl).compLpL P
  have hV (m : ℕ) (s : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (fun l => v l s) := by
    intro l e hl
    simp only [v,soundConservativeFluxRowTrace,ContinuousMap.sum_apply]
    change IsSpatialWeakDerivative e (∑ j : Fin 3, spatialAxisInsert j (p (A j) l s))
      (∑ j : Fin 3, spatialAxisInsert j (p (A j) (e::l) s))
    have hTerm (j : Fin 3) : IsSpatialWeakDerivative e
        (spatialAxisInsert j (p (A j) l s)) (spatialAxisInsert j (p (A j) (e::l) s)) :=
      (hp (A j) (hA j) m s l e hl).compLpL ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis j))
    classical
    induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
    | empty => simp [IsSpatialWeakDerivative]
    | @insert j q hj ih =>
      simpa only [Finset.sum_insert hj] using (hTerm j).add ih
  have hD := (h i).trace_allSpatialWords_hasDerivWithinAt hT (p U) (p B) v (hp U hU) (hp B hB) hV w t
  have he : (P.compLpL 2 (volume : Measure Space)) (soundConservativeRateTrace B A w t) =
      p B w t+∑ j : Fin 3, spatialComponent j (v (axis j::w) t) := by
    simp only [v,spatialComponent_soundConservativeFluxRowTrace,soundConservativeRateTrace,
      ContinuousMap.add_apply,ContinuousMap.sum_apply,map_add,map_sum]
    rfl
  rw [he]
  exact hD

end ChaplyginBlowup.Acoustic

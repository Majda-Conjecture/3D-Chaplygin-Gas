import ChaplyginBlowup.SoundConservativeFibreRows
import ChaplyginBlowup.TraceStrongTimeDerivativeCoordinates
import ChaplyginBlowup.TraceFluxSpatialWords

/-! Trace operations for the same four-component conservative solution,
with the actual weak spatial words in every flux column. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

def soundFibreCoordinateTrace {T : ℝ} (i : Option (Fin 3)) (U : Trace T EnergySpace) :
    Trace T ScalarL2 :=
  ((soundFibreCoordinate i).compLpL 2 (volume : Measure Space)).compLeftContinuous ℝ (Icc 0 T) U

def soundConservativeFluxRowTrace {T : ℝ} (i : Option (Fin 3)) (A : Fin 3 → Trace T EnergySpace) :
    Trace T SpatialL2 :=
  ∑ j : Fin 3, (spatialAxisInsert j).compLeftContinuous ℝ (Icc 0 T)
    (soundFibreCoordinateTrace i (A j))

theorem soundFibreCoordinateTrace_ae {T : ℝ} (i : Option (Fin 3))
    (U : Trace T EnergySpace) (t : Icc (0:ℝ) T) :
    (soundFibreCoordinateTrace i U t : Space → ℝ) =ᵐ[volume] fun x => soundFibreCoordinate i (U t x) :=
  (soundFibreCoordinate i).coeFn_compLpL (U t)

theorem soundConservativeFluxRowTrace_ae {T : ℝ} (i : Option (Fin 3))
    (A : Fin 3 → Trace T EnergySpace) (t : Icc (0:ℝ) T) :
    (soundConservativeFluxRowTrace i A t : Space → Space) =ᵐ[volume]
      fun x => ∑ j : Fin 3, soundFibreCoordinate i (A j t x) • axis j := by
  let p (j : Fin 3) := soundFibreCoordinateTrace i (A j) t
  let L (j : Fin 3) := spatialAxisInsert j (p j)
  have hSum : soundConservativeFluxRowTrace i A t = ∑ j : Fin 3, L j := by
    simp only [soundConservativeFluxRowTrace,ContinuousMap.sum_apply]
    rfl
  rw [hSum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ L,
    ae_all_iff.mpr (fun j => spatialAxisInsert_ae j (p j)),
    ae_all_iff.mpr (fun j => soundFibreCoordinateTrace_ae i (A j) t)] with x hx hL hp
  rw [show (∑ j, L j) x = ∑ j, L j x from hx]
  simp only [L,hL,p,hp]

private theorem axis_projection (i j : Fin 3) :
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (axis j) = if i = j then 1 else 0 := by
  simp [axis,PiLp.single_apply]

theorem spatialComponent_soundConservativeFluxRowTrace {T : ℝ} (i : Option (Fin 3))
    (A : Fin 3 → Trace T EnergySpace) (j : Fin 3) (t : Icc (0:ℝ) T) :
    spatialComponent j (soundConservativeFluxRowTrace i A t) = soundFibreCoordinateTrace i (A j) t := by
  let f (k : Fin 3) := soundFibreCoordinateTrace i (A k) t
  have he (k : Fin 3) : spatialComponent j (spatialAxisInsert k (f k)) =
      if j = k then f k else 0 := by
    apply Lp.ext
    filter_upwards [spatialComponent_ae j (spatialAxisInsert k (f k)),spatialAxisInsert_ae k (f k),
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure Space))] with x hx hk h0
    rw [hx,hk]
    change ((f k x) • axis k : Space) j = _
    have hp := axis_projection j k
    change axis k j = _ at hp
    change (f k x)*axis k j = _
    rw [hp]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero,h0]
      rfl
  simp only [soundConservativeFluxRowTrace,ContinuousMap.sum_apply,compLeftContinuous_apply,map_sum]
  change (∑ k : Fin 3, spatialComponent j (spatialAxisInsert k (f k))) = f j
  simp only [he,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The source plus the divergence of the same continuous flux columns. -/
def soundConservativeRateTrace {T : ℝ} (B : List Space → Trace T EnergySpace)
    (A : Fin 3 → List Space → Trace T EnergySpace) (w : List Space) : Trace T EnergySpace :=
  B w+∑ j : Fin 3, A j (axis j::w)

theorem hasSpatialWeakDerivativesTo_soundConservativeRateTrace {T : ℝ} {n : ℕ}
    (B : List Space → Trace T EnergySpace) (A : Fin 3 → List Space → Trace T EnergySpace)
    (t : Icc (0:ℝ) T)
    (hB : HasSpatialWeakDerivativesTo n (fun w => B w t))
    (hA : ∀ i, HasSpatialWeakDerivativesTo (n+1) (fun w => A i w t)) :
    HasSpatialWeakDerivativesTo n (fun w => soundConservativeRateTrace B A w t) := by
  intro w e hw
  simp only [soundConservativeRateTrace,ContinuousMap.add_apply,ContinuousMap.sum_apply]
  apply (hB w e hw).add
  have hTerm (j : Fin 3) : IsSpatialWeakDerivative e (A j (axis j::w) t) (A j (axis j::e::w) t) := by
    have h₁ := hA j (axis j::w) e (by simp; omega)
    have h₂ := hA j (e::w) (axis j) (by simp; omega)
    have he := IsSpatialWeakDerivative.mixed_eq (hA j w (axis j) (by omega))
      (hA j w e (by omega)) h₁ h₂
    change A j (axis j::e::w) t = A j (e::axis j::w) t at he
    rw [he]
    exact h₁
  classical
  induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
  | empty => simp [IsSpatialWeakDerivative]
  | @insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using (hTerm j).add ih

end ChaplyginBlowup.Acoustic

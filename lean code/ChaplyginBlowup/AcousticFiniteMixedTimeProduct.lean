import ChaplyginBlowup.AcousticSymmetricCoefficient
import ChaplyginBlowup.FiniteHilbertMatrixProduct
import ChaplyginBlowup.TimeL2FromBoundedSpatialSlices

/-! Turn finite mixed matrix products of an actual trace into source fields in time L². -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 17000000 in
/-- Use finite L² coefficient derivatives and only a continuous bounded
zeroth multiplier. No highest-order uniform coefficient norm enters. -/
theorem exists_timeL2_acousticMixedMatrixProduct_with_reps
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 ≤ T) {m : ℕ}, 5 ≤ m →
    ∀ (A : Icc (0:ℝ) T → Space → AcousticFibre →L[ℝ] AcousticFibre),
      (∀ t, ContDiff ℝ ∞ (A t)) →
    ∀ (L₀ : Trace T (EnergySpace →L[ℝ] EnergySpace)),
      (∀ t (u : EnergySpace), (L₀ t u : Space → AcousticFibre) =ᵐ[volume] fun x => A t x (u x)) →
    ∀ {B : ℝ}, 0 < B →
      (∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)), w.length ≤ m →
        let a := orderedDerivative (w.map axis) (hilbertOperatorEntries basis ∘ A t)
        MemLp a 2 (volume : Measure Space) ∧ lpNorm a 2 volume ≤ B) →
    ∀ (X : List Space → Trace T EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => X l t)) →
    ∀ {M : ℝ}, 0 ≤ M →
      (∀ w : List (Fin 3), w.length ≤ m → ‖X (w.map axis)‖ ≤ M) →
    ∃ V : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = A (projIcc 0 T hT t) x (traceToLp hT (X []) t x)) ∧
      (∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT t
        (V (w.map axis) t : Space → AcousticFibre) =ᵐ[volume]
          matrixProductWord (A s) (fun l => X l s) w) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ‖V (w.map axis)‖ ≤ Real.sqrt T*((2:ℝ)^m*C*B*M) := by
  classical
  obtain ⟨K,hK,hProd⟩ := exists_hilbertMatrixProduct_slice_words_with_reps basis
  refine ⟨2*K,mul_pos (by norm_num) hK,?_⟩
  intro T hT m hm A hA L₀ hL₀ B hB hCoeff X hX M hM hWord
  let I := Icc (0:ℝ) T
  have hXb (t : I) (j : ℕ) (hj : j ≤ m) : spatialWordMaximum (fun l => X l t) j ≤ M := by
    apply Finset.sup'_le
    intro i _
    exact ((X ((List.ofFn i).map axis)).norm_coe_le_norm t).trans
      (hWord (List.ofFn i) (by simpa only [List.length_ofFn] using hj))
  choose U hU hU₀ hUrep hUb using fun t : I =>
    hProd hm le_rfl (A t) (hA t) (fun l => X l t) (hX t) (fun w hw => (hCoeff t w hw).1)
  have hUeq (t : I) : U t [] = L₀ t (X [] t) :=
    Lp.ext ((hU₀ t).trans (hL₀ t (X [] t)).symm)
  have hUc : Continuous (fun t : I => U t []) :=
    (L₀.continuous.clm_apply (X []).continuous).congr (fun t => (hUeq t).symm)
  have hCap (t : I) (w : List (Fin 3)) (hw : w.length ≤ m) :
      ‖U t (w.map axis)‖ ≤ (2:ℝ)^m*(2*K)*B*M := by
    have he := hUb t le_rfl le_rfl hB hB.le hM hM (fun j hj => (hCoeff t j hj).2)
      (fun j hj => (hCoeff t j hj).2) (hXb t) (hXb t) w hw
    exact he.trans_eq (by ring)
  obtain ⟨V,hV,hVrep,hVb⟩ := exists_timeL2_spatialJets_of_boundedSlices_with_word_reps
    hT (by positivity) m U hUc hU hCap
  refine ⟨V,hV,?_,?_,hVb⟩
  · filter_upwards [hVrep [] (Nat.zero_le m),traceToLp_ae hT (X [])] with t ht hx
    change V [] t = U (projIcc 0 T hT t) [] at ht
    change traceToLp hT (X []) t = X [] (projIcc 0 T hT t) at hx
    rw [ht,hx]
    exact hU₀ (projIcc 0 T hT t)
  · intro w hw
    filter_upwards [hVrep w hw] with t ht
    rw [ht]
    exact hUrep (projIcc 0 T hT t) w hw

set_option maxHeartbeats 4200000 in
/-- The finite mixed product keeps the original zeroth field and norm bounds. -/
theorem exists_timeL2_acousticMixedMatrixProduct
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 ≤ T) {m : ℕ}, 5 ≤ m →
    ∀ (A : Icc (0:ℝ) T → Space → AcousticFibre →L[ℝ] AcousticFibre),
      (∀ t, ContDiff ℝ ∞ (A t)) →
    ∀ (L₀ : Trace T (EnergySpace →L[ℝ] EnergySpace)),
      (∀ t (u : EnergySpace), (L₀ t u : Space → AcousticFibre) =ᵐ[volume] fun x => A t x (u x)) →
    ∀ {B : ℝ}, 0 < B →
      (∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)), w.length ≤ m →
        let a := orderedDerivative (w.map axis) (hilbertOperatorEntries basis ∘ A t)
        MemLp a 2 (volume : Measure Space) ∧ lpNorm a 2 volume ≤ B) →
    ∀ (X : List Space → Trace T EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => X l t)) →
    ∀ {M : ℝ}, 0 ≤ M →
      (∀ w : List (Fin 3), w.length ≤ m → ‖X (w.map axis)‖ ≤ M) →
    ∃ V : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = A (projIcc 0 T hT t) x (traceToLp hT (X []) t x)) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ‖V (w.map axis)‖ ≤ Real.sqrt T*((2:ℝ)^m*C*B*M) := by
  obtain ⟨C,hC,hProduct⟩ := exists_timeL2_acousticMixedMatrixProduct_with_reps basis
  refine ⟨C,hC,?_⟩
  intro T hT m hm A hA L₀ hL₀ B hB hCoeff X hX M hM hWord
  obtain ⟨V,hV,hBase,_,hBound⟩ := hProduct hT hm A hA L₀ hL₀ hB hCoeff X hX hM hWord
  exact ⟨V,hV,hBase,hBound⟩

end ChaplyginBlowup.Acoustic

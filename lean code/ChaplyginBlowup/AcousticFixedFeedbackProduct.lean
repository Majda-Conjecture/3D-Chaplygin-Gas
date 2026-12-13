import ChaplyginBlowup.AcousticFeedbackCommutatorWord
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.AcousticPredecessorPressureSource

/-! Actual bounded feedback products of the original fixed-order traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12500000 in
/-- Construct the full ordered product using bounded multiplier words.
Its decomposition keeps the leading multiplier and all commutator terms. -/
theorem exists_fixedFeedback_timeJets_with_commutator
    {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    (Q : Icc (0:ℝ) T → Space → AcousticFibre →L[ℝ] AcousticFibre)
    (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (hQj : HasContinuousBoundedSpatialDerivativesTo m Q)
    (U : List Space → Trace T EnergySpace) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    ∃ V : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = Q (projIcc 0 T hT t) x (traceToLp hT (U []) t x)) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT t
        let l := w.map axis
        ∀ᵐ x ∂(volume : Measure Space), V l t x = Q s x (U l s x)+
          acousticFeedbackCommutatorWord (Q s) (fun j => U j s) w x := by
  obtain ⟨M,hM,hRule⟩ := exists_finite_spatialMultiplierTrace Q hQ hQj
  obtain ⟨Z,hZ,hZ₀,hZrep⟩ := exists_trace_spatialJets_of_multiplierTrace Q M hM hRule U hU
  let V (l : List Space) := traceToLp hT (Z l)
  refine ⟨V,(predecessor_traceToLp_spatialWord_bound hT Z hZ).1,?_,?_⟩
  · filter_upwards [traceToLp_ae hT (Z []),traceToLp_ae hT (U [])] with t hV hUt
    change V [] t = Z [] (projIcc 0 T hT t) at hV
    rw [hV,hUt]
    exact hZ₀ _
  · intro w hw
    let l := w.map axis
    let p := projIcc 0 T hT
    filter_upwards [traceToLp_ae hT (Z l)] with t hV
    let U₀ (j : List Space) := U j (p t)
    let A (j : List Space) := M j (p t)
    let C := spatialWeakCommutator A U₀ l
    have hC : (C : Space → AcousticFibre) =ᵐ[volume] acousticFeedbackCommutatorWord (Q (p t)) U₀ w :=
      acousticFeedbackCommutatorWord_ae_of_multiplier (Q (p t)) A U₀ w
        (fun j hj => hM j (hj.trans hw) (p t))
    change V l t = Z l (p t) at hV
    change ∀ᵐ x ∂(volume : Measure Space), V l t x = Q (p t) x (U₀ l x)+
      acousticFeedbackCommutatorWord (Q (p t)) U₀ w x
    rw [hV,hZrep]
    change ∀ᵐ x ∂(volume : Measure Space), spatialWeakOrderedProduct A U₀ l x = _
    rw [spatialWeakOrderedProduct_eq]
    filter_upwards [Lp.coeFn_add (A [] (U₀ l)) C,hM [] (Nat.zero_le m) (p t) (U₀ l),hC]
      with x hAdd hP hL
    change (A [] (U₀ l)+C) x = _
    change (A [] (U₀ l)+C) x = A [] (U₀ l) x+C x at hAdd
    exact hAdd.trans (congrArg₂ (· + ·) hP hL)

end ChaplyginBlowup.Acoustic

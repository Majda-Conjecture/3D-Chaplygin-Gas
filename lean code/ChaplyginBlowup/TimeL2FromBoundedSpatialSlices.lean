import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.TimeSpatialJetMeasurability

/-! Lift a bounded finite family of actual spatial derivatives from
individual time slices to the time L² source space. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9000000 in
/-- The measurable underlying field determines its spatial jets in time L².
Every coordinate word gains precisely the square root of the slab length. -/
theorem exists_timeL2_spatialJets_of_boundedSlices_with_word_reps {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (m : ℕ) (V : Icc (0:ℝ) T → List Space → HilbertSpatialL2 E)
    (hV₀ : Continuous (fun t => V t []))
    (hV : ∀ t, HasSpatialWeakDerivativesTo m (V t))
    (hCap : ∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)), w.length ≤ m → ‖V t (w.map axis)‖ ≤ B) :
    ∃ U : List Space → TimeL2 T (HilbertSpatialL2 E),
      HasTimeL2SpatialWeakDerivativesTo m U ∧
      (∀ w : List (Fin 3), w.length ≤ m →
        ∀ᵐ t ∂timeMeasure T, U (w.map axis) t = V (projIcc 0 T hT t) (w.map axis)) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ‖U (w.map axis)‖ ≤ Real.sqrt T*B := by
  classical
  let p := projIcc 0 T hT
  let P (l : List Space) (t : ℝ) := V (p t) l
  obtain ⟨F,hF⟩ := exists_timeL2_finiteSpatialJets (m := m) P
    (hV₀.comp continuous_projIcc).aestronglyMeasurable
    (fun t _ => hV (p t)) (fun w hw => ⟨B,fun t _ => hCap (p t) w hw⟩)
  let D (w : List (Fin 3)) := if hw : w.length ≤ m then F w hw else 0
  have hRep (w : List (Fin 3)) (hw : w.length ≤ m) :
      ∀ᵐ t ∂timeMeasure T, D w t = P (w.map axis) t := by
    filter_upwards [hF w hw] with t ht
    rw [show D w = F w hw from dif_pos hw]
    exact ht
  have hDeriv : ∀ᵐ t ∂timeMeasure T, ∀ w : List (Fin 3), w.length < m →
      ∀ i : Fin 3, IsSpatialWeakDerivative (axis i) (D w t) (D (i::w) t) := by
    rw [ae_all_iff]
    intro w
    rw [ae_all_iff]
    intro hw
    rw [ae_all_iff]
    intro i
    have hwi : (i::w).length ≤ m := Nat.succ_le_of_lt hw
    filter_upwards [hRep w hw.le,hRep (i::w) hwi] with t ht hs
    rw [ht,hs]
    exact hV (p t) (w.map axis) (axis i) (by simpa only [List.length_map] using hw)
  let U (l : List Space) := coordinateJetEvaluation l D
  refine ⟨U,fun l e hl => coordinateJetEvaluation_timeL2_finiteWeakDerivative D hDeriv l hl e,?_,?_⟩
  · intro w hw
    rw [show U (w.map axis) = D w from coordinateJetEvaluation_map_axis _ _]
    exact hRep w hw
  · intro w hw
    rw [show U (w.map axis) = D w from coordinateJetEvaluation_map_axis _ _]
    let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure,Real.volume_Ioc]⟩
    have hNorm := Lp.norm_le_of_ae_bound (p := 2) (f := D w) hB (by
      filter_upwards [hRep w hw] with t ht
      rw [show D w t = P (w.map axis) t from ht]
      exact hCap (p t) w hw)
    have hvol : ((measureUnivNNReal (timeMeasure T)) : ℝ) = T := by
      change ((timeMeasure T) univ).toReal = T
      rw [show (timeMeasure T) univ = ENNReal.ofReal T by simp [timeMeasure,Real.volume_Ioc],
        ENNReal.toReal_ofReal hT]
    have hEq : ((measureUnivNNReal (timeMeasure T)) : ℝ) ^ (1/2 : ℝ) = Real.sqrt T := by
      rw [hvol,Real.sqrt_eq_rpow]
    rw [← hEq]
    convert hNorm using 1
    norm_num

set_option maxHeartbeats 3300000 in
/-- Lift the actual slice derivatives to time L² with the original zeroth
representative and the same coordinate norm bound. -/
theorem exists_timeL2_spatialJets_of_boundedSlices {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (m : ℕ) (V : Icc (0:ℝ) T → List Space → HilbertSpatialL2 E)
    (hV₀ : Continuous (fun t => V t []))
    (hV : ∀ t, HasSpatialWeakDerivativesTo m (V t))
    (hCap : ∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)), w.length ≤ m → ‖V t (w.map axis)‖ ≤ B) :
    ∃ U : List Space → TimeL2 T (HilbertSpatialL2 E),
      HasTimeL2SpatialWeakDerivativesTo m U ∧
      (∀ᵐ t ∂timeMeasure T, U [] t = V (projIcc 0 T hT t) []) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ‖U (w.map axis)‖ ≤ Real.sqrt T*B := by
  obtain ⟨U,hU,hRep,hNorm⟩ := exists_timeL2_spatialJets_of_boundedSlices_with_word_reps hT hB m V hV₀ hV hCap
  exact ⟨U,hU,hRep [] (Nat.zero_le m),hNorm⟩

end ChaplyginBlowup.TimeSobolev

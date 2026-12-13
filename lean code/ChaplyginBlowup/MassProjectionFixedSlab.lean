import ChaplyginBlowup.MassProjectionFixedOrder
import ChaplyginBlowup.MassProjectionSoundSlab

/-! Apply the fixed-order mass projection estimate on actual spatial
slices, keeping the given time-L² field and its mass projection. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 9500000 in
theorem exists_massProjection_fixedSlabSobolev {T κ d B : ℝ} {m : ℕ}
    (hκ : 0 < κ) (hd : 0 ≤ d) (hB : 0 ≤ B) (ρ : SpaceTime → ℝ)
    (hρ : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => ρ (t,x)))
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, κ ≤ ρ (t,x) ∧ ρ (t,x) ≤ d)
    (hA : ∀ t ∈ Ioo 0 T, ∀ l : List Space, l.length ≤ m →
      MemLp (orderedDerivative l (densityOperator (fun x => ρ (t,x)))) ∞ (volume : Measure Space))
    (hDiff : ∀ t ∈ Ioo 0 T, ∀ l : List Space, l.length < m →
      let A := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
      ContDiff ℝ 1 A ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hCap : ∀ t ∈ Ioo 0 T, ∀ I : List (Fin 3), I ≠ [] → I.length ≤ m →
      ∀ᵐ x ∂volume, ‖orderedDerivative (I.map axis) (densityOperator (fun y => ρ (t,y))) x‖ ≤ B)
    (X : List Space → spaceFirstL2 T) (hX : HasSpatialWeakDerivativesTo m X)
    (Y : TimeL2 T SpatialL2) (grad : Bool)
    (hY : IsPhysicalSlabProjection ρ grad ((slabSpatialSlices T).symm (X [])) Y) :
    let C := (1+(2:ℝ)^m*B/κ)^m*((κ+d)/κ)
    ∃ U : List Space → spaceFirstL2 T, U [] = slabSpatialSlices T Y ∧
      HasSpatialWeakDerivativesTo m U ∧
      labelTimeSobolevNorm U m ≤ (2:ℝ)^m*(1+C)*(3:ℝ)^(m+1)*labelTimeSobolevNorm X m := by
  intro C
  let F := spatialWordTimeControl X m
  let H : TimeL2 T ℝ := (1+C) • F
  let S := slabSpatialSlices T
  let τ := timeMeasure T
  have hs : ∀ᵐ t ∂τ, ∃ W : List Space → SpatialL2, W [] = Y t ∧
      HasSpatialWeakDerivativesTo m W ∧
      (∀ I : List (Fin 3), I.length ≤ m → ‖W (I.map axis)‖ ≤ H t) ∧
      (∀ I : List (Fin 3), I.length ≤ m → ‖W (I.map axis)‖ ≤ H t) := by
    filter_upwards [hY,ae_timeInterior T,ae_coordinateWord_weakDerivative_slices hX,
      spatialWordTimeControl_dominates X m,Lp.coeFn_smul (1+C) F] with t hYt ht hDer hF hH
    let raw (l : List Space) := S.symm (X l) t
    let q (l : List Space) := coordinateJetEvaluation l (fun i : List (Fin 3) => raw (i.map axis))
    have hq : HasSpatialWeakDerivativesTo m q := fun l e hl =>
      coordinateJetEvaluation_finiteWeakDerivative _ hDer l hl e
    have hqN (I : List (Fin 3)) (hI : I.length ≤ m) : ‖q (I.map axis)‖ ≤ F t := by
      rw [show q (I.map axis) = raw (I.map axis) from coordinateJetEvaluation_map_axis I _]
      exact (by
        simpa only [List.ofFn_get] using (norm_weakWord_le_maximum raw I.get).trans (hF.2 I.length hI))
    obtain ⟨u,J,hu,hJ,hPr,hU⟩ := exists_massProjection_fixed_word_bounds (hρ t ht) hκ
      (hRange t ht) hB (hA t ht) (hDiff t ht) (hCap t ht) q hq hF.1 hqN
    let μ := massMeasure (fun x => ρ (t,x))
    obtain ⟨J',hJ',hY'⟩ := hYt
    have hSame : J' = J := by
      ext1 f
      exact Lp.ext ((hJ' f).trans (hJ f).symm)
    rw [hSame] at hY'
    obtain ⟨_,hCompare⟩ := volume_le_massMeasure hκ (fun x => (hRange t ht x).1)
    have hac : (volume : Measure Space) ≪ μ := Measure.absolutelyContinuous_of_le_smul hCompare
    have hInj : Function.Injective J := by
      intro f g h
      have hRep := hJ f
      rw [h] at hRep
      exact Lp.ext (hac.ae_le (hRep.symm.trans (hJ g)))
    have hqBase : q [] = S.symm (X []) t := coordinateJetEvaluation_map_axis [] _
    let W := if grad then u else q-u
    have hW₀ : W [] = Y t := by
      apply hInj
      cases grad with
      | false =>
        change J (q []-u []) = J (Y t)
        rw [map_sub,hPr,hqBase]
        exact hY'.symm
      | true =>
        change J (u []) = J (Y t)
        rw [hPr,hqBase]
        exact hY'.symm
    have hW : HasSpatialWeakDerivativesTo m W := by
      cases grad with
      | false => exact fun l e hl => (hq l e hl).sub (hu l e hl)
      | true => exact hu
    have hBound (I : List (Fin 3)) (hI : I.length ≤ m) : ‖W (I.map axis)‖ ≤ H t := by
      change H t = (1+C)*F t at hH
      rw [hH]
      cases grad with
      | false =>
        exact (hU I hI).1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hF.1)
      | true => exact (hU I hI).2
    exact ⟨W,hW₀,hW,hBound,hBound⟩
  obtain ⟨U,hU₀,hU,_,hS⟩ := exists_slabSobolev_of_slice_word_estimates (le_rfl (a := m)) Y H H hs
  refine ⟨U,hU₀,hU,hS.trans ?_⟩
  have hC : 0 ≤ 1+C := by dsimp only [C]; positivity
  have hF : ‖F‖ ≤ (3:ℝ)^(m+1)*labelTimeSobolevNorm X m :=
    norm_spatialWordTimeControl_le_of_wordMaximum X m (labelTimeSobolevNorm_nonneg _ _)
      (fun j hj => spatialWordMaximum_le_labelTimeSobolevNorm X hj)
  calc
    _ = (2:ℝ)^m*((1+C)*‖F‖) := by
      dsimp only [H]
      rw [norm_smul,Real.norm_of_nonneg hC]
    _ ≤ (2:ℝ)^m*((1+C)*((3:ℝ)^(m+1)*labelTimeSobolevNorm X m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hC) (by positivity)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic

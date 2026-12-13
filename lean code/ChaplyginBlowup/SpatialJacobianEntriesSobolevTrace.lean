import ChaplyginBlowup.SpatialOperatorEntries
import ChaplyginBlowup.AcousticContinuousPressureReadout
import ChaplyginBlowup.SpatialSobolevTraceBounds
import ChaplyginBlowup.SoundConservativeSpatialTraceRate

/-! Recover the genuine matrix of spatial derivatives from one continuous
vector trace, including both closed time endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 30000000 in
theorem exists_spatialJacobianEntries_sobolevTrace :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} (e : Icc (0:ℝ) T → Space → Space)
        (U : List Space → Trace T SpatialL2),
      (∀ t, ContDiff ℝ ∞ (e t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ t, (U [] t : Space → Space) =ᵐ[volume] e t) →
      ∃ E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries),
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => E w t)) ∧
        (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
          fun x => spatialOperatorEntries (fderiv ℝ (e t) x)) ∧
        ∀ m, ‖spatialSobolevTraceSize E m‖ ≤ (2:ℝ)^m*C*‖spatialSobolevTraceSize U (m+1)‖ := by
  let P (j : Fin 3) := spatialOperatorEntries.comp (smulRightL ℝ Space Space (EuclideanSpace.proj j))
  let C : ℝ := (∑ j : Fin 3, ‖P j‖)+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_lt_one
  refine ⟨C,hC,?_⟩
  intro T e U he hU hU₀
  let I := Icc (0:ℝ) T
  let L (j : Fin 3) := (P j).compLpL 2 (volume : Measure Space)
  let D (j : Fin 3) (w : List Space) := (L j).compLeftContinuous ℝ I (U (w++[axis j]))
  let E (w : List Space) := ∑ j : Fin 3, D j w
  have hD (j : Fin 3) (m : ℕ) (t : I) : HasSpatialWeakDerivativesTo m (fun w => D j w t) := by
    intro w d hw
    have hl : (w++[axis j]).length < m+1 := by simpa using hw
    exact IsSpatialWeakDerivative.compLpL (hU (m+1) t (w++[axis j]) d hl) (P j)
  have hD₀ (j : Fin 3) (t : I) : (D j [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
      fun x => P j (fderiv ℝ (e t) x (axis j)) := by
    have hRep := (hU 1 t).ae_eq_orderedDerivative_of_smoothBase (he t) (hU₀ t) [axis j] (by simp)
    filter_upwards [(P j).coeFn_compLpL (U [axis j] t),hRep] with x hx hRep'
    change (L j (U [axis j] t)) x = _
    rw [hx,hRep']
    rfl
  refine ⟨E,?_,?_,?_⟩
  · intro m t w d hw
    simp only [E,Fin.sum_univ_three]
    exact ((hD 0 m t w d hw).add (hD 1 m t w d hw)).add (hD 2 m t w d hw)
  · intro t
    have hAll : ∀ᵐ x ∂volume, ∀ j : Fin 3, D j [] t x = P j (fderiv ℝ (e t) x (axis j)) :=
      ae_all_iff.mpr (fun j => hD₀ j t)
    filter_upwards [hAll,Lp.coeFn_finsetSum Finset.univ (fun j => D j [] t)] with x hx hSum
    change (∑ j : Fin 3, D j [] t) x = _
    have hID (A : Space →L[ℝ] Space) :
        ∑ j : Fin 3, (EuclideanSpace.proj j : Space →L[ℝ] ℝ).smulRight (A (axis j)) = A := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [sum_apply,smulRight_apply,← map_smul,← map_sum]
      apply congrArg A
      change (∑ j : Fin 3, y j • axis j) = y
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
    calc
      _ = ∑ j : Fin 3, P j (fderiv ℝ (e t) x (axis j)) := by
        exact hSum.trans (by simp only [Finset.sum_apply,hx])
      _ = _ := by
        have he (j : Fin 3) : P j (fderiv ℝ (e t) x (axis j)) = spatialOperatorEntries
            ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).smulRight (fderiv ℝ (e t) x (axis j))) := rfl
        simp_rw [he]
        rw [← map_sum,hID]
  · intro m
    let B := ‖spatialSobolevTraceSize U (m+1)‖
    refine (spatialSobolevTraceSize_le_of_wordBounds m E (by positivity : 0 ≤ C*B) ?_).trans_eq (by
      dsimp only [B]
      ring)
    intro k hk w
    have hWord (j : Fin 3) : ‖D j ((List.ofFn w).map axis)‖ ≤ ‖P j‖*B := by
      apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ‖P j‖*B)).mpr
      intro t
      let J := List.ofFn w++[j]
      have hJ : J.length ≤ m+1 := by simpa [J] using Nat.succ_le_succ hk
      let y := U (((List.ofFn w).map axis)++[axis j])
      have hy : ‖y‖ ≤ B := by
        simpa only [List.ofFn_get,J,List.map_append,List.map_singleton] using
          norm_coordinate_traceWord_le_sobolevTraceSize U hJ J.get
      change ‖L j (y t)‖ ≤ _
      exact ((L j).le_of_opNorm_le ((P j).norm_compLpL_le (p := 2) (μ := volume)) (y t)).trans
        (mul_le_mul_of_nonneg_left ((y.norm_coe_le_norm t).trans hy) (norm_nonneg _))
    calc
      _ ≤ ∑ j : Fin 3, ‖P j‖*B := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => hWord j)
      _ = (∑ j : Fin 3, ‖P j‖)*B := by rw [Finset.sum_mul]
      _ ≤ C*B := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end ChaplyginBlowup.Acoustic

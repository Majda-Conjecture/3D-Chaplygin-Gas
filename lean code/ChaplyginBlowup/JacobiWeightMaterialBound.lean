import ChaplyginBlowup.AcousticWeightedCoefficientTransport
import ChaplyginBlowup.AcousticFeedbackPerturbation

/-! The material derivative of the fixed weight is an actual
coefficient in the ordinary Jacobi source. Its derivative norm follows
from the spatial weight and the velocity alone. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem norm_spatialOperator_le_of_axis_bound (A : Space →L[ℝ] Space)
    {B : ℝ} (hB : 0 ≤ B) (hAxis : ∀ i : Fin 3, ‖A (axis i)‖ ≤ B) :
    ‖A‖ ≤ 3*B := by
  apply opNorm_le_bound A (by positivity)
  intro x
  have hx : (∑ i : Fin 3, x i • axis i) = x := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hAx : A x = ∑ i : Fin 3,x i • A (axis i) := by
    conv_lhs => rw [← hx]
    rw [map_sum]
    simp only [map_smul]
  rw [hAx]
  calc
    _ ≤ ∑ i : Fin 3,‖x i • A (axis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3,‖x‖*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (hAxis i) (norm_nonneg _) (norm_nonneg _)
    _ = (3*B)*‖x‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

set_option maxHeartbeats 7200000 in
theorem orderedDerivative_materialLogGradient_lpNorm (a : ℝ) {R : ℝ} (hR : 0 < R)
    (v : SpaceTime → Space) (t : ℝ) (hv : ContDiff ℝ ∞ (fun x => v (t,x)))
    {n : ℕ} {N : ℝ}
    (hV : ∀ I : List (Fin 3), I.length ≤ n →
      let D := orderedDerivative (I.map axis) (fun x => v (t,x))
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ N)
    (I : List (Fin 3)) (hI : I.length ≤ n) :
    let D := orderedDerivative (I.map axis) (fun x => materialDerivative v
      (fun w : SpaceTime => conjugatingLogGradient a R w.2) (t,x))
    let K := (3*|a|)*(max 1 (R⁻¹))^(n+2)*(2:ℝ)^((n+2)^2)
    MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ (2:ℝ)^I.length*K*N := by
  intro D K
  let g := conjugatingLogGradient a R
  let H := fderiv ℝ g
  let W := max 1 (R⁻¹)
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  have hH : ContDiff ℝ ∞ H := hg.fderiv_right (m := ∞) (by simp)
  have hHbd (J : List (Fin 3)) (hJ : J.length ≤ n) (x : Space) :
      ‖orderedDerivative (J.map axis) H x‖ ≤ K := by
    let G := |a| *W^(n+2)*(2:ℝ)^((n+2)^2)
    have hG : 0 ≤ G := by dsimp only [G]; positivity
    have hAxis (i : Fin 3) : ‖(orderedDerivative (J.map axis) H x) (axis i)‖ ≤ G := by
      let L := J++[i]
      let P := ContinuousLinearMap.apply ℝ Space (axis i)
      have hEval : P ∘ H = orderedDerivative [axis i] g := rfl
      have hEq : (orderedDerivative (J.map axis) H x) (axis i) = orderedDerivative (L.map axis) g x := by
        change (P ∘ orderedDerivative (J.map axis) H) x = _
        rw [← orderedDerivative_map isOpen_univ (J.map axis) P hH.contDiffOn (mem_univ x),
          hEval,← orderedDerivative_append_eq]
        simp only [L,List.map_append,List.map_cons,List.map_nil]
      rw [hEq]
      have hLen : L.length ≤ n+1 := by
        simpa only [L,List.length_append,List.length_cons,List.length_nil] using Nat.succ_le_succ hJ
      exact norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR L hLen x
    refine (norm_spatialOperator_le_of_axis_bound (orderedDerivative (J.map axis) H x) hG hAxis).trans_eq ?_
    dsimp only [G,K,W]
    ring
  have he : (fun x => materialDerivative v (fun w : SpaceTime => g w.2) (t,x)) =
      fun x => H x (v (t,x)) := funext fun x => materialDerivative_conjugatingLogGradient a hR v (t,x)
  change MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ _
  rw [show D = orderedDerivative (I.map axis) (fun x => H x (v (t,x))) by exact congrArg _ he]
  have h := orderedDerivative_boundedSmooth_product (ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))
    hH hv hHbd hV I hI
  simpa only [ContinuousLinearMap.id_apply,ContinuousLinearMap.norm_id,one_mul] using h

end ChaplyginBlowup.Acoustic

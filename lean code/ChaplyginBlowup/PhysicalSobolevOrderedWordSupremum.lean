import ChaplyginBlowup.PhysicalSobolevCoordinateSupremum
import ChaplyginBlowup.SoundConservativeSpatialTraceRate
import ChaplyginBlowup.OrderedWordCommutatorIdentity

/-! Read a pointwise bound for the actual spatial word array from the
same Sobolev trace, using the two spatial derivatives of the embedding. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9500000 in
theorem exists_norm_orderedWordJet_le_spatialSobolevTraceSize
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (U : List Space → Trace T (HilbertSpatialL2 E)) (m : ℕ),
      (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun w => U w t)) →
      ∀ (t : Icc (0:ℝ) T) (u : Space → E), ContDiff ℝ ∞ u →
        ((U [] t : Space → E) =ᵐ[volume] u) → ∀ x,
          ‖orderedWordJet axis u x m‖ ≤ (Real.sqrt 3)^m*(C*‖spatialSobolevTraceSize U (m+2)‖) := by
  obtain ⟨C,hC,hCap⟩ := exists_norm_coordinateRepresentative_le_spatialSobolevTraceSize (E := E)
  refine ⟨C,hC,?_⟩
  intro T U m hU t u hu hRead x
  let B := C*‖spatialSobolevTraceSize U (m+2)‖
  let D (w : Fin m → Fin 3) := orderedDerivative ((List.ofFn w).map axis) u
  have hD (w : Fin m → Fin 3) : ‖D w x‖ ≤ B := by
    have hCont : Continuous (D w) :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hu.contDiffOn)).continuous
    have he : (U ((List.ofFn w).map axis) t : Space → E) =ᵐ[volume] D w :=
      (hU t).ae_eq_orderedDerivative_of_smoothBase hu hRead ((List.ofFn w).map axis) (by simp)
    exact hCap m U hU (List.ofFn w) (by simp) t (D w) hCont he x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity [hC])).mp
  calc
    ‖orderedWordJet axis u x m‖^2 = ∑ w, ‖D w x‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [orderedWordJet,D,List.map_ofFn]
    _ ≤ ∑ _w : Fin m → Fin 3, B^2 := sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hD w) 2
    _ = (3:ℝ)^m*B^2 := by simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ = ((Real.sqrt 3)^m*(C*‖spatialSobolevTraceSize U (m+2)‖))^2 := by
      have hCount : ((Real.sqrt 3)^m)^2 = (3:ℝ)^m := by
        rw [← pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      change (3:ℝ)^m*B^2 = ((Real.sqrt 3)^m*B)^2
      exact (congrArg (fun y => y*B^2) hCount.symm).trans (mul_pow _ _ _).symm

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.FDerivBoundOfOrderedWordJet
import ChaplyginBlowup.TransversePhysicalForcingMemLp

/-! The manuscript's three label derivatives and one angular derivative
are the four coordinates of the actual lifted label domain. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight

private def labelAngleCoordinate (i : Fin 4) (z : Space × ℝ) : ℝ :=
  Fin.lastCases z.2 (fun j : Fin 3 => z.1 j) i

private theorem labelAngleCoordinate_norm_le (i : Fin 4) (z : Space × ℝ) :
    ‖labelAngleCoordinate i z‖ ≤ ‖z‖ := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [labelAngleCoordinate,Fin.lastCases_last] using norm_snd_le z
  · simpa only [labelAngleCoordinate,Fin.lastCases_castSucc] using
      (PiLp.norm_apply_le z.1 j).trans (norm_fst_le z)

private theorem labelAngleCoordinate_sum (z : Space × ℝ) :
    (∑ i, labelAngleCoordinate i z • transverseLabelAngleAxis i) = z := by
  have hSpace : (∑ j : Fin 3, z.1 j • axis j) = z.1 := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z.1
  let L := ContinuousLinearMap.inl ℝ Space ℝ
  rw [Fin.sum_univ_castSucc]
  simp only [labelAngleCoordinate,transverseLabelAngleAxis,Fin.lastCases_last,Fin.lastCases_castSucc,
    Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,mul_zero]
  change (∑ j : Fin 3, L (z.1 j • axis j))+(0,z.2) = z
  rw [← map_sum,hSpace]
  simp [L]

private theorem norm_transverseLabelAngleAxis (i : Fin 4) : ‖transverseLabelAngleAxis i‖ = 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [transverseLabelAngleAxis,Fin.lastCases_last]
    simp [Prod.norm_def]
  · simp [transverseLabelAngleAxis,Prod.norm_def,axis,PiLp.norm_single]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedFDerivWithin_transverseLabelAngle_le_weight {O : Set (Space × ℝ)}
    (hO : IsOpen O) {x : Space × ℝ} (hx : x ∈ O) (u : Space × ℝ → E) (hu : ContDiffOn ℝ ∞ u O)
    {A R C : ℝ} (m : ℕ)
    (hJ : ‖orderedWordJet transverseLabelAngleAxis u x m‖ ≤ C*weight m A R) :
    ‖iteratedFDerivWithin ℝ m u O x‖ ≤ C*weight m A (4*R) := by
  have h := norm_iteratedFDerivWithin_le_weight_of_orderedWordJet hO hx transverseLabelAngleAxis
    labelAngleCoordinate labelAngleCoordinate_sum labelAngleCoordinate_norm_le u hu m hJ
  simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_comm R (4:ℝ)] using h

theorem norm_transverseLabelAngle_orderedWordJet_le_weight {O : Set (Space × ℝ)}
    (hO : IsOpen O) {x : Space × ℝ} (hx : x ∈ O) (u : Space × ℝ → E) (hu : ContDiffOn ℝ ∞ u O)
    {A R C : ℝ} (m : ℕ)
    (hF : ‖iteratedFDerivWithin ℝ m u O x‖ ≤ C*weight m A R) :
    ‖orderedWordJet transverseLabelAngleAxis u x m‖ ≤ C*weight m A (2*R) := by
  have h := norm_orderedWordJet_le_weight_of_iteratedFDerivWithin hO hx transverseLabelAngleAxis
    zero_le_one (fun i => (norm_transverseLabelAngleAxis i).le) u hu m hF
  have hs : Real.sqrt (Fintype.card (Fin 4)) = (2:ℝ) := by
    rw [Fintype.card_fin]
    norm_num
  simpa only [hs,mul_one,mul_comm R (2:ℝ)] using h

end ChaplyginBlowup.Ray

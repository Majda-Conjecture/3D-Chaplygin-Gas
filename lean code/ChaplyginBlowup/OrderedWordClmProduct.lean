import ChaplyginBlowup.OrderedWordCommutatorIdentity

/-! Full Leibniz bound for ordered arrays, with a constant normalization
on the differentiated physical input rather than on the coefficient. -/

noncomputable section

open Set Finset
open scoped ContDiff
namespace ChaplyginBlowup

variable {D E F ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 8500000 in
theorem norm_smul_orderedWordJet_clm_apply_le {O : Set D} (hO : IsOpen O)
    {x : D} (hx : x ∈ O) (d : ι → D) (A : D → E →L[ℝ] F) (u : D → E)
    (hA : ContDiffOn ℝ ∞ A O) (hu : ContDiffOn ℝ ∞ u O) (q : ℝ) (m : ℕ) :
    ‖q • orderedWordJet d (fun y => A y (u y)) x m‖ ≤
      ‖A x‖*‖q • orderedWordJet d u x m‖ +
        ∑ j ∈ range m, ((m.choose (j+1):ℝ)*‖orderedWordJet d A x (j+1)‖)*
          ‖q • orderedWordJet d u x (m-(j+1))‖ := by
  let g := A x ∘ u
  have hg : ContDiffOn ℝ ∞ g O := (A x).contDiff.comp_contDiffOn hu
  have hEq : (fun y => A y (u y)) = fun y => (A y-A x) (u y)+g y := by
    funext y
    simp only [g,Function.comp_apply,sub_apply,sub_add_cancel]
  let L := finiteL2Diagonal (Fin m → ι) (A x)
  have hDirect : orderedWordJet d g x m = L (orderedWordJet d u x m) := by
    apply PiLp.ext
    intro w
    exact orderedDerivative_map hO (List.ofFn (d ∘ w)) (A x) hu hx
  have hDirectBound : ‖orderedWordJet d g x m‖ ≤ ‖A x‖*‖orderedWordJet d u x m‖ := by
    rw [hDirect]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_finiteL2Diagonal_le _ _) (norm_nonneg _))
  have hFrozen := norm_orderedWord_frozen_forcing_le hO hx d A u g hA hu hg m
  rw [hEq]
  simp only [norm_smul]
  refine (mul_le_mul_of_nonneg_left (hFrozen.trans (add_le_add hDirectBound le_rfl)) (norm_nonneg q)).trans_eq ?_
  rw [mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

end ChaplyginBlowup

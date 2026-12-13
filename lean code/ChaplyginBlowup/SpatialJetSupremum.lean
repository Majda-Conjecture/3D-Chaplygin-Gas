import ChaplyginBlowup.LocalSobolevTwo
import ChaplyginBlowup.OrderedDerivatives

/-! Two extra genuine L² derivatives control Hilbert-valued spatial
jets in the uniform norm. A norming linear functional reduces the
estimate to the scalar Sobolev bound. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

open VectorPotential

def coordinateJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (l : List (Fin 3)) : Space → E :=
  orderedDerivative (l.map axis) f

set_option maxHeartbeats 10700000 in
theorem exists_coordinateJet_sup_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Space → E}, ContDiff ℝ ∞ f →
      (∀ l, MemLp (coordinateJet f l) 2 (volume : Measure Space)) →
      ∀ l x, ‖coordinateJet f l x‖ ≤ C*∑ i : Fin 3,
        (lpNorm (coordinateJet f l) 2 volume+
          2*lpNorm (coordinateJet f (i :: l)) 2 volume+
          lpNorm (coordinateJet f (i :: i :: l)) 2 volume) := by
  obtain ⟨C,hC,hSob⟩ := exists_scalar_sup_bound_of_two_derivatives
  refine ⟨C,hC,?_⟩
  intro f hf hMem l x
  let G := coordinateJet f
  have hC' (j : List (Fin 3)) : ContDiff ℝ ∞ (G j) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)
  let v := G l x
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv,norm_zero]
    refine mul_nonneg hC.le (Finset.sum_nonneg fun i _ => ?_)
    exact add_nonneg (add_nonneg lpNorm_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg))
      lpNorm_nonneg
  have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let L := (‖v‖⁻¹:ℝ) • innerSL ℝ v
  have hL (a : E) : ‖L a‖ ≤ ‖a‖ := by
    rw [show L a = ‖v‖⁻¹*⟪v,a⟫ by simp only [L,smul_apply,innerSL_apply_apply,smul_eq_mul],
      norm_mul,Real.norm_eq_abs (‖v‖⁻¹),abs_of_pos (inv_pos.mpr hNorm),Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v a) (inv_nonneg.mpr hNorm.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ hNorm.ne',one_mul])
  have hvEq : L v = ‖v‖ := by
    simp only [L,smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,smul_eq_mul,pow_two,
      ← mul_assoc,inv_mul_cancel₀ hNorm.ne',one_mul]
  have hGL (j : List (Fin 3)) : MemLp (L ∘ G j) 2 (volume : Measure Space) :=
    (hMem j).mono (L.continuous.comp (hC' j).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hL (G j y))
  have hGLNorm (j : List (Fin 3)) :
      lpNorm (L ∘ G j) 2 (volume : Measure Space) ≤ lpNorm (G j) 2 volume := by
    rw [← lpNorm_norm (hMem j).aestronglyMeasurable]
    exact lpNorm_mono_real (hMem j).norm (fun y => hL (G j y))
  have hD (i : Fin 3) (j : List (Fin 3)) :
      partialDerivative (L ∘ G j) i = L ∘ G (i :: j) := by
    funext y
    change directional (axis i) (L ∘ G j) y = L (directional (axis i) (G j) y)
    exact directional_map L _ ((hC' j).differentiable (by simp) y)
  let g := L ∘ G l
  have hg : ContDiff ℝ ∞ g := L.contDiff.comp (hC' l)
  have hOne (i : Fin 3) : partialDerivative g i = L ∘ G (i :: l) := hD i l
  have hTwo (i : Fin 3) : partialDerivative (partialDerivative g i) i = L ∘ G (i :: i :: l) := by
    rw [hOne,hD]
  have h := hSob g hg (hGL l) (fun i => by rw [hOne]; exact hGL (i :: l))
    (fun i => by rw [hTwo]; exact hGL (i :: i :: l)) x
  have hGx : ‖g x‖ = ‖v‖ := by
    change ‖L v‖ = ‖v‖
    rw [hvEq,Real.norm_of_nonneg (norm_nonneg _)]
  rw [hGx] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hC.le)
  rw [hTwo,hOne]
  exact add_le_add (add_le_add (hGLNorm l) (mul_le_mul_of_nonneg_left (hGLNorm (i :: l)) (by norm_num)))
    (hGLNorm (i :: i :: l))

end ChaplyginBlowup.Sobolev

import ChaplyginBlowup.WeightedNeumann

/-! Assemble the force and continuous energy operators using the same
Neumann solution of the coupled force equation for every drive. -/

noncomputable section

open ContinuousLinearMap

namespace ChaplyginBlowup

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_coupledEnergyOperator (F : Y →L[ℝ] X) (J : X →L[ℝ] E)
    (B : X →L[ℝ] Y) (P : E →L[ℝ] X) (A : Y →L[ℝ] E)
    (hSmall : ‖P.comp (A.comp B)‖ ≤ 1/2) :
    ∃ (Q : Y →L[ℝ] X) (G : Y →L[ℝ] E),
      ‖Q‖ ≤ 2*(‖F‖+‖P‖*‖A‖) ∧
      ‖G‖ ≤ ‖A‖+(‖J‖+‖A‖*‖B‖)*(2*(‖F‖+‖P‖*‖A‖)) ∧
      ∀ f : Y, Q f = F f+P (A (f+B (Q f))) ∧ G f = J (Q f)+A (f+B (Q f)) := by
  let R := P.comp (A.comp B)
  let S := F+P.comp A
  have hR : ‖R‖ ≤ (1/2:ℝ)*Real.sqrt 1/1 := by
    simpa only [Real.sqrt_one,mul_one,div_one] using hSmall
  obtain ⟨N,hN,hFixed⟩ :=
    exists_weightedNeumannInverse (ContinuousLinearMap.id ℝ X) R
      (show (0:ℝ) ≤ 1 by norm_num) norm_id_le hR (by norm_num)
  let Q := N.comp S
  let G := A+(J+A.comp B).comp Q
  have hS : ‖S‖ ≤ ‖F‖+‖P‖*‖A‖ :=
    (norm_add_le ..).trans (add_le_add le_rfl (opNorm_comp_le P A))
  have hQ : ‖Q‖ ≤ 2*(‖F‖+‖P‖*‖A‖) :=
    (opNorm_comp_le N S).trans (mul_le_mul (by simpa only [mul_one] using hN) hS
      (norm_nonneg _) (by norm_num))
  have hG : ‖G‖ ≤ ‖A‖+(‖J‖+‖A‖*‖B‖)*(2*(‖F‖+‖P‖*‖A‖)) := by
    calc
      _ ≤ ‖A‖+‖(J+A.comp B).comp Q‖ := norm_add_le _ _
      _ ≤ ‖A‖+‖J+A.comp B‖*‖Q‖ := add_le_add le_rfl (opNorm_comp_le _ _)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul
        ((norm_add_le _ _).trans (add_le_add le_rfl (opNorm_comp_le A B))) hQ
        (norm_nonneg _) (by positivity))
  refine ⟨Q,G,hQ,hG,fun f => ⟨?_,?_⟩⟩
  · have h := (hFixed (S f)).1
    change Q f = F f+P (A f)+P (A (B (Q f))) at h
    rw [map_add A,map_add P]
    exact h.trans (by abel)
  · change A f+(J (Q f)+A (B (Q f))) = J (Q f)+A (f+B (Q f))
    rw [map_add A]
    abel

end ChaplyginBlowup

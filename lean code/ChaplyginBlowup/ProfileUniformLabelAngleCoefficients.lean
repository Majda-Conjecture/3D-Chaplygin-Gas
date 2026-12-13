import ChaplyginBlowup.ProfileGeometryTotalJetReadout

/-! A single pointwise label-angle weight for the retained time grades
of a coefficient depending on time and the original spatial label. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 4000000 in
theorem exists_profileTotalJetBound_uniformLabelAngle_le_weight : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T a r θ : ℝ} (_ : 0 < T) (_ : 0 ≤ a) (_ : 1 ≤ r) (_ : 0 < θ) (_ : θ ≤ 1)
      {u : SpaceTime → E} {N p : ℕ} (H : ℕ → ℝ),
    (∀ j, 0 ≤ H j) → ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set Space)) →
    ProfileTotalJetBound T u N p a r H →
    let A := a+θ*(1+a)
    let R := 2*r
    let cost (j : ℕ) := H j*R^(j+p)*Real.exp (Cshift*(1+a)*(1+(↑(j+p):ℝ))^16*(θ⁻¹)^15)
    let K := ∑ j ∈ range (N+1), cost j
    0 ≤ K ∧ ∀ (t : Icc (0:ℝ) T) j, j ≤ N → ∀ (x : Space × ℝ) m,
      ‖orderedWordJet transverseLabelAngleAxis
        (fun y : Space × ℝ => iteratedDerivWithin j (fun v => u (v,y.1)) (Icc 0 T) t) x m‖ ≤
        K*weight m A R := by
  obtain ⟨Cshift,hCshift,hShift⟩ := lemma_3_4
  refine ⟨Cshift,hCshift,?_⟩
  intro T a r θ hT ha hr hθ hθ₁ u N p H hH hu huJet A R cost K
  have hR : 1 ≤ R := by dsimp only [R]; linarith only [hr]
  have hCost (j : ℕ) : 0 ≤ cost j := by
    have := hH j
    dsimp only [cost]
    positivity
  refine ⟨sum_nonneg (fun j _ => hCost j),?_⟩
  intro t j hj x m
  have hL := huJet.labelAngleLift hT (zero_le_one.trans hr) hH hu t j hj x m
  have hW := (hShift m (j+p) a 0 R θ ha le_rfl hR hθ hθ₁).1
  rw [zero_mul,Real.exp_zero,one_mul,add_zero,← Nat.add_assoc] at hW
  have hK : cost j ≤ K := single_le_sum (fun i _ => hCost i) (mem_range.mpr (Nat.lt_succ_of_le hj))
  refine hL.trans ((mul_le_mul_of_nonneg_left hW (hH j)).trans ?_)
  have hAssoc : H j * (R^(j+p)*Real.exp (Cshift*(1+a)*(1+(↑(j+p):ℝ))^16*(θ⁻¹)^15)*weight m A R) =
      cost j*weight m A R := by simp only [cost,mul_assoc]
  rw [hAssoc]
  exact mul_le_mul_of_nonneg_right hK (by unfold weight; positivity)

end ChaplyginBlowup.Ray

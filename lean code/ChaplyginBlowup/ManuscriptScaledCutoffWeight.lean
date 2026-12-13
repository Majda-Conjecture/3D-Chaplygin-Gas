import ChaplyginBlowup.ManuscriptPacketCutoffWeights

/-! Scaling the prescribed radial cutoff costs exactly one inverse label
radius for each spatial differentiation. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.ManuscriptPacketCutoff

set_option maxHeartbeats 8200000 in
theorem exists_scaledSpatialCutoff_gevrey_constant :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ℓ : ℝ, 0 < ℓ → ∀ (m : ℕ) (x : Space),
      ‖iteratedFDeriv ℝ m (scaledSpatialCutoff ℓ) x‖ ≤
        C^(m+1)*(m.factorial:ℝ)^2*(ℓ⁻¹)^m := by
  obtain ⟨C,hC,hBound⟩ := spatialCutoff_gevrey.uniform
  refine ⟨C,hC,?_⟩
  intro ℓ hℓ m x
  let L : Space →L[ℝ] Space := ℓ⁻¹ • ContinuousLinearMap.id ℝ Space
  have hL : ‖L‖ ≤ ℓ⁻¹ := calc
    _ = ℓ⁻¹*‖ContinuousLinearMap.id ℝ Space‖ := by
      rw [show L = ℓ⁻¹ • ContinuousLinearMap.id ℝ Space from rfl,
        norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
    _ ≤ ℓ⁻¹*1 := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ Space‖ ≤ 1) (inv_nonneg.mpr hℓ.le)
    _ = ℓ⁻¹ := mul_one _
  have hi : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  change ‖iteratedFDeriv ℝ m (spatialCutoff ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right spatialCutoff_gevrey.smooth x hi]
  have h := (iteratedFDeriv ℝ m spatialCutoff (L x)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h.trans (mul_le_mul (hBound m (L x)) (pow_le_pow_left₀ (norm_nonneg _) hL m)
    (pow_nonneg (norm_nonneg _) _) (by positivity))

end ChaplyginBlowup.ManuscriptPacketCutoff

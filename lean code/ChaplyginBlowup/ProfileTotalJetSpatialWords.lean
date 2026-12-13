import ChaplyginBlowup.ProfileGeometryTotalJetReadout

/-! Read the actual spatial coordinate array from a closed total jet
bound, paying the three coordinate directions only in the radius. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Ray
open Acoustic DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ProfileTotalJetBound.spatialWords {T a r : ℝ} {u : SpaceTime → E}
    {N p : ℕ} {H : ℕ → ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hH : ∀ j, 0 ≤ H j)
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (h : ProfileTotalJetBound T u N p a r H) :
    ∀ (t : Icc (0:ℝ) T) j, j ≤ N → ∀ x m,
      ‖orderedWordJet axis (profileSlabTimeSlice T u j t) x m‖ ≤
        H j*weight (m+j+p) a (2*r) := by
  intro t j hj x m
  have hArray := norm_orderedWordJet_le_of_iteratedFDerivWithin isOpen_univ (mem_univ x)
    axis zero_le_one (fun i => by simp [axis,PiLp.norm_single]) _
    (profileSlabTimeSlice_contDiff hT hu j t).contDiffOn m
  simp only [iteratedFDerivWithin_univ,Fintype.card_fin,mul_one] at hArray
  have hFactor : (Real.sqrt 3)^m ≤ (2:ℝ)^(m+j+p) :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_left zero_le_two).mpr (by norm_num)) m).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine hArray.trans ((mul_le_mul (h t j hj x m) hFactor (by positivity)
    (mul_nonneg (hH j) (by unfold weight; positivity))).trans_eq ?_)
  simp only [weight,mul_pow]
  ring

end ChaplyginBlowup.Ray

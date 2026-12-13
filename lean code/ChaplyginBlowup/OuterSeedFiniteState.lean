import ChaplyginBlowup.SoundWeightedQuadratic

/-! Keep the velocity and sound Mach grades separate in the actual finite
sum. The sound component of the first harmonic vanishes exactly. -/
noncomputable section
open Finset
namespace ChaplyginBlowup.Seed
open Acoustic

theorem seed_state_of_finite_profile_correction {N : ℕ} {freq err : ℝ} (hf : 0 ≤ freq)
    (W Z : SoundState) (V : ℕ → SoundState) (hFirst : (V 1).snd = 0)
    (hCorr : ‖soundFibreEquiv (Z-(W+∑ j ∈ Icc 1 N, (freq⁻¹)^j • V j))‖ ≤ err) :
    ‖Z.fst‖ ≤ ‖W.fst‖+(∑ j ∈ Icc 1 N, (freq⁻¹)^j*‖(V j).fst‖)+err ∧
    ‖Z.snd-1‖ ≤ ‖W.snd-1‖+(∑ j ∈ Icc 2 N, (freq⁻¹)^j*‖(V j).snd‖)+err := by
  let F := ∑ j ∈ Icc 1 N, (freq⁻¹)^j • V j
  let δ := soundFibreEquiv (Z-(W+F))
  have hv : ‖δ.snd‖ ≤ err := (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) δ).trans hCorr
  have hc : ‖δ.fst‖ ≤ err := (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) δ).trans hCorr
  have ev : Z.fst = W.fst+F.fst+δ.snd := by
    change Z.fst = W.fst+F.fst+(Z.fst-(W.fst+F.fst))
    abel
  have ec : Z.snd-1 = W.snd-1+F.snd+δ.fst := by
    change Z.snd-1 = W.snd-1+F.snd+(Z.snd-(W.snd+F.snd))
    ring
  have split : ∑ j ∈ Icc 2 N, (freq⁻¹)^j*‖(V j).snd‖ =
      ∑ j ∈ Icc 1 N, (freq⁻¹)^j*‖(V j).snd‖ := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc (by decide : (1:ℕ) ≤ 2) le_rfl)
    intro j hj hnot
    have one : j = 1 := by
      simp only [Finset.mem_Icc,not_and] at hj hnot
      omega
    rw [one,hFirst,norm_zero,mul_zero]
  have vel : ‖F.fst‖ ≤ ∑ j ∈ Icc 1 N, (freq⁻¹)^j*‖(V j).fst‖ := by
    simp only [F,Prod.fst_sum,Prod.smul_fst]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hf) j)])
  have snd : ‖F.snd‖ ≤ ∑ j ∈ Icc 2 N, (freq⁻¹)^j*‖(V j).snd‖ := by
    rw [split]
    simp only [F,Prod.snd_sum,Prod.smul_snd]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hf) j)])
  constructor
  · calc
      ‖Z.fst‖ = ‖W.fst+F.fst+δ.snd‖ := congrArg norm ev
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl vel)) hv)
  · calc
      ‖Z.snd-1‖ = ‖W.snd-1+F.snd+δ.fst‖ := congrArg norm ec
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl snd)) hc)

end ChaplyginBlowup.Seed

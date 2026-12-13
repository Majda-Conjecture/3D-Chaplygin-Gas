import ChaplyginBlowup.OuterSeedMassFromPhysicalProfileJets

/-! At the frequency already used to control the finite residual, the same
finite phase sum stays away from zero in its sound component. -/
noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.phase_sum_at_positive_sound
    {X τ μ speed A Q At Qt B R P r M Mt freq H : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {support : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support)
    (hμ : 0 ≤ μ) (hu : μ ≤ 1) (hf : 1 ≤ freq) :
    let n := ((Finset.Icc 1 N).card:ℝ)
    6*n*H ≤ freq →
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ z : SpaceTime, z.1 ∈ Icc (0:ℝ) (τ/μ) →
    (∀ j ∈ Finset.Icc 1 N, ‖V j (phaseGraph freq φ z)‖ ≤ μ*H) →
    ‖U z-W z‖ ≤ μ/6 ∧ (U z).snd ∈ Icc (1/2:ℝ) (13/6) := by
  intro n gate W U z hz profile
  have parent : w.ρ z.1 z.2 ∈ Icc (1/2:ℝ) (3/2) := by
    obtain ⟨_,_,⟨_,_,_,_,_,_,_,range,_⟩,_⟩ := data
    exact range ⟨z.1,hz⟩ z.2
  have positive := zero_lt_one.trans_le hf
  have inv₀ := inv_nonneg.mpr positive.le
  have inv₁ := inv_le_one_of_one_le₀ hf
  have single (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ‖(freq⁻¹)^j • V j (phaseGraph freq φ z)‖ ≤ freq⁻¹*(μ*H) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg inv₀ _)]
    have weight := pow_le_pow_of_le_one inv₀ inv₁ (Finset.mem_Icc.mp hj).1
    exact mul_le_mul (by simpa only [pow_one] using weight) (profile j hj)
      (norm_nonneg _) inv₀
  have pert : ‖U z-W z‖ ≤ μ/6 := calc
    _ = ‖∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)‖ := by
      simp only [U,add_sub_cancel_left]
    _ ≤ ∑ j ∈ Finset.Icc 1 N, freq⁻¹*(μ*H) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum single)
    _ = μ*(n*H/freq) := by simp [n,div_eq_mul_inv]; ring
    _ ≤ μ*(1/6) := mul_le_mul_of_nonneg_left ((div_le_iff₀ positive).mpr (by linarith only [gate])) hμ
    _ = μ/6 := by ring
  have projection : |(U z).snd-(W z).snd| ≤ μ/6 :=
    (show ‖(U z-W z).snd‖ ≤ ‖U z-W z‖ from le_max_right _ _).trans pert
  have posρ : 0 < w.ρ z.1 z.2 := (by norm_num : (0:ℝ)<1/2).trans_le parent.1
  have low : 2/3 ≤ (W z).snd := (le_inv_comm₀ (by norm_num) posρ).mpr (by norm_num; exact parent.2)
  have high : (W z).snd ≤ 2 := (inv_le_comm₀ posρ (by norm_num)).mpr (by norm_num; exact parent.1)
  exact ⟨pert,by linarith only [(abs_le.mp projection).1,low,hu],by linarith only [(abs_le.mp projection).2,high,hu]⟩

/-- The physical profile jets pay the two mass errors for this finite
history, including its own sound lower bound at the residual cutoff. -/
theorem PreparedFiniteSeedHistory.positive_sound_and_mass_from_profile_jets
    {X τ μ speed A Q At Qt B R P r M Mt freq H : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {support : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support)
    (hm : 0 < μ) (hu : μ ≤ 1) (ht : τ ≤ 6) (hN : 2 ≤ N) (hH : 1 ≤ H)
    (hf : 24 ≤ freq) :
    let n := ((Finset.Icc 1 N).card:ℝ)
    24*(n+n^2)*H^3 ≤ freq →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    (∀ z ∈ O, ‖W z‖ ≤ H ∧ ‖fderivWithin ℝ W S z‖ ≤ H ∧ ‖fderivWithin ℝ φ S z‖ ≤ H) →
    (∀ j ∈ Finset.Icc 1 N, ∀ z ∈ O, ∀ θ : ℝ, ‖V j (z,θ)‖ ≤ μ*H ∧
      ‖fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) (z,θ)‖ ≤ μ*H) →
    (∀ z ∈ O, ‖U z-W z‖ ≤ μ/6 ∧ c z ∈ Icc (1/2:ℝ) (13/6)) ∧
    T*lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ 1 ∧
      Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ Real.exp 1 := by
  intro n gate T S O W U v c parents profiles
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hh := zero_le_one.trans hH
  have h6 : 6*n*H ≤ freq := by
    apply le_trans _ gate
    exact mul_le_mul (by nlinarith only [hn,sq_nonneg n]) (le_self_pow₀ hH (by decide)) hh
      (by positivity)
  have sound (z : SpaceTime) (hz : z ∈ O) := data.phase_sum_at_positive_sound hm.le hu
    ((by norm_num : (1:ℝ) ≤ 24).trans hf) h6 z (Ioo_subset_Icc_self hz.1)
    (fun j hj => (profiles j hj z hz (freq*φ z)).1)
  refine ⟨sound,?_⟩
  exact approximate_mass_payment_from_physical_profile_jets data (d := 1/2)
    (by norm_num) hm hu ht hN hH (by norm_num; exact hf) gate (fun z hz => (sound z hz).2.1) parents profiles

end ChaplyginBlowup.Seed

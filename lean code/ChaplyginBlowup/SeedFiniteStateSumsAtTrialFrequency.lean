import ChaplyginBlowup.SeedPhysicalProfileGrades

/-! Use the zeroth mixed grades before composing with the real phase.
The velocity scale is linear in Mach, and the sound scale is quadratic
in the pointwise norm even for the spatially integrated mean. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

theorem finite_state_sums_at_trial_frequency {T X μ freq : ℝ} {N b q : ℕ}
    {V : ℕ → SoundProfile} (hμ : 0 ≤ μ) (hf : 1 ≤ freq) (gate : X^q ≤ freq)
    (grades : ∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades T X μ b q (V j)) :
    ∀ (t : Icc (0:ℝ) T) x θ,
      (∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j*‖(V j ((t,x),θ)).fst‖) ≤ ((Finset.Icc 1 N).card:ℝ)*μ ∧
      (∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j*‖(V j ((t,x),θ)).snd‖) ≤ ((Finset.Icc 2 N).card:ℝ)*μ^2 := by
  classical
  have fp := zero_lt_one.trans_le hf
  have fi := inv_nonneg.mpr fp.le
  have unit := inv_le_one_of_one_le₀ hf
  have paid {cost val : ℝ} {j : ℕ} (hj : 1 ≤ j) (hc : 0 ≤ cost) (hv : 0 ≤ val) (h : val ≤ cost*X^q) :
      (freq⁻¹)^j*val ≤ cost := by
    have pow : (freq⁻¹)^j ≤ freq⁻¹ := by simpa only [pow_one] using pow_le_pow_of_le_one fi unit hj
    calc
      _ ≤ freq⁻¹*(cost*freq) := mul_le_mul pow (h.trans (mul_le_mul_of_nonneg_left gate hc)) hv fi
      _ = cost := by field_simp [fp.ne']
  intro t x θ
  constructor
  · calc
      _ ≤ ∑ j ∈ Finset.Icc 1 N, μ := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
        have raw := (grades j lo hi t 0 (Nat.zero_le _) 0 []).1.1 (x,θ)
        apply paid lo hμ (norm_nonneg _)
        simpa only [profileMixedJet,List.map_nil,List.replicate_zero,orderedDerivative,orderedDerivativeWithin,
          List.length_nil,Nat.zero_add,Nat.mul_one,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,if_true,pow_one] using raw
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
  · calc
      _ ≤ ∑ j ∈ Finset.Icc 2 N, μ^2 := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
        have one : 1 ≤ j := by omega
        have raw := (grades j one hi t 0 (Nat.zero_le _) 0 []).2.1 (x,θ)
        apply paid one (sq_nonneg μ) (norm_nonneg _)
        simpa only [profileMixedJet,List.map_nil,List.replicate_zero,orderedDerivative,orderedDerivativeWithin,
          List.length_nil,Nat.zero_add,Nat.mul_one,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using raw
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

end ChaplyginBlowup.Seed

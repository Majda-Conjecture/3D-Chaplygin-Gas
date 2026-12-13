import ChaplyginBlowup.SeedPhysicalProfileFullTensors
import ChaplyginBlowup.SeedCorrectedCenterC1

/-! The two finite sums in the seed center estimate use only one space-angle
derivative of the profile and of its first physical time jet. Read these
orders from the same constructed finite family, including the two faces. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.center_sums_from_completed_tensors
    {X τ μ speed A Q At Qt B R P r M Mt : ℝ} {N b q : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (hτ : 0 < τ) (hm : 0 < μ) (hb : 1 ≤ b)
    (grades : ∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let v (j : ℕ) (y : SpaceTime × ℝ) := (V j y).fst
    let vt (j : ℕ) (y : SpaceTime × ℝ) := fderivWithin ℝ (v j) Ω y ((1,0),0)
    let F := ((Finset.Icc 2 N).card:ℝ)*(4*X^(q*2))
    ∀ t ∈ I, (∑ j ∈ Finset.Icc 2 N, ‖fderiv ℝ (fun y : Space × ℝ => v j ((t,y.1),y.2)) (0,0)‖) ≤ F*μ ∧
      (∑ j ∈ Finset.Icc 2 N, ‖fderiv ℝ (fun y : Space × ℝ => vt j ((t,y.1),y.2)) (0,0)‖) ≤ F*μ^2 := by
  classical
  intro T I Ω v vt F t ht
  have hT : 0 < T := div_pos hτ hm
  have data' := data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := data'
  let atTime : Icc (0:ℝ) T := ⟨t,ht⟩
  have jets (j : ℕ) (hj : j ∈ Finset.Icc 2 N) (i : ℕ) (hi : i ≤ b) :=
    ((grades j (by have h := (Finset.mem_Icc.mp hj).1; omega) (Finset.mem_Icc.mp hj).2).full_tensors
      hT atTime i 1 hi ((reg j (Finset.mem_Icc.mpr ⟨by have h := (Finset.mem_Icc.mp hj).1; omega,
        (Finset.mem_Icc.mp hj).2⟩)).1)).1 ((0:Space),(0:ℝ))
  constructor
  · calc
      _ ≤ ∑ j ∈ Finset.Icc 2 N, 4*(μ*X^(q*2)) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := jets j hj 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_one] at h
        simpa only [v,atTime,List.replicate_zero,orderedDerivativeWithin,if_true,pow_one,Nat.factorial_one,
          Nat.cast_one,one_pow,mul_one] using h
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,F]; ring
  · calc
      _ ≤ ∑ j ∈ Finset.Icc 2 N, 4*(μ^2*X^(q*2)) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := jets j hj 1 hb
        rw [norm_iteratedFDeriv_one] at h
        simpa only [vt,v,atTime,Ω,I,List.replicate_one,orderedDerivativeWithin,if_false,Nat.one_ne_zero,
          pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] using h
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,F]; ring

end ChaplyginBlowup.Seed

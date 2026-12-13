import ChaplyginBlowup.SoundProfileMean

/-! Collect the four finite terms of the exact phase-graph residual by
the exponent of the inverse frequency. This identifies the coefficients
on which the finite recursion must act. -/

noncomputable section

open Finset ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

private theorem sum_power_by_grade {ι : Type*} (s : Finset ι) (grade : ι → ℕ)
    {N : ℕ} (hGrade : ∀ i ∈ s, grade i < N) (r : ℝ) (F : ι → SoundState) :
    (∑ i ∈ s, r^(grade i) • F i) =
      ∑ k ∈ range N, r^k • ∑ i ∈ s.filter (fun i => grade i = k), F i := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := range N)
    (fun i hi => mem_range.mpr (hGrade i hi)) (fun i => r^(grade i) • F i)]
  apply sum_congr rfl
  intro k _
  rw [Finset.smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

def profileResidualCoefficient (N k : ℕ) (U A : ℕ → SoundState)
    (L H : ℕ × ℕ → SoundState) : SoundState :=
  (∑ j ∈ (Icc 1 N).filter (fun j => j = k), U j) +
  (∑ j ∈ (Icc 1 N).filter (fun j => j-1 = k), A j) +
  (∑ ij ∈ profileLevelPairs 1 N k, L ij) +
    ∑ ij ∈ profileLevelPairs 1 N (k+1), H ij

theorem profileResidualCoefficient_initial {N : ℕ} (hN : 1 ≤ N)
    (U A : ℕ → SoundState) (L H : ℕ × ℕ → SoundState) :
    profileResidualCoefficient N 0 U A L H = A 1 := by
  have hU : (Icc 1 N).filter (fun j => j = 0) = ∅ := by
    ext j
    simp only [mem_filter,mem_Icc,notMem_empty,iff_false]
    omega
  have hA : (Icc 1 N).filter (fun j => j-1 = 0) = {1} := by
    ext j
    simp only [mem_filter,mem_Icc,mem_singleton]
    omega
  have hP (k : ℕ) (hk : k ≤ 1) : profileLevelPairs 1 N k = ∅ := by
    ext ij
    simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc,notMem_empty,iff_false]
    omega
  simp only [profileResidualCoefficient,hU,hA,hP 0 (by decide),hP 1 (by decide),
    zero_add,sum_empty,sum_singleton,add_zero]

theorem profileResidualCoefficient_intermediate {N k : ℕ} (hk : 1 ≤ k) (hN : k < N)
    (U A : ℕ → SoundState) (L H : ℕ × ℕ → SoundState) :
    profileResidualCoefficient N k U A L H =
      U k+A (k+1)+(∑ ij ∈ profileLevelPairs 1 N k, L ij)+
        ∑ ij ∈ profileLevelPairs 1 N (k+1), H ij := by
  have hU : (Icc 1 N).filter (fun j => j = k) = {k} := by
    ext j
    simp only [mem_filter,mem_Icc,mem_singleton]
    omega
  have hA : (Icc 1 N).filter (fun j => j-1 = k) = {k+1} := by
    ext j
    simp only [mem_filter,mem_Icc,mem_singleton]
    omega
  simp only [profileResidualCoefficient,hU,hA,sum_singleton]

set_option maxHeartbeats 6000000 in
private theorem profileSums_group_by_grade (N : ℕ) {freq : ℝ} (hfreq : freq ≠ 0)
    (U A : ℕ → SoundState) (L H : ℕ × ℕ → SoundState) :
    let s := Icc 1 N
    let r := freq⁻¹
    (∑ j ∈ s, r^j • U j) +
      (∑ j ∈ s, (freq*r^j) • A j) +
      (∑ j ∈ s, ∑ k ∈ s, (r^j*r^k) • L (j,k)) +
      (∑ j ∈ s, ∑ k ∈ s, (freq*r^j*r^k) • H (j,k)) =
      ∑ k ∈ range (2*N+1), r^k • profileResidualCoefficient N k U A L H := by
  intro s r
  have hs (i : ℕ) (hi : i ∈ s) : 1 ≤ i ∧ i ≤ N := mem_Icc.mp hi
  have hFast (j : ℕ) (hj : 1 ≤ j) : freq*r^j = r^(j-1) := by
    have h : r^j = r^(j-1)*r := by
      rw [← pow_succ,show j-1+1 = j by omega]
    rw [h, mul_comm (r^(j-1)) r,← mul_assoc,show freq*r = 1 from mul_inv_cancel₀ hfreq,one_mul]
  have hA : (∑ j ∈ s, (freq*r^j) • A j) = ∑ j ∈ s, r^(j-1) • A j :=
    sum_congr rfl (fun j hj => by rw [hFast j (hs j hj).1])
  have hL : (∑ j ∈ s, ∑ k ∈ s, (r^j*r^k) • L (j,k)) =
      ∑ ij ∈ s ×ˢ s, r^(ij.1+ij.2) • L ij := by
    rw [Finset.sum_product]
    simp_rw [pow_add]
  have hH : (∑ j ∈ s, ∑ k ∈ s, (freq*r^j*r^k) • H (j,k)) =
      ∑ ij ∈ s ×ˢ s, r^(ij.1+ij.2-1) • H ij := by
    rw [Finset.sum_product]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    rw [mul_assoc,← pow_add,hFast (j+k) (by have := (hs j hj).1; omega)]
  have hPairs (k : ℕ) : (s ×ˢ s).filter (fun ij => ij.1+ij.2-1 = k) =
      profileLevelPairs 1 N (k+1) := by
    ext ij
    simp only [s,profileLevelPairs,mem_filter,mem_product,mem_Icc]
    omega
  have hPairedGrade (ij : ℕ × ℕ) (hij : ij ∈ s ×ˢ s) : ij.1+ij.2 < 2*N+1 := by
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have h₁ := (hs ij.1 hi).2
    have h₂ := (hs ij.2 hj).2
    omega
  rw [hA,hL,hH,
    sum_power_by_grade s (fun j : ℕ => j) (N := 2*N+1)
      (fun j hj => by have := (hs j hj).2; omega) r U,
    sum_power_by_grade s (fun j => j-1) (N := 2*N+1)
      (fun j hj => by have := (hs j hj).2; omega) r A,
    sum_power_by_grade (s ×ˢ s) (fun ij => ij.1+ij.2) hPairedGrade r L,
    sum_power_by_grade (s ×ˢ s) (fun ij => ij.1+ij.2-1) (N := 2*N+1)
      (fun ij hij => (Nat.sub_le _ _).trans_lt (hPairedGrade ij hij)) r H]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [profileResidualCoefficient,hPairs k]
  simp only [profileLevelPairs,smul_add,s]

def soundProfileCoefficient (N k : ℕ) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ)
    (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
    let Y (j : ℕ) := profileFastJet (V j) w (fderiv ℝ φ w.1)
    let A (j : ℕ) := Y j (1,0)+soundSpaceOperator (Z w.1) (Y j)
    let L (ij : ℕ × ℕ) := soundSpaceOperator (V ij.1 w) (profileSlowJet (V ij.2) w)
    let H (ij : ℕ × ℕ) := soundSpaceOperator (V ij.1 w) (Y ij.2)
    profileResidualCoefficient N k (fun j => profileLinearized Z (V j) w) A L H

set_option maxHeartbeats 6500000 in
theorem soundJetResidual_eq_profile_powers (N : ℕ)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {freq : ℝ} (hfreq : freq ≠ 0)
    {V : ℕ → SoundProfile} {z : SpaceTime} (hZ : DifferentiableAt ℝ Z z)
    (hφ : DifferentiableAt ℝ φ z)
    (hV : ∀ j ∈ Icc 1 N, DifferentiableAt ℝ (V j) (phaseGraph freq φ z)) :
    let Zfreq (x : SpaceTime) := Z x+∑ j ∈ Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ x)
    soundJetResidual (Zfreq z) (fderiv ℝ Zfreq z) =
      soundJetResidual (Z z) (fderiv ℝ Z z)+
      ∑ k ∈ range (2*N+1), (freq⁻¹)^k •
        soundProfileCoefficient N k Z φ V (phaseGraph freq φ z) := by
  intro Zfreq
  let w := phaseGraph freq φ z
  let Y (j : ℕ) := profileFastJet (V j) w (fderiv ℝ φ w.1)
  let A (j : ℕ) := Y j (1,0)+soundSpaceOperator (Z w.1) (Y j)
  let L (ij : ℕ × ℕ) := soundSpaceOperator (V ij.1 w) (profileSlowJet (V ij.2) w)
  let H (ij : ℕ × ℕ) := soundSpaceOperator (V ij.1 w) (Y ij.2)
  change _ = soundJetResidual (Z z) (fderiv ℝ Z z)+
    ∑ k ∈ range (2*N+1), (freq⁻¹)^k •
      profileResidualCoefficient N k (fun j => profileLinearized Z (V j) w) A L H
  have hExact := soundJetResidual_finite_profiles (Icc 1 N) hZ hφ hV (fun j => (freq⁻¹)^j)
  rw [show soundJetResidual (Zfreq z) (fderiv ℝ Zfreq z) = _ from hExact]
  change soundJetResidual (Z z) (fderiv ℝ Z z) +
    (∑ j ∈ Icc 1 N, (freq⁻¹)^j • profileLinearized Z (V j) w) +
    (∑ j ∈ Icc 1 N, (freq*(freq⁻¹)^j) • A j) +
    (∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ((freq⁻¹)^j*(freq⁻¹)^k) • L (j,k)) +
    (∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, (freq*(freq⁻¹)^j*(freq⁻¹)^k) • H (j,k)) = _
  have hGroup := profileSums_group_by_grade N hfreq (fun j => profileLinearized Z (V j) w) A L H
  simpa only [add_assoc] using congrArg (fun R => soundJetResidual (Z z) (fderiv ℝ Z z)+R) hGroup

end ChaplyginBlowup.Acoustic

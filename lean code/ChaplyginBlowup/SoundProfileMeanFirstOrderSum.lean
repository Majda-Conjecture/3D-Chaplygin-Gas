import ChaplyginBlowup.SoundProfileMeanLowTimeSpaceJets
import ChaplyginBlowup.ProfileTimeSpaceCommutation

/-! The full derivative of the actual mean sum and its value both
gain two inverse powers of the frequency in the original weight. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 9500000 in
theorem ClosedSoundProfilePrefix.meanSum_firstOrder_weightedJets :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R freq : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
      {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
      {amp : Set.Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
      (hT : 0 < T) (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq),
      let S := Set.Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let I := Finset.Icc 2 N
      let M (z : SpaceTime) := ∑ i ∈ I, (freq⁻¹)^i • P.mean i z
      let H := C₀*(∑ i ∈ I, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
      ContDiffOn ℝ ∞ M S ∧ ∀ (t : Set.Icc (0:ℝ) T) x,
        conjugatingWeight a R x*‖M (t,x)‖ ≤ H*(freq^2)⁻¹ ∧
        conjugatingWeight a R x*‖fderivWithin ℝ M S (t,x)‖ ≤ H*(freq^2)⁻¹ := by
  obtain ⟨C₀,hC₀,read⟩ := ClosedSoundProfilePrefix.mean_lowTimeSpace_weightedJets
  refine ⟨C₀,hC₀,?_⟩
  intro T a R freq N X normal K old φ amp lead P hT ha hR hf S I M H
  have hM (i : ℕ) (hi : i ∈ I) : ContDiffOn ℝ ∞ (P.mean i) S := by
    by_cases hTop : i=N
    · rw [hTop,P.mean_incoming_zero]
      exact contDiffOn_const
    · obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
      exact P.mean_smooth i (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨ContDiffOn.sum (fun i hi => (hM i hi).const_smul ((freq⁻¹)^i)),?_⟩
  intro t x
  let z : SpaceTime := (t,x)
  let χ := conjugatingWeight a R x
  let δ := (freq^2)⁻¹
  let C (i : ℕ) := C₀*(P.meanCap i 0+P.meanCap i 1)*weight 3 P.A P.r
  have hz : z ∈ S := ⟨t.property,mem_univ x⟩
  have hχ := (conjugatingWeight_pos a R x).le
  have hf₀ := zero_lt_one.trans_le hf
  have hδ : 0 ≤ δ := inv_nonneg.mpr (sq_nonneg _)
  have hPow (i : ℕ) (hi : i ∈ I) : (freq⁻¹)^i ≤ δ := by
    rw [inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hf₀) (pow_le_pow_right₀ hf (Finset.mem_Icc.mp hi).1)
  have hId : (∑ i ∈ I, C i) = H := by
    dsimp only [C,H]
    simp only [Finset.sum_mul,Finset.mul_sum]
  have hSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℕ → E)
      (hF : ∀ i ∈ I, χ*‖F i‖ ≤ C i) : χ*‖∑ i ∈ I, (freq⁻¹)^i • F i‖ ≤ H*δ := by
    calc
      _ ≤ χ*(∑ i ∈ I, ‖(freq⁻¹)^i • F i‖) := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hχ
      _ = ∑ i ∈ I, (freq⁻¹)^i*(χ*‖F i‖) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hf₀.le) _)]
        ring
      _ ≤ ∑ i ∈ I, δ*C i := Finset.sum_le_sum fun i hi =>
        mul_le_mul (hPow i hi) (hF i hi) (mul_nonneg hχ (norm_nonneg _)) hδ
      _ = H*δ := by rw [← Finset.mul_sum,hId,mul_comm]
  have hW₀ : 0 ≤ weight 3 P.A P.r := by
    have hr := zero_le_one.trans P.radius_one_le
    unfold weight
    positivity
  have hV (i : ℕ) (hi : i ∈ I) : χ*‖P.mean i z‖ ≤ C i := by
    have h := read P hT ha hR i hi t 0 0 (by decide) (by decide) x
    have hCap := (P.caps_nonneg i 0).1
    have hUp := weight_mono_order P.exponent_nonneg P.radius_one_le (by decide : 2 ≤ 3)
    have hBound : χ*‖P.mean i z‖ ≤ C₀*P.meanCap i 0*weight 2 P.A P.r := by
      simpa only [χ,z,profileSlabTimeSlice,iteratedDerivWithin_zero,norm_iteratedFDeriv_zero,Nat.zero_add] using h
    exact hBound.trans ((mul_le_mul_of_nonneg_left hUp (mul_nonneg hC₀.le hCap)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (P.caps_nonneg i 1).1) hC₀.le) hW₀))
  have hD (i : ℕ) (hi : i ∈ I) : χ*‖fderivWithin ℝ (P.mean i) S z‖ ≤ C i := by
    have ht := read P hT ha hR i hi t 1 0 (by decide) (by decide) x
    have hx := read P hT ha hR i hi t 0 1 (by decide) (by decide) x
    have hT' : χ*‖derivWithin (fun s => P.mean i (s,x)) (Set.Icc 0 T) t‖ ≤
        C₀*P.meanCap i 1*weight 3 P.A P.r := by
      simpa only [χ,profileSlabTimeSlice,iteratedDerivWithin_one,norm_iteratedFDeriv_zero,Nat.zero_add] using ht
    have hX' : χ*‖fderiv ℝ (fun y => P.mean i (t,y)) x‖ ≤ C₀*P.meanCap i 0*weight 3 P.A P.r := by
      have hs : profileSlabTimeSlice T (P.mean i) 0 t = fun y => P.mean i (t,y) := by
        funext y
        simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
      simpa only [χ,hs,norm_iteratedFDeriv_one,Nat.add_zero] using hx
    have hNorm := norm_fderivWithin_closedSlab_le_time_add_space hT isOpen_univ
      ((hM i hi).differentiableOn (by simp)) t x (mem_univ x)
    calc
      _ ≤ χ*(‖derivWithin (fun s => P.mean i (s,x)) (Set.Icc 0 T) t‖+
          ‖fderiv ℝ (fun y => P.mean i (t,y)) x‖) := mul_le_mul_of_nonneg_left hNorm hχ
      _ ≤ _ := by
        rw [mul_add]
        exact (add_le_add hT' hX').trans_eq (by dsimp only [C]; ring)
  have hDer : fderivWithin ℝ M S z = ∑ i ∈ I, (freq⁻¹)^i • fderivWithin ℝ (P.mean i) S z := by
    apply HasFDerivWithinAt.fderivWithin _ (hS z hz)
    exact HasFDerivWithinAt.fun_sum (fun i hi =>
      (((hM i hi).differentiableOn (by simp)) z hz).hasFDerivWithinAt.const_smul ((freq⁻¹)^i))
  refine ⟨hSum (fun i => P.mean i z) hV,?_⟩
  change χ*‖fderivWithin ℝ M S z‖ ≤ H*δ
  rw [hDer]
  exact hSum (fun i => fderivWithin ℝ (P.mean i) S z) hD

end ChaplyginBlowup.Acoustic

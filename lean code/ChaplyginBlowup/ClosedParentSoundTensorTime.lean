import ChaplyginBlowup.ClosedParentSoundCylinderTime
import ChaplyginBlowup.ProfileTotalJetRates

/-! The pressure and velocity coefficients retain the same finite
time grades as their parent state on the closed slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 18000000 in
/-- The finite tensor bounds for the full acoustic state and both
physical components are read from the same cylinder arrays. -/
theorem ParentSoundCylinderWords.full_state_total_jets {T a R A r H : ℝ} {q : ℕ}
    {W : SpaceTime → SoundState} (h : ParentSoundCylinderWords T a R A r H q W)
    (hT : 0 < T) (hr : 1 ≤ r) (hH : 0 ≤ H)
    (hW : ContDiffOn ℝ ∞ W (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    ProfileTotalJetBound T (soundFibreEquiv ∘ W) q 0 A (4*r) (fun _ => H+1) ∧
    ProfileTotalJetBound T (fun z => (W z).snd) q 0 A (4*r) (fun _ => H+1) ∧
    ProfileTotalJetBound T (fun z => (W z).fst) q 0 A (4*r) (fun _ => H+1) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let U := soundFibreEquiv ∘ W
  let V : SoundProfile := W ∘ Prod.fst
  have hU : ContDiffOn ℝ ∞ U S := soundFibreEquiv.contDiff.comp_contDiffOn hW
  have hV : ContDiffOn ℝ ∞ V (S ×ˢ (univ : Set ℝ)) :=
    hW.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hTensor : ProfileTotalJetBound T U q 0 A (4*r) (fun _ => H+1) := by
    intro t j hj x m
    let g := profileSlabTimeSlice T (profileSoundFibre V) j t
    let ℓ := inl ℝ Space ℝ
    have hg := profileSlabTimeSlice_contDiff hT (profileSoundFibre_contDiffOn hV) j t
    have hRead : profileSlabTimeSlice T U j t = g ∘ ℓ := by
      funext y
      rfl
    rw [hRead, ℓ.iteratedFDeriv_comp_right hg x (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
    have hIn : ‖(iteratedFDeriv ℝ m g (ℓ x)).compContinuousLinearMap (fun _ => ℓ)‖ ≤
        ‖iteratedFDeriv ℝ m g (ℓ x)‖ := by
      refine ((iteratedFDeriv ℝ m g (ℓ x)).norm_compContinuousLinearMap_le (fun _ => ℓ)).trans ?_
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_inl_le_one ..))
    have hWord := h.full_state_pointwise hT hr hW t j hj m (ℓ x)
    have hArray := norm_iteratedFDerivWithin_le_labelAngle_jet isOpen_univ (mem_univ (ℓ x)) g hg.contDiffOn m
    rw [iteratedFDerivWithin_univ] at hArray
    refine hIn.trans (hArray.trans ?_)
    calc
      _ ≤ (4:ℝ)^m*((H+1)*weight (m+j) A r) :=
        mul_le_mul_of_nonneg_left hWord (by positivity)
      _ ≤ (4:ℝ)^(m+j)*((H+1)*weight (m+j) A r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m j))
          (by unfold weight; positivity)
      _ = _ := by simp only [Nat.add_zero,weight,mul_pow]; ring
  let C := WithLp.fstL 2 ℝ ℝ Space
  let L := WithLp.sndL 2 ℝ ℝ Space
  have hC : ‖C‖ ≤ 1 := C.opNorm_le_bound zero_le_one fun y => by
    change ‖y.fst‖ ≤ 1*‖y‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) y
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    change ‖y.snd‖ ≤ 1*‖y‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y
  have hNonneg : 0 ≤ H+1 := by positivity
  have hRad : 0 ≤ 4*r := by positivity
  have hSpeed := (hTensor.map hT C hU).mono_budget hRad
    (K := fun _ => H+1) (fun _ _ => mul_le_of_le_one_left hNonneg hC)
  have hVelocity := (hTensor.map hT L hU).mono_budget hRad
    (K := fun _ => H+1) (fun _ _ => mul_le_of_le_one_left hNonneg hL)
  exact ⟨hTensor,hSpeed,hVelocity⟩

end ChaplyginBlowup.Acoustic

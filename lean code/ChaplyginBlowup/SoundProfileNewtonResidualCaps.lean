import ChaplyginBlowup.SoundProfileInductivePointwise
import ChaplyginBlowup.ProfileOrderedFDerivNorm

/-! Read the mass and momentum input caps for the Newton trial from the
same normalized periodic residual. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 9000000 in
/-- The zero and first space-angle arrays of the same normalized
residual give the scalar mass and differential momentum caps. -/
theorem preparedPacketResidualCaps_of_cylinderWords {T R C₀ C₁ : ℝ} (hT : 0 < T)
    (Q : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let F := profileSoundFibre Q
    let J (t : I) (m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F 0 t m
    let Ls := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Lv := (fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Cmass := ‖Ls‖*C₀
    let Cmom := ‖Lv‖*(4*C₁)
    ContDiffOn ℝ ∞ Q Ω → (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) (2*Real.pi)) →
    (∀ t, MemLp (J t 0) ∞ (profileCylinderMeasure 0 R) ∧ lpNorm (J t 0) ∞ (profileCylinderMeasure 0 R) ≤ C₀) →
    (∀ t, MemLp (J t 1) ∞ (profileCylinderMeasure 0 R) ∧ lpNorm (J t 1) ∞ (profileCylinderMeasure 0 R) ≤ C₁) →
    0 ≤ Cmass ∧ 0 ≤ Cmom ∧
    (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) ∧
    ∀ (t : I) (y : Space × ℝ), ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom := by
  intro I S Ω F J Ls Lv Cmass Cmom hQ hPer h₀ h₁
  have hF := profileSoundFibre_contDiffOn hQ
  have hPeriod (t : I) (x : Space) : Function.Periodic (fun θ => F (t,(x,θ))) (2*Real.pi) :=
    fun θ => congrArg soundFibreEquiv (hPer (t,x) ⟨t.property,mem_univ _⟩ θ)
  have h0 (t : I) := norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT F hF hPeriod t 0 0 1 (h₀ t).1 (h₀ t).2
  have h1 (t : I) := norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT F hF hPeriod t 0 1 1 (h₁ t).1 (h₁ t).2
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (J t₀ 0 (0,0))).trans (h0 t₀ (0,0))
  have hC₁ : 0 ≤ C₁ := (norm_nonneg (J t₀ 1 (0,0))).trans (h1 t₀ (0,0))
  refine ⟨mul_nonneg (norm_nonneg _) hC₀,mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hC₁),?_,?_⟩
  · intro t y
    let g := profileSlabTimeSlice T F 0 t
    have hg := profileSlabTimeSlice_contDiff hT hF 0 t
    have ht : ‖g y‖ ≤ ‖orderedWordJet transverseLabelAngleAxis g y 0‖ := by
      have h := norm_iteratedFDerivWithin_le_labelAngle_jet isOpen_univ (mem_univ y) g hg.contDiffOn 0
      simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_zero,pow_zero,one_mul] using h
    have hgj : ‖orderedWordJet transverseLabelAngleAxis g y 0‖ ≤ C₀ := by
      simpa only [J,profileSlabTimeWordJet,one_smul] using h0 t y
    have hread : Ls (g y) = (Q ((t,y.1),y.2)).snd := by
      simp only [Ls,g,profileSlabTimeSlice,iteratedDerivWithin_zero,comp_apply,F,profileSoundFibre,
        ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [← hread,← Real.norm_eq_abs]
    exact (Ls.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ht.trans hgj) (norm_nonneg _))
  · intro t y
    let g := profileSlabTimeSlice T F 0 t
    have hg := profileSlabTimeSlice_contDiff hT hF 0 t
    have ht : ‖fderiv ℝ g y‖ ≤ 4*‖orderedWordJet transverseLabelAngleAxis g y 1‖ := by
      have h := norm_iteratedFDerivWithin_le_labelAngle_jet isOpen_univ (mem_univ y) g hg.contDiffOn 1
      simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_one,pow_one] using h
    have hgj : ‖orderedWordJet transverseLabelAngleAxis g y 1‖ ≤ C₁ := by
      simpa only [J,profileSlabTimeWordJet,one_smul] using h1 t y
    have hread : (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) = Lv ∘ g := by
      funext w
      simp only [Function.comp_apply,Lv,g,profileSlabTimeSlice,iteratedDerivWithin_zero,comp_apply,F,
        profileSoundFibre,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [hread,(Lv.hasFDerivAt.comp y ((hg.differentiable (by simp) y).hasFDerivAt)).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hgj (by norm_num))) (norm_nonneg _))

end ChaplyginBlowup.Acoustic

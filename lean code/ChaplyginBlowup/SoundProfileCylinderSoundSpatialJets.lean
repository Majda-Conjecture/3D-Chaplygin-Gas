import ChaplyginBlowup.SoundProfileNewtonResidualCaps

/-! Read the sound component's pointwise space-angle tensors from the
same closed cylinder arrays used for the finite approximation. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 10000000 in
theorem cylinderSoundSpatialJets_of_closedWords {T R : ℝ} (hT : 0 < T)
    (Q : SoundProfile) (M : ℕ) (B : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let F := profileSoundFibre Q
    let J (t : I) (m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F 0 t m
    let L := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    ContDiffOn ℝ ∞ Q Ω → (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) (2*Real.pi)) →
    (∀ t m, m ≤ M → MemLp (J t m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J t m) ∞ (profileCylinderMeasure 0 R) ≤ B m) →
    ∀ (t : I) (y : Space × ℝ) m, m ≤ M →
      ‖iteratedFDeriv ℝ m (fun z : Space × ℝ => (Q ((t,z.1),z.2)).snd) y‖ ≤ ‖L‖ * (4^m*B m) := by
  intro I S Ω F J L hQ hPer hBounds t y m hm
  have hF := profileSoundFibre_contDiffOn hQ
  have hPeriod (t : I) (x : Space) : Function.Periodic (fun θ => F (t,(x,θ))) (2*Real.pi) :=
    fun θ => congrArg soundFibreEquiv (hPer (t,x) ⟨t.property,mem_univ _⟩ θ)
  have hj := norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT F hF hPeriod t 0 m 1
    (hBounds t m hm).1 (hBounds t m hm).2 y
  let g := profileSlabTimeSlice T F 0 t
  have hg := profileSlabTimeSlice_contDiff hT hF 0 t
  have hD := norm_iteratedFDerivWithin_le_labelAngle_jet isOpen_univ (mem_univ y) g hg.contDiffOn m
  rw [iteratedFDerivWithin_univ] at hD
  have hgj : ‖orderedWordJet transverseLabelAngleAxis g y m‖ ≤ B m :=
    by simpa only [J,profileSlabTimeWordJet,one_smul] using hj
  have hread : (fun z : Space × ℝ => (Q ((t,z.1),z.2)).snd) = L ∘ g := by
    funext z
    simp only [Function.comp_apply,L,g,profileSlabTimeSlice,iteratedDerivWithin_zero,comp_apply,F,
      profileSoundFibre,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hread]
  have hTop : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  apply (L.norm_iteratedFDeriv_comp_left hg.contDiffAt hTop).trans
  apply mul_le_mul_of_nonneg_left (hD.trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left hgj (by positivity)

end ChaplyginBlowup.Acoustic

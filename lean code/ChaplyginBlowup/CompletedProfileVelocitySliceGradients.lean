import ChaplyginBlowup.SoundProfileCompletedNewtonReadouts
import ChaplyginBlowup.SoundProfileCylinderSoundSpatialJets

/-! The velocity projection of every measured space-angle slice,
including the two end times, has the common first-derivative budget. -/

noncomputable section
open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight

set_option maxHeartbeats 7500000 in
theorem ClosedSoundProfilePrefix.velocity_slice_gradient_caps
    {T w R Peak : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp lead)
    (hT : 0 < T) (hPeak : 0 ≤ Peak) (amplitude : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let B := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    ∀ i ∈ Finset.Icc 1 N, ∀ (t : Icc (0:ℝ) T) (y : Space × ℝ),
      let W (z : Space × ℝ) := (P.mean i (t,z.1)+P.oscillation i ((t,z.1),z.2)).fst
      DifferentiableAt ℝ W y ∧ ‖fderiv ℝ W y‖ ≤ 4*B := by
  intro Bword B
  obtain ⟨one,_hB,words,_pointwise⟩ := P.preparedLevelReadouts hT hPeak amplitude
  intro i hi t y W
  let Q : SoundProfile := fun z => P.mean i z.1+P.oscillation i z
  let F := profileSoundFibre Q
  let g := profileSlabTimeSlice T F 0 t
  let L := (fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
  obtain ⟨smooth,period,_,_⟩ := P.completedStateWords hT amplitude i hi
  have smoothF := profileSoundFibre_contDiffOn smooth
  have periodF (s : Icc (0:ℝ) T) (x : Space) : Function.Periodic (fun θ => F (s,(x,θ))) (2*Real.pi) :=
    fun θ => congrArg soundFibreEquiv (period (s,x) ⟨s.property,mem_univ _⟩ θ)
  have caps : MemLp (profileSlabTimeWordJet transverseLabelAngleAxis 1 F 0 t 1) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (profileSlabTimeWordJet transverseLabelAngleAxis 1 F 0 t 1) ∞ (profileCylinderMeasure 0 R) ≤
        Bword*weight 1 P.A P.r := by simpa only [inv_one,Nat.add_zero] using (words i hi t 0 (by decide) 1).2.2
  have measured := norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT F smoothF periodF t 0 1 1 caps.1 caps.2 y
  have smoothG : ContDiff ℝ ∞ g := profileSlabTimeSlice_contDiff hT smoothF 0 t
  have tensor := norm_iteratedFDerivWithin_le_labelAngle_jet isOpen_univ (mem_univ y) g smoothG.contDiffOn 1
  rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_one,pow_one] at tensor
  have coord : ‖orderedWordJet transverseLabelAngleAxis g y 1‖ ≤ Bword*weight 1 P.A P.r := by
    simpa only [profileSlabTimeWordJet,one_smul] using measured
  have readout : W = L ∘ g := by
    funext u
    simp only [Function.comp_apply,L,g,profileSlabTimeSlice,iteratedDerivWithin_zero,comp_apply,F,
      profileSoundFibre,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have d : HasFDerivAt W (L.comp (fderiv ℝ g y)) y := by
    rw [readout]
    exact L.hasFDerivAt.comp y ((smoothG.differentiable (by simp) y).hasFDerivAt)
  have lcap : ‖L‖ ≤ ‖soundFibreEquiv.symm.toContinuousLinearMap‖ := (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Space ℝ))
  refine ⟨d.differentiableAt,?_⟩
  rw [d.fderiv]
  exact (opNorm_comp_le _ _).trans ((mul_le_mul lcap (tensor.trans (mul_le_mul_of_nonneg_left coord (by norm_num)))
    (norm_nonneg _) (norm_nonneg _)).trans_eq (by dsimp only [B]; ring))

end ChaplyginBlowup.Acoustic

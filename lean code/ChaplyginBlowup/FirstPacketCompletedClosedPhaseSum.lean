import ChaplyginBlowup.FirstPacketSelectedSeedCompletedPrefix
import ChaplyginBlowup.PreparedPacketClosedPhysicalResidual

/-! Evaluate one completed prefix on its original transported phase.
The finite sum and normalized residual use the same parent on both faces. -/

noncomputable section
open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem FirstOuterRayPhysicalFlow.completed_prefix_closed_phase_sum
    {μ S ℓ K Tseed freqParent Rseed G B Rmean Peak : ℝ} {b N : ℕ} {u : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
    (hWindow : S/μ ≤ Tseed) (hRseed : 0 < Rseed)
    (state : FirstOuterSeedState true (S/μ) Tseed freqParent Rseed G b u B) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let Ω := slab ×ˢ (univ : Set ℝ)
    let X (w : SpaceTime) := ray.maps w.1 w.2
    let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
    let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
    let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
    let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
    ∀ (amp : I → ℝ) (a : SpaceTime → Space)
      (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) old φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
      (∀ i ∈ Finset.Icc 1 N, ∀ w ∈ Ω,
        P.mean i (soundSpaceReflect w.1)+P.oscillation i (soundProfileInputReflect w) =
          soundStateReflect (P.mean i w.1+P.oscillation i w)) →
      ∀ {freq : ℝ}, freq ≠ 0 →
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      let Q := normalizedProfileRemainderWithin slab N freq⁻¹ old φ V
      ContDiffOn ℝ ∞ old slab ∧ ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ normal slab ∧
      (∀ i ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V i) Ω ∧
        ∀ w ∈ slab, Function.Periodic (fun θ => V i (w,θ)) (2*Real.pi)) ∧
      ContDiffOn ℝ ∞ Z slab ∧ ContDiffOn ℝ ∞ Q Ω ∧
      (∀ w ∈ slab, Function.Periodic (fun θ => Q (w,θ)) (2*Real.pi)) ∧
      EqOn (fun w => soundJetResidual (Z w) (fderivWithin ℝ Z slab w))
        (fun w => (freq⁻¹)^N • Q (phaseGraph freq φ w)) slab ∧
      (∀ w ∈ slab, Z (soundSpaceReflect w) = soundStateReflect (Z w)) ∧
      ∀ W : SpaceTime → SoundState, ContDiff ℝ 2 W → EqOn W Z slab →
        EqOn (soundResidual (fun w => (W w).fst) (fun w => (W w).snd))
          (fun w => (freq⁻¹)^N • Q (phaseGraph freq φ w)) slab := by
  intro T I slab Ω X Y normal φ old amp a P hAmp hParity freq hFreq V Z Q
  have hOld : ContDiffOn ℝ ∞ old slab :=
    state.parent.smooth.mono (prod_mono (Icc_subset_Icc_right hWindow) Subset.rfl)
  obtain ⟨hPhase,hNormal,_phaseRest⟩ := ray.closed_material_phase n₀
  have hProfiles : ∀ i ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V i) Ω ∧
      ∀ w ∈ slab, Function.Periodic (fun θ => V i (w,θ)) (2*Real.pi) :=
    fun i hi => ⟨(P.completedStateWords ray.time_pos hAmp i hi).1,
      (P.completedStateWords ray.time_pos hAmp i hi).2.1⟩
  obtain ⟨hZ,hQ,hPeriodic,hResidual⟩ := closedSoundProfileResidual_eq_normalized_of_profiles
    ray.time_pos N hOld hPhase hProfiles P.coefficients_zero hFreq
  have hExact : EqOn (fun w => soundJetResidual (old w) (fderivWithin ℝ old slab w)) 0 slab :=
    soundJetResidualWithin_zero_of_exact_parent ray.time_pos hWindow state.parent.solves hOld
  obtain ⟨hOldReflect,_hNormalReflect,_hFlowReflect,hPhaseReflect⟩ :=
    ray.closed_reflection_of_exact_seed hWindow hRseed state n₀
  have hZReflect : ∀ w ∈ slab, Z (soundSpaceReflect w) = soundStateReflect (Z w) :=
    finiteSoundPhaseGraph_reflect (V := V) N freq hOldReflect hPhaseReflect
      (fun i hi w hw => hParity i hi w hw)
  refine ⟨hOld,hPhase,hNormal,hProfiles,hZ,hQ,hPeriodic,?_,hZReflect,?_⟩
  case refine_2 =>
    intro W hW hEq w hw
    have hDiff := hW.differentiable (by norm_num) w
    have hDer : fderivWithin ℝ Z slab w = fderiv ℝ W w :=
      (fderivWithin_congr' hEq.symm hw).trans
        (hDiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (((uniqueDiffOn_Icc ray.time_pos).prod uniqueDiffOn_univ) w hw))
    have h := hResidual hw
    change soundJetResidual (Z w) (fderivWithin ℝ Z slab w)-
      soundJetResidual (old w) (fderivWithin ℝ old slab w) = _ at h
    have hZero : soundJetResidual (old w) (fderivWithin ℝ old slab w) = 0 := hExact hw
    rw [hZero,sub_zero,← hEq hw,hDer,
      soundJetResidual_eq_soundResidual hDiff.fst hDiff.snd] at h
    exact h
  case refine_1 =>
    intro w hw
    have hZero : soundJetResidual (old w) (fderivWithin ℝ old slab w) = 0 := hExact hw
    have h := hResidual hw
    change soundJetResidual (Z w) (fderivWithin ℝ Z slab w)-
      soundJetResidual (old w) (fderivWithin ℝ old slab w) = _ at h
    simpa only [hZero,sub_zero] using h

end ChaplyginBlowup.Seed

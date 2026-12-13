import ChaplyginBlowup.ScaledSoundTrialPhysicalFirstOrderCaps
import ChaplyginBlowup.ScaledSoundTrialVelocityJacobianDerivative

/-! One low graph cap for the actual perturbation, shared by the
curvature, radial envelope, and relative particle flow estimates. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 30000000 in
theorem exists_scaledSoundTrial_commonPhysicalCaps :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T freq a R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
        0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → ∀ {b : ℕ}, 6 ≤ b →
        let p := zero_lt_one.trans_le hf
        let E := ScaledSoundCorrectionSpace hT.le p b
        let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
        ∀ (base z : E),
        (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m),
          lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) u = z) →
        ∀ (c s : SpaceTime → ℝ) (v w : SpaceTime → Space),
        ContDiff ℝ 2 c → ContDiff ℝ 2 s → ContDiff ℝ 2 v → ContDiff ℝ 2 w →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x))) →
        (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => soundPerturbation (v+w) (c+s) (t,x))) →
        (∀ (t : Icc (0:ℝ) T), (Z base t : Space → AcousticFibre) =ᵐ[volume]
          fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
        (∀ (t : Icc (0:ℝ) T), (Z (base+z) t : Space → AcousticFibre) =ᵐ[volume]
          fun x => conjugatingWeight a R x • soundPerturbation (v+w) (c+s) (t,x)) →
        let δ := C*(freq^6*‖z‖)
        ∀ (t : Icc (0:ℝ) T) x, let y : SpaceTime := (t,x)
          let χ := conjugatingWeight a R x
          χ*|s y| ≤ δ ∧ χ*‖w y‖ ≤ δ ∧ χ*‖fderiv ℝ s y‖ ≤ δ ∧
            χ*‖fderiv ℝ w y‖ ≤ δ ∧ χ*‖fderiv ℝ (velocityJacobian w) y‖ ≤ δ := by
  let A := exists_scaledSoundTrial_physicalFirstOrderCaps.choose
  let B := exists_scaledSoundTrial_velocityJacobianDerivativeBound.choose
  obtain ⟨hA,hFirst⟩ := exists_scaledSoundTrial_physicalFirstOrderCaps.choose_spec
  obtain ⟨_,hSecond⟩ := exists_scaledSoundTrial_velocityJacobianDerivativeBound.choose_spec
  let C := max A B
  refine ⟨C,hA.trans_le (le_max_left _ _),?_⟩
  intro T freq a R hT hf ha ha' hR b hb p E Z base z hLift c s v w hc hs hv hw
    hBase hTrial hBaseRep hTrialRep δ
  have hSmall : A*(freq^5*‖z‖) ≤ δ := by
    have hFreq : freq^5 ≤ freq^6 := pow_le_pow_right₀ hf (by omega)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFreq (norm_nonneg _)) hA.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
  let first := @hFirst T freq a R hT hf ha ha' hR b (by omega) base z hLift c s v w
    (hc.of_le (by norm_num)) (hs.of_le (by norm_num)) (hv.of_le (by norm_num)) (hw.of_le (by norm_num))
    hBaseRep hTrialRep
  let U (t : Icc (0:ℝ) T) x := soundPerturbation (v+w) (c+s) (t,x)
  let V (t : Icc (0:ℝ) T) x := soundPerturbation v c (t,x)
  have hVel (t : Icc (0:ℝ) T) x : (U t x-V t x).snd = w (t,x) := by
    change v (t,x)+w (t,x)-v (t,x) = w (t,x)
    abel
  let second := @hSecond T freq a R hT hf ha ha' hR b hb base z hLift U V w hTrial hBase hw
    hVel hTrialRep hBaseRep
  intro t x y χ
  obtain ⟨hS,hW,hDs,hDw⟩ := first y ⟨t.property,mem_univ x⟩
  exact ⟨hS.trans hSmall,hW.trans hSmall,hDs.trans hSmall,hDw.trans hSmall,
    (second t x).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))⟩

end ChaplyginBlowup.Acoustic

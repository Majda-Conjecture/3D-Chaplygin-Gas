import ChaplyginBlowup.LocalSoundProfileMean
import ChaplyginBlowup.SoundLongitudinalSmooth

/-! The longitudinal angular inverse on the open region of nonvanishing
phase gradient. The phase direction and the sound speed vary with position. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

theorem exists_longitudinalProfile_on_open {P : ℝ} (hP : 0 < P) {O : Set SpaceTime}
    (hO : IsOpen O) {c : SpaceTime → ℝ} {m : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hm : ContDiffOn ℝ ∞ m O)
    (hc₀ : ∀ z ∈ O, c z ≠ 0) (hm₀ : ∀ z ∈ O, m z ≠ 0)
    {F : SoundProfile} (hF : ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ)))
    (hPer : ∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) P)
    (hZero : ∀ z ∈ O, averageOf P (fun θ => F (z,θ)) = 0) :
    ∃ W : SoundProfile, ContDiffOn ℝ ∞ W (O ×ˢ (univ : Set ℝ)) ∧
      W = (fun w => -phaseAcousticInverse (c w.1) (m w.1)
        (normalizedPrimitive P (fun θ => F (w.1,θ)) w.2)) ∧
      (∀ z ∈ O, Function.Periodic (fun θ => W (z,θ)) P ∧
        averageOf P (fun θ => W (z,θ)) = 0 ∧
        ∀ θ, (∃ b : ℝ, (W (z,θ)).fst = b • m z) ∧
          profileAngleDerivative W (z,θ) = -phaseAcousticInverse (c z) (m z) (F (z,θ))) ∧
      (∀ z ∈ O, (∀ θ, F (z,θ) = F (z,0)) → ∀ θ, W (z,θ) = 0) := by
  let U : SoundProfile := fun w => normalizedPrimitive P (fun θ => F (w.1,θ)) w.2
  let W : SoundProfile := fun w => -phaseAcousticInverse (c w.1) (m w.1) (U w)
  let Ω := O ×ˢ (univ : Set ℝ)
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hU : ContDiffOn ℝ ∞ U Ω := normalizedPrimitive_joint_contDiff_on_open hP.le hO hF
  have hC : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => c w.1) Ω :=
    hc.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hM : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => m w.1) Ω :=
    hm.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hD := hC.mul ((contDiff_norm_sq ℝ).comp_contDiffOn hM)
  have hDen (w : SpaceTime × ℝ) (hw : w ∈ Ω) : c w.1*‖m w.1‖^2 ≠ 0 :=
    mul_ne_zero (hc₀ _ hw.1) (pow_ne_zero _ (norm_ne_zero_iff.mpr (hm₀ _ hw.1)))
  have hW : ContDiffOn ℝ ∞ W Ω := by
    exact (((hU.snd.neg.div hD hDen).smul hM).prodMk
      ((hM.inner ℝ hU.fst).neg.div hD hDen)).neg
  refine ⟨W,hW,rfl,?_,?_⟩
  swap
  · intro z hz hConst θ
    have hEq : (fun s => F (z,s)) = fun _ : ℝ => F (z,0) := funext hConst
    have hZ := hZero z hz
    rw [hEq,averageOf,intervalIntegral.integral_const,sub_zero,smul_smul,
      inv_mul_cancel₀ hP.ne',one_smul] at hZ
    change -phaseAcousticInverse (c z) (m z) (normalizedPrimitive P (fun s => F (z,s)) θ) = 0
    rw [hEq,hZ]
    simp [normalizedPrimitive,averageOf,phaseAcousticInverse]
  intro z hz
  have hFz : Continuous (fun θ => F (z,θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hF.contDiffAt (hΩ.mem_nhds ⟨hz,mem_univ θ⟩)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  let A : SoundState →L[ℝ] SoundState := ((c z*‖m z‖^2)⁻¹) •
    (((toSpanSingleton ℝ (m z)).comp (snd ℝ Space ℝ)).prod
      ((innerSL ℝ (m z)).comp (fst ℝ Space ℝ)))
  have hA (Y : SoundState) : A Y = -phaseAcousticInverse (c z) (m z) Y := by
    apply Prod.ext
    · change ((c z*‖m z‖^2)⁻¹) • (Y.snd • m z) = -((-Y.snd/(c z*‖m z‖^2)) • m z)
      rw [smul_smul,← neg_smul]
      congr 1
      ring
    · change (c z*‖m z‖^2)⁻¹*⟪m z,Y.fst⟫ = -(-⟪m z,Y.fst⟫/(c z*‖m z‖^2))
      ring
  have hEq : (fun θ => W (z,θ)) = fun θ => A (U (z,θ)) := funext fun θ => (hA _).symm
  have hUz : Continuous (fun θ => U (z,θ)) := continuous_iff_continuousAt.mpr fun θ =>
    (normalizedPrimitive_hasDerivAt P hFz θ).continuousAt
  refine ⟨?_,?_,?_⟩
  · rw [hEq]
    exact fun θ => congrArg A (normalizedPrimitive_periodic hP hFz (hPer z hz) (hZero z hz) θ)
  · rw [hEq,averageOf,A.intervalIntegral_comp_comm (hUz.intervalIntegrable _ _),← map_smul]
    change A (averageOf P (normalizedPrimitive P (fun θ => F (z,θ)))) = 0
    rw [averageOf_normalizedPrimitive hP hFz,map_zero]
  · intro θ
    refine ⟨⟨-(-((U (z,θ)).snd)/(c z*‖m z‖^2)),?_⟩,?_⟩
    · change -((-((U (z,θ)).snd)/(c z*‖m z‖^2)) • m z) =
        (-(-((U (z,θ)).snd)/(c z*‖m z‖^2))) • m z
      rw [neg_smul]
    · have hs := A.hasFDerivAt.comp_hasDerivAt θ (normalizedPrimitive_hasDerivAt P hFz θ)
      change HasDerivAt (fun s => A (U (z,s))) (A (F (z,θ))) θ at hs
      rw [← hEq,hA] at hs
      have hd := ((hW.contDiffAt (hΩ.mem_nhds ⟨hz,mem_univ θ⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right z θ)
      have hSlice : HasDerivAt (fun s => W (z,s)) (profileAngleDerivative W (z,θ)) θ := by
        simpa only [Function.comp_def, profileAngleDerivative,comp_apply,inr_apply] using hd.hasDerivAt
      exact hSlice.deriv.symm.trans hs.deriv

end ChaplyginBlowup.Acoustic

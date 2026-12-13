import ChaplyginBlowup.SoundProfileMean
import ChaplyginBlowup.ProfileAngularSmooth
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The angle-average identities only require smoothness on the open
physical region where the oscillatory profiles are constructed. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open Angle

private theorem exists_localizedProfile {O : Set SpaceTime} (hO : IsOpen O)
    {V : SoundProfile} (hV : ContDiffOn ℝ ∞ V (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O) :
    ∃ W : SoundProfile, ContDiff ℝ ∞ W ∧
      (∀ᶠ x in 𝓝 z, ∀ θ : ℝ, W (x,θ) = V (x,θ)) ∧
      ∀ θ : ℝ, W =ᶠ[𝓝 (z,θ)] V := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hz)
  let b : ContDiffBump z :=
    ⟨r/4,r/2,by positivity,by linarith⟩
  let W (w : SpaceTime × ℝ) := b w.1 • V w
  have hS : tsupport (b : SpaceTime → ℝ) ⊆ O := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r/2 < r; linarith)).trans hBall
  have hSmooth : ContDiff ℝ ∞ W := by
    apply contDiff_iff_contDiffAt.2
    intro w
    by_cases hw : w.1 ∈ O
    · exact ((b.contDiff.comp contDiff_fst).contDiffAt).smul
        (hV.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hw,mem_univ _⟩))
    · have hb : (b : SpaceTime → ℝ) =ᶠ[𝓝 w.1] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hw (hS h))
      have hW : W =ᶠ[𝓝 w] 0 := by
        filter_upwards [hb.comp_tendsto continuous_fst.continuousAt] with y hy
        change b y.1 = 0 at hy
        simp only [W,hy,zero_smul,Pi.zero_apply]
      exact contDiffAt_const.congr_of_eventuallyEq hW
  have hNear : ∀ᶠ x in 𝓝 z, ∀ θ : ℝ, W (x,θ) = V (x,θ) := by
    filter_upwards [b.eventuallyEq_one] with x hx θ
    change b x = 1 at hx
    simp only [W,hx,one_smul]
  refine ⟨W,hSmooth,hNear,?_⟩
  intro θ
  filter_upwards [continuous_fst.continuousAt.eventually hNear] with w hw
  exact hw w.2

set_option maxHeartbeats 4300000 in
theorem profileLinearized_average_on_open {P : ℝ} (hP : 0 ≤ P)
    {O : Set SpaceTime} (hO : IsOpen O) (Z : SpaceTime → SoundState)
    {V : SoundProfile} (hV : ContDiffOn ℝ ∞ V (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O) :
    averageOf P (fun θ => profileLinearized Z V (z,θ)) =
      soundJetResidual (Z z) (fderiv ℝ (fun x => averageOf P (fun θ => V (x,θ))) z) +
        soundSpaceOperator (averageOf P (fun θ => V (z,θ))) (fderiv ℝ Z z) := by
  obtain ⟨W,hW,hNear,hEq⟩ := exists_localizedProfile hO hV hz
  have hM : (fun x => averageOf P (fun θ => W (x,θ))) =ᶠ[𝓝 z]
      (fun x => averageOf P (fun θ => V (x,θ))) := by
    filter_upwards [hNear] with x hx
    rw [show (fun θ => W (x,θ)) = (fun θ => V (x,θ)) from funext hx]
  have hLin : (fun θ => profileLinearized Z W (z,θ)) = (fun θ => profileLinearized Z V (z,θ)) := by
    funext θ
    simp only [profileLinearized,profileSlowJet,(hEq θ).fderiv_eq (𝕜 := ℝ),(hEq θ).eq_of_nhds]
  have hD := hM.fderiv_eq (𝕜 := ℝ)
  have hM₀ := hM.eq_of_nhds
  rw [← hLin,← hD,← hM₀]
  exact profileLinearized_average hP Z hW z

private theorem exists_localized_periodic_slice {P : ℝ}
    {O : Set SpaceTime} (hO : IsOpen O) {V : SoundProfile}
    (hV : ContDiffOn ℝ ∞ V (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O) (hPer : Function.Periodic (fun θ => V (z,θ)) P) :
    ∃ W : SoundProfile, ContDiff ℝ ∞ W ∧ Function.Periodic (fun θ => W (z,θ)) P ∧
      ∀ θ, profileAngleDerivative W (z,θ) = profileAngleDerivative V (z,θ) := by
  obtain ⟨W,hW,_,hEq⟩ := exists_localizedProfile hO hV hz
  have hWPer : Function.Periodic (fun θ => W (z,θ)) P := by
    intro θ
    change W (z,θ+P) = W (z,θ)
    rw [(hEq (θ+P)).eq_of_nhds,(hEq θ).eq_of_nhds]
    exact hPer θ
  refine ⟨W,hW,hWPer,fun θ => ?_⟩
  unfold profileAngleDerivative
  rw [(hEq θ).fderiv_eq (𝕜 := ℝ)]

theorem profileAngleDerivative_average_zero_on_open {P : ℝ}
    {O : Set SpaceTime} (hO : IsOpen O) {V : SoundProfile}
    (hV : ContDiffOn ℝ ∞ V (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O) (hPer : Function.Periodic (fun θ => V (z,θ)) P) :
    averageOf P (fun θ => profileAngleDerivative V (z,θ)) = 0 := by
  obtain ⟨W,hW,hWPer,hD⟩ := exists_localized_periodic_slice hO hV hz hPer
  rw [← funext hD]
  exact profileAngleDerivative_average_zero hW z hWPer

theorem profileFastProduct_average_of_mean_add_on_open {P : ℝ}
    {O : Set SpaceTime} (hO : IsOpen O) {V : SoundProfile}
    (hV : ContDiffOn ℝ ∞ V (O ×ˢ (univ : Set ℝ))) {z : SpaceTime} (hz : z ∈ O)
    (hPer : Function.Periodic (fun θ => V (z,θ)) P) (m : Space) (U : SoundState)
    {W : ℝ → SoundState} (hW : Continuous W) :
    averageOf P (fun θ => profileFastProduct m (U+W θ) (profileAngleDerivative V (z,θ))) =
      averageOf P (fun θ => profileFastProduct m (W θ) (profileAngleDerivative V (z,θ))) := by
  obtain ⟨G,hG,hGPer,hD⟩ := exists_localized_periodic_slice hO hV hz hPer
  simp_rw [← hD]
  exact profileFastProduct_average_of_mean_add hG z hGPer m U hW

theorem normalizedPrimitive_joint_contDiff_on_open {P : ℝ} (hP : 0 ≤ P)
    {O : Set SpaceTime} (hO : IsOpen O) {V : SoundProfile}
    (hV : ContDiffOn ℝ ∞ V (O ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ =>
      normalizedPrimitive P (fun θ => V (w.1,θ)) w.2) (O ×ˢ (univ : Set ℝ)) := by
  intro w hw
  obtain ⟨W,hW,hNear,_⟩ := exists_localizedProfile hO hV hw.1
  have hEq : (fun z : SpaceTime × ℝ => normalizedPrimitive P (fun θ => W (z.1,θ)) z.2)
      =ᶠ[𝓝 w] (fun z => normalizedPrimitive P (fun θ => V (z.1,θ)) z.2) := by
    filter_upwards [continuous_fst.continuousAt.eventually hNear] with z hz
    rw [show (fun θ => W (z.1,θ)) = (fun θ => V (z.1,θ)) from funext hz]
  exact ((normalizedPrimitive_joint_contDiff hP hW).contDiffAt.congr_of_eventuallyEq hEq.symm).contDiffWithinAt

end ChaplyginBlowup.Acoustic

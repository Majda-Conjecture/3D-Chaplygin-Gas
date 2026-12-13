import ChaplyginBlowup.SeedRawSoundAfterMeanEquation
import ChaplyginBlowup.SeedSecondTransverseIntegrandMixed

/-! In the second actual step the first profile has zero sound component.
Its slow self-interaction and its fast velocity interaction both have zero
sound component. The same mean equation removes the mean derivative, so
only the linearization of the incoming second profile remains. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem second_integrand_sound_zero {T : ℝ} (hT : 0 < T) (m : SpaceTime → Space)
    (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ (V 1) Ω → (∀ e ∈ Ω, (V 1 e).snd = 0) →
    ∀ e ∈ Ω, (meanProfileIntegrandWithin S 2 m V e).snd = 0 := by
  intro S Ω reg silent e he
  have ho : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have same : EqOn (fun y => (V 1 y).snd) (fun _ => (0:ℝ)) Ω := silent
  have der := ((reg.differentiableOn (by simp) e he).hasFDerivWithinAt.snd).fderivWithin (ho e he)
  have derivative_zero : fderivWithin ℝ (fun y => (V 1 y).snd) Ω e = 0 := by
    rw [fderivWithin_congr' same he,fderivWithin_const_apply]
  have zero (d : SpaceTime × ℝ) : ((fderivWithin ℝ (V 1) Ω e) d).snd = 0 := by
    exact congrArg (fun L : (SpaceTime × ℝ) →L[ℝ] ℝ => L d) (der.symm.trans derivative_zero)
  have slow : profileLevelPairs 1 (2-1) 2 = {(1,1)} := by decide
  have fast : profileLevelPairs 2 (2-1) (2+1) = ∅ := by decide
  simp only [meanProfileIntegrandWithin,slow,fast,Finset.sum_singleton,Finset.sum_empty,add_zero,Prod.snd_add]
  change ((fderivWithin ℝ (V 1) Ω e) ((0,(V 1 e).fst),0)).snd - (V 1 e).snd * _ = 0
  rw [zero,silent e he,zero_mul,sub_zero]

theorem second_raw_sound_on_closed_slab {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {Z M F : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile} {Rt : SoundProfile} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ M S → ContinuousOn F S → ContDiffOn ℝ ∞ m S →
    (∀ j ∈ Finset.Icc 1 2, ContDiffOn ℝ ∞ (V j) Ω) → (∀ e ∈ Ω, (V 1 e).snd = 0) →
    ContinuousOn Rt Ω → EqOn (soundJetLinearizationWithin S Z M) F S →
    EqOn F (fun z => -averageOf p (fun β => profileKnownForce 2 (m z) V (z,β) +
      (⟪m z,(V 2 (z,β)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,β)).fst,0))) O →
    EqOn Rt (fun e => let A (y : SpaceTime × ℝ) := M y.1+V 2 y
        profileLinearized Z A e+profileKnownForce 2 (m e.1) V e+
          (⟪m e.1,(A e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0)) (O ×ˢ (univ : Set ℝ)) →
    ∀ θ, EqOn (fun z => (Rt (z,θ)).snd)
      (fun z => (soundJetLinearizationWithin S Z (fun y => V 2 (y,θ)) z).snd) S := by
  intro S O Ω sZ sM cF sm reg silent cRt mean src raw θ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have s1 := reg 1 (Finset.mem_Icc.mpr ⟨le_rfl,by decide⟩)
  let B := meanProfileIntegrandWithin S 2 m V
  have isZero := second_integrand_sound_zero hT m V s1 silent
  have cB := (meanProfileIntegrandWithin_contDiffOn hs (by decide : 1 ≤ 2) sm reg).continuousOn
  have mclosed := closedMeanSource_eq_integrand_average hp.le hT (by decide : 1 ≤ 2) cF sm reg src
  have ff (z : SpaceTime) (hz : z ∈ S) : (F z).snd = 0 := by
    let π := snd ℝ Space ℝ
    have cb : Continuous (fun q : ℝ => B (z,q)) := continuousOn_univ.mp
      (cB.comp (continuous_const.prodMk continuous_id).continuousOn (fun q _ => ⟨hz,mem_univ q⟩))
    change π (F z) = 0
    rw [mclosed hz,map_neg]
    change -(π (p⁻¹ • ∫ q in (0:ℝ)..p, B (z,q))) = 0
    rw [map_smul,← π.intervalIntegral_comp_comm (cb.intervalIntegrable 0 p)]
    simp only [show (fun q : ℝ => π (B (z,q))) = fun _ => (0:ℝ) from
      funext fun q => isZero (z,q) ⟨hz,mem_univ q⟩,intervalIntegral.integral_zero,smul_zero,neg_zero]
  intro z hz
  have eq := raw_sound_after_mean_equation hT (by decide : 1 ≤ 2) sZ sM cF sm reg cRt mean raw θ hz
  simpa only [ff z hz,isZero (z,θ) ⟨hz,mem_univ θ⟩,zero_add,add_zero] using eq

end ChaplyginBlowup.Seed

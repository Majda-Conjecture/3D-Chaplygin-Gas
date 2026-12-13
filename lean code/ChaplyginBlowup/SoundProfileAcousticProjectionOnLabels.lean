import ChaplyginBlowup.ProjectedSoundProfiles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Use the genuine longitudinal projection locally on the common moving
support. The scalar continuation follows Yu Lu's construction in e06b9f7. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem exists_profile_smooth_inv {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ x : ℝ, δ ≤ x^2 → f =ᶠ[𝓝 x] (fun u : ℝ => u⁻¹) := by
  let e := δ/4
  have e₀ : 0 < e := div_pos hδ (by norm_num)
  let s (u : ℝ) := u^2/e-1
  let f (u : ℝ) := Real.smoothTransition (s u)*u⁻¹
  have ss : ContDiff ℝ ∞ s := ((contDiff_id.pow 2).div_const e).sub contDiff_const
  refine ⟨f,contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · by_cases hx : x=0
    · subst x
      have near : ∀ᶠ u in 𝓝 (0:ℝ), u^2 < e :=
        ((continuous_id.pow 2).continuousAt.eventually_lt continuousAt_const (by simpa using e₀))
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [near] with u hu
      have neg : s u ≤ 0 := sub_nonpos.mpr ((div_le_one e₀).mpr hu.le)
      exact (congrArg (· * u⁻¹) (Real.smoothTransition.zero_of_nonpos neg)).trans (zero_mul _)
    · exact (Real.smoothTransition.contDiff.comp ss).contDiffAt.mul (contDiffAt_id.inv hx)
  · intro x hx
    have gap : 2*e < x^2 := (show 2*e < δ by dsimp only [e]; linarith only [hδ]).trans_le hx
    have near : ∀ᶠ u in 𝓝 x, 2*e < u^2 :=
      continuousAt_const.eventually_lt (continuous_id.pow 2).continuousAt gap
    filter_upwards [near] with u hu
    have one : 1 ≤ s u := by
      have two : 2 ≤ u^2/e := (le_div_iff₀ e₀).mpr hu.le
      dsimp only [s]
      linarith only [two]
    exact (congrArg (· * u⁻¹) (Real.smoothTransition.one_of_one_le one)).trans (one_mul _)

/-- The acoustic projection preserves the sound component and restricts the
velocity component to the physical phase normal. -/
def profileAcousticPhaseProjection (m : Space) : SoundState →L[ℝ] SoundState :=
  ((phaseLongitudinal m).comp (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)

set_option maxHeartbeats 8500000 in
theorem exists_closedProfile_acousticProjection_on_labels {T δ : ℝ} (hδ : 0 < δ)
    {K : Set Space} (Y b : SpaceTime → Space) (F R' : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let physical (z : SpaceTime) := profileAcousticPhaseProjection (b z)
    ContDiffOn ℝ ∞ b S →
    (∀ z ∈ S, Y z ∈ K → δ ≤ ‖b z‖^2) →
    (∀ w ∈ Ω, Y w.1 ∉ K → F w = 0) →
    EqOn R' (fun w => physical w.1 (F w)) Ω →
    ∃ A : SpaceTime → SoundState →L[ℝ] SoundState, ContDiffOn ℝ ∞ A S ∧
      (∀ z ∈ S, Y z ∈ K → A =ᶠ[𝓝[S] z] physical) ∧ EqOn R' (fun w => A w.1 (F w)) Ω := by
  intro S Ω physical hb hSize hOff hEq
  let normSq (z : SpaceTime) := ‖b z‖^2
  have hs : ContDiffOn ℝ ∞ normSq S := (contDiff_norm_sq ℝ).comp_contDiffOn hb
  obtain ⟨f,hf,hfNear⟩ := exists_profile_smooth_inv (pow_pos hδ 2)
  let dual (z : SpaceTime) := f (normSq z) • toDual ℝ Space (b z)
  have hd : ContDiffOn ℝ ∞ dual S :=
    (hf.comp_contDiffOn hs).smul ((toDual ℝ Space).toContinuousLinearEquiv.contDiff.comp_contDiffOn hb)
  let V (z : SpaceTime) := (dual z).smulRight (b z)
  have hV : ContDiffOn ℝ ∞ V S := hd.smulRight hb
  let A (z : SpaceTime) := (inl ℝ Space ℝ).comp ((V z).comp (fst ℝ Space ℝ)) +
    (inr ℝ Space ℝ).comp (snd ℝ Space ℝ)
  have hA : ContDiffOn ℝ ∞ A S :=
    (contDiffOn_const.clm_comp (hV.clm_comp contDiffOn_const)).add contDiffOn_const
  have hagree (z : SpaceTime) (hz : z ∈ S) (hk : Y z ∈ K) : A =ᶠ[𝓝[S] z] physical := by
    have hbound : δ^2 ≤ (normSq z)^2 := pow_le_pow_left₀ hδ.le (hSize z hz hk) 2
    have hnear := (hs.continuousOn z hz).eventually (hfNear (normSq z) hbound)
    filter_upwards [hnear] with u hu
    have he : f (normSq u) = (normSq u)⁻¹ := hu
    apply ContinuousLinearMap.ext
    intro w
    change (((dual u) w.fst) • b u,(0:ℝ)) + (0,w.snd) = (phaseLongitudinal (b u) w.fst,w.snd)
    rw [Prod.mk_add_mk,add_zero,zero_add]
    change ((f (normSq u) * ⟪b u,w.fst⟫) • b u,w.snd) = (phaseLongitudinal (b u) w.fst,w.snd)
    rw [he,phaseLongitudinal_apply]
    congr 1
    rw [div_eq_mul_inv,mul_comm]
  refine ⟨A,hA,hagree,?_⟩
  intro w hw
  refine (hEq hw).trans ?_
  change physical w.1 (F w) = A w.1 (F w)
  by_cases h : Y w.1 ∈ K
  · rw [(hagree w.1 hw.1 h).eq_of_nhdsWithin hw.1]
  · rw [hOff w hw h,map_zero,map_zero]

end ChaplyginBlowup.Acoustic

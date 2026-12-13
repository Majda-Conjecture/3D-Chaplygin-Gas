import ChaplyginBlowup.SoundFinitePropagation
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! Spatial derivatives of smooth solutions remain continuous up to the
initial-time face. This supplies the local bounds for finite propagation. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Gluing

open Acoustic

set_option maxHeartbeats 1600000 in
theorem spatialSlice_fderiv_continuousOn {S : ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : SpaceTime → Y}
    (hU : ContDiffOn ℝ ∞ u (Ico 0 S ×ˢ (univ : Set Space))) :
    ContinuousOn (fun z : SpaceTime => fderiv ℝ (fun x => u (z.1,x)) z.2)
      (Ico 0 S ×ˢ (univ : Set Space)) := by
  let I := Ico (0:ℝ) S ×ˢ (univ : Set Space)
  have hI : UniqueDiffOn ℝ I := (uniqueDiffOn_Ico 0 S).prod uniqueDiffOn_univ
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have hD : ContinuousOn (fun z => (fderivWithin ℝ u I z).comp L) I :=
    (hU.fderivWithin hI (m := 0) (by simp)).continuousOn.clm_comp continuousOn_const
  apply hD.congr
  rintro ⟨t,x⟩ hz
  have ht : t ∈ Ico 0 S := hz.1
  have hu := ((hU.differentiableOn (by simp)) (t,x) hz).hasFDerivWithinAt
  have hs := hu.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
    (Filter.Eventually.of_forall fun _ => ⟨ht,trivial⟩)
  exact hs.fderiv

private theorem divergence_slice_continuousOn {S : ℝ} {u : SpaceTime → Space}
    (hU : ContDiffOn ℝ ∞ u (Ico 0 S ×ˢ (univ : Set Space))) :
    ContinuousOn (fun z : SpaceTime => divergence (fun x => u (z.1,x)) z.2)
      (Ico 0 S ×ˢ (univ : Set Space)) := by
  unfold divergence
  apply continuousOn_finsetSum
  intro i _
  exact (PiLp.continuous_apply _ _ i).comp_continuousOn
    ((spatialSlice_fderiv_continuousOn hU).clm_apply continuousOn_const)

set_option maxHeartbeats 2100000 in
theorem exists_soundCone_derivative_bound {S T R : ℝ} (hTS : T < S) (center : Space)
    {v w : ℝ → Space → Space} {c : ℝ → Space → ℝ}
    (hV : ContDiffOn ℝ ∞ (Function.uncurry v) (Ico 0 S ×ˢ (univ : Set Space)))
    (hW : ContDiffOn ℝ ∞ (Function.uncurry w) (Ico 0 S ×ˢ (univ : Set Space)))
    (hC : ContDiffOn ℝ ∞ (Function.uncurry c) (Ico 0 S ×ˢ (univ : Set Space))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center R,
      |divergence (v t) x| ≤ K ∧ |divergence (w t) x| ≤ K ∧
        ‖fderiv ℝ (w t) x‖ ≤ K ∧ ‖fderiv ℝ (c t) x‖ ≤ K := by
  let Q := Icc 0 T ×ˢ Metric.closedBall center R
  let B (z : SpaceTime) := |divergence (v z.1) z.2| + |divergence (w z.1) z.2| +
    ‖fderiv ℝ (w z.1) z.2‖ + ‖fderiv ℝ (c z.1) z.2‖
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall center R)
  have hSub : Q ⊆ Ico 0 S ×ˢ (univ : Set Space) :=
    prod_mono (fun t ht => ⟨ht.1,ht.2.trans_lt hTS⟩) (subset_univ _)
  have hB : ContinuousOn B Q := by
    apply ContinuousOn.mono _ hSub
    exact (((divergence_slice_continuousOn hV).abs.add (divergence_slice_continuousOn hW).abs).add
      (spatialSlice_fderiv_continuousOn hW).norm).add (spatialSlice_fderiv_continuousOn hC).norm
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn hB
  refine ⟨max M 0,le_max_right _ _,fun t ht x hx => ?_⟩
  have hm := hM (t,x) ⟨Ioo_subset_Icc_self ht,hx⟩
  rw [Real.norm_eq_abs] at hm
  have h := (le_abs_self (B (t,x))).trans (hm.trans (le_max_left M 0))
  change |divergence (v t) x| + |divergence (w t) x| +
    ‖fderiv ℝ (w t) x‖ + ‖fderiv ℝ (c t) x‖ ≤ max M 0 at h
  have h₁ := abs_nonneg (divergence (v t) x)
  have h₂ := abs_nonneg (divergence (w t) x)
  have h₃ := norm_nonneg (fderiv ℝ (w t) x)
  have h₄ := norm_nonneg (fderiv ℝ (c t) x)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Finite propagation for two smooth solutions of the original Euler
system, using the reference solution's actual sound speed. -/
theorem solutions_eq_at_of_initial_ball {S T R speed : ℝ}
    (hT : 0 < T) (hTS : T < S) (hspeed : 0 ≤ speed) (hR : speed*T < R)
    (center : Space) {u w : Flow} (hu : SolvesOn u S) (hw : SolvesOn w S)
    (hSpeed : ∀ t ∈ Ioo 0 T, ∀ x, ‖u.v t x‖ + (u.ρ t x)⁻¹ ≤ speed)
    (hInit : ∀ x ∈ Metric.ball center R, u.v 0 x = w.v 0 x ∧ u.ρ 0 x = w.ρ 0 x) :
    u.v T center = w.v T center ∧ u.ρ T center = w.ρ T center := by
  let c (t : ℝ) (x : Space) := (u.ρ t x)⁻¹
  let a (t : ℝ) (x : Space) := (w.ρ t x)⁻¹
  have hc : ContDiffOn ℝ ∞ (Function.uncurry c) (Ico 0 S ×ˢ (univ : Set Space)) :=
    hu.smoothRho.inv (fun z hz => (hu.positiveRho z.1 hz.1 z.2).ne')
  have ha : ContDiffOn ℝ ∞ (Function.uncurry a) (Ico 0 S ×ˢ (univ : Set Space)) :=
    hw.smoothRho.inv (fun z hz => (hw.positiveRho z.1 hz.1 z.2).ne')
  obtain ⟨K,hK,hBound⟩ :=
    exists_soundCone_derivative_bound hTS (R := R) center hu.smoothV hw.smoothV hc
  have hSpeed' (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : ‖u.v t x‖+|c t x| ≤ speed := by
    have hp : 0 < c t x := inv_pos.mpr (hu.positiveRho t ⟨ht.1.le,ht.2.trans hTS⟩ x)
    rw [abs_of_pos hp]
    exact hSpeed t ht x
  have hEq := soundSolutions_eq_at_of_initial_ball hT hTS hspeed hR hK center hu.smoothV hw.smoothV hc ha
    ((solves_iff_sound_equations hu.positiveTime hu.smoothV hu.smoothRho hu.positiveRho).1 hu)
    ((solves_iff_sound_equations hw.positiveTime hw.smoothV hw.smoothRho hw.positiveRho).1 hw)
    hSpeed' hBound
    (fun x hx => ⟨(hInit x hx).1,congrArg Inv.inv (hInit x hx).2⟩)
  refine ⟨hEq.1,?_⟩
  exact inv_injective hEq.2

end ChaplyginBlowup.Gluing

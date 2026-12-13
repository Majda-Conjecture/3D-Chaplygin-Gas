import ChaplyginBlowup.CompactTimeIntegral
import ChaplyginBlowup.ShrinkingBallCutoff
import ChaplyginBlowup.SoundDifferenceEnergy

/-! The cone energy argument with a smooth shrinking spatial cutoff. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff Topology

namespace ChaplyginBlowup.Gluing

open Acoustic

private theorem compact_spatial_divergence {F : Space → Space} (hF : ContDiff ℝ 1 F)
    (hK : HasCompactSupport F) :
    Integrable (divergence F) volume ∧ (∫ x, divergence F x) = 0 := by
  have h₀ (i : Fin 3) : Integrable (fun x => F x i) volume :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp hF.continuous).integrable_of_hasCompactSupport
      (hK.comp_left (g := fun z : Space => z i) rfl)
  have h₁ (i : Fin 3) : Integrable (fun x => fderiv ℝ F x (axis i) i) volume :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
      ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hK.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] Space => L (axis i) i) rfl)
  exact ⟨integrable_finsetSum _ (fun i _ => h₁ i),integral_divergence_zero F (hF.differentiable (by simp)) h₀ h₁⟩

private theorem weightedEnergy_zero_of_growth {T C : ℝ} (hT : 0 < T)
    {F F' : ℝ → ℝ} (hC : ContinuousOn F (Icc 0 T))
    (hD : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t)
    (hGrowth : ∀ t ∈ Ioo 0 T, F' t ≤ C * F t)
    (hNonneg : 0 ≤ F T) (hZero : F 0 = 0) : F T = 0 := by
  let e (t : ℝ) := Real.exp (-C*t)
  let G (t : ℝ) := e t * F t
  have he (t : ℝ) : HasDerivAt e (e t * -C) t := by
    simpa only [e,id_eq,mul_one] using ((hasDerivAt_id t).const_mul (-C)).exp
  have hG (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt G (e t * (F' t - C * F t)) t := by
    exact ((he t).mul (hD t ht)).congr_deriv (by ring)
  have hAnti : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hC
    · rw [interior_Icc]
      exact fun t ht => (hG t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hG t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hGrowth t ht))
  have h := hAnti ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT.le
  change e T * F T ≤ e 0 * F 0 at h
  rw [hZero,mul_zero] at h
  have hLe : F T ≤ 0 :=
    (mul_le_mul_iff_right₀ (Real.exp_pos (-C*T))).mp (by simpa only [mul_zero] using h)
  exact le_antisymm hLe hNonneg

set_option maxHeartbeats 4300000 in
/-- A genuine differential energy balance with bounded flux vanishes at the
cone tip if it has zero initial energy in the base ball. -/
theorem energy_zero_at_cone_tip_of_local_work {T R speed C : ℝ} (hT : 0 < T) (hspeed : 0 ≤ speed)
    (hR : speed*T < R) (center : Space) {E work : SpaceTime → ℝ} {F : SpaceTime → Space}
    (hEc : ContinuousOn E (Icc 0 T ×ˢ (univ : Set Space)))
    (hE : ContDiffOn ℝ 1 E (Ioo 0 T ×ˢ (univ : Set Space)))
    (hF : ContDiffOn ℝ 1 F (Ioo 0 T ×ˢ (univ : Set Space)))
    (hNonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ E (t,x))
    (hFlux : ∀ t ∈ Ioo 0 T, ∀ x, ‖F (t,x)‖ ≤ speed * E (t,x))
    (hWork : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center (R-speed*t), work (t,x) ≤ C * E (t,x))
    (hBalance : ∀ t ∈ Ioo 0 T, ∀ x, timePartial E (t,x) =
      work (t,x) - divergence (fun y => F (t,y)) x)
    (hStart : ∀ x ∈ Metric.ball center R, E (0,x) = 0) :
    E (T,center) = 0 := by
  let χ := shrinkingBallCutoff R speed center
  let K := Metric.closedBall center R
  let U (z : SpaceTime) := χ z.1 z.2 * E z
  let g (t : ℝ) := ∫ x, U (t,x)
  let g' (t : ℝ) := ∫ x, timePartial U (t,x)
  have hK : IsCompact K := isCompact_closedBall center R
  have hχ := shrinkingBallCutoff_smooth R speed center
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < R-speed*t :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2 hspeed).trans_lt hR)
  have hχ₀ (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : χ t x = 0 := by
    apply le_antisymm _ (expNegInvGlue.nonneg _)
    apply le_of_not_gt
    intro h
    have hBall := (shrinkingBallCutoff_pos_iff (hr t ht).le).1 h
    apply hx
    apply Metric.ball_subset_closedBall
    apply Metric.ball_subset_ball _ hBall
    linarith [mul_nonneg hspeed ht.1]
  have hUc : ContinuousOn U (Icc 0 T ×ˢ (univ : Set Space)) := hχ.continuous.continuousOn.mul hEc
  have hUSupport (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : U (t,x) = 0 := by
    change χ t x * E (t,x) = 0
    rw [hχ₀ t ht x hx,zero_mul]
  have hUC : ContDiffOn ℝ 1 U (Ioo 0 T ×ˢ (univ : Set Space)) :=
    ((hχ.of_le (by simp)).contDiffOn).mul hE
  have hOpen : IsOpen (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hUd : ContinuousOn (timePartial U) (Ioo 0 T ×ˢ (univ : Set Space)) :=
    (hUC.fderiv_of_isOpen hOpen (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const
  have hDU (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      HasDerivAt (fun s => U (s,x)) (timePartial U (t,x)) t :=
    slice_derivative ((hUC.contDiffAt (hOpen.mem_nhds ⟨ht,trivial⟩)).differentiableAt (by simp))
  have hDer (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Integrable (fun x => timePartial U (t,x)) volume ∧ HasDerivAt g (g' t) t :=
    differentiate_compact_integral_on isOpen_Ioo hUC.continuousOn hUd hDU hK
      (fun t ht => hUSupport t (Ioo_subset_Icc_self ht)) ht
  have hSlice (t : ℝ) (ht : t ∈ Icc 0 T) : Continuous (fun x => U (t,x)) :=
    continuousOn_univ.mp (hUc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,trivial⟩))
  have hInt (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun x => U (t,x)) := by
    apply (hSlice t ht).integrable_of_hasCompactSupport
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    exact fun x hx => not_not.mp (fun h => hx (hUSupport t ht x h))
  have hRate (t : ℝ) (ht : t ∈ Ioo 0 T) : g' t ≤ C * g t := by
    let J (x : Space) := χ t x • F (t,x)
    have ht' := Ioo_subset_Icc_self ht
    have hχs : ContDiff ℝ 1 (χ t) := (hχ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hFs : ContDiff ℝ 1 (fun x => F (t,x)) :=
      hF.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
    have hJC : HasCompactSupport J := by
      apply hK.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra h
      exact hx (by simp [J,hχ₀ t ht' x h])
    obtain ⟨hJI,hJZ⟩ := compact_spatial_divergence (hχs.smul hFs) hJC
    have hBound (x : Space) : timePartial U (t,x) + divergence J x ≤ C * U (t,x) := by
      have hEd : HasDerivAt (fun s => E (s,x)) (timePartial E (t,x)) t :=
        slice_derivative ((hE.contDiffAt (hOpen.mem_nhds ⟨ht,trivial⟩)).differentiableAt (by simp))
      have hχt := shrinkingBallCutoff_hasDerivAt R speed center t x
      have h₁ := (hDU t ht x).unique (hχt.mul hEd)
      change timePartial U (t,x) = _ at h₁
      rw [h₁,divergence_scalar_velocity (hχs.differentiable (by simp) x)
        (hFs.differentiable (by simp) x),hBalance t ht x,← hχt.deriv]
      have hBoundary := shrinkingBallCutoff_boundary_nonpos (center := center) (x := x)
        (hr t ht').le (hFlux t ht x)
      have hMul : χ t x * work (t,x) ≤ C * U (t,x) := by
        by_cases hp : 0 < χ t x
        · have hx : x ∈ Metric.closedBall center (R-speed*t) :=
            Metric.ball_subset_closedBall ((shrinkingBallCutoff_pos_iff (hr t ht').le).mp hp)
          change χ t x * work (t,x) ≤ C * (χ t x * E (t,x))
          rw [mul_left_comm C]
          exact mul_le_mul_of_nonneg_left (hWork t ht x hx) hp.le
        · have hh : χ t x = 0 := le_antisymm (le_of_not_gt hp) (expNegInvGlue.nonneg _)
          simp [U,hh]
      change _ ≤ C * U (t,x)
      linarith only [hBoundary,hMul]
    change Integrable (divergence J) volume at hJI
    change (∫ x, divergence J x) = 0 at hJZ
    have hI : (∫ x, timePartial U (t,x) + divergence J x) ≤ ∫ x, C * U (t,x) :=
      integral_mono ((hDer t ht).1.add hJI) ((hInt t ht').const_mul C) hBound
    rw [integral_add (hDer t ht).1 hJI,hJZ,add_zero,integral_const_mul] at hI
    exact hI
  have hNonnegU (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : 0 ≤ U (t,x) :=
    mul_nonneg (expNegInvGlue.nonneg _) (hNonneg t ht x)
  have hZero : g 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ Metric.ball center R
    · simp [U,hStart x hx]
    · have hz : χ 0 x = 0 := by
        apply le_antisymm _ (expNegInvGlue.nonneg _)
        apply le_of_not_gt
        intro h
        have hI := (shrinkingBallCutoff_pos_iff (hr 0 ⟨le_rfl,hT.le⟩).le).1 h
        exact hx (by simpa only [mul_zero,sub_zero] using hI)
      simp [U,hz]
  have hTmem : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have hAtT : g T = 0 :=
    weightedEnergy_zero_of_growth hT (compact_timeIntegral_continuousOn isCompact_Icc hK hUc hUSupport)
      (fun t ht => (hDer t ht).2) hRate (integral_nonneg (hNonnegU T hTmem)) hZero
  have hAE := (integral_eq_zero_iff_of_nonneg (hNonnegU T hTmem) (hInt T hTmem)).1 hAtT
  have hWeighted : U (T,center) = 0 := by
    have hEq := Measure.eqOn_open_of_ae_eq (U := univ) (g := (0 : Space → ℝ))
      (by rwa [Measure.restrict_univ]) isOpen_univ (hSlice T hTmem).continuousOn
      continuous_zero.continuousOn
    exact hEq (mem_univ center)
  have hχPos : 0 < χ T center :=
    (shrinkingBallCutoff_pos_iff (hr T hTmem).le).2 (Metric.mem_ball_self (hr T hTmem))
  exact (mul_eq_zero.mp hWeighted).resolve_left hχPos.ne'

theorem energy_zero_at_cone_tip {T R speed C : ℝ} (hT : 0 < T) (hspeed : 0 ≤ speed)
    (hR : speed*T < R) (center : Space) {E work : SpaceTime → ℝ} {F : SpaceTime → Space}
    (hEc : ContinuousOn E (Icc 0 T ×ˢ (univ : Set Space)))
    (hE : ContDiffOn ℝ 1 E (Ioo 0 T ×ˢ (univ : Set Space)))
    (hF : ContDiffOn ℝ 1 F (Ioo 0 T ×ˢ (univ : Set Space)))
    (hNonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ E (t,x))
    (hFlux : ∀ t ∈ Ioo 0 T, ∀ x, ‖F (t,x)‖ ≤ speed * E (t,x))
    (hWork : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center R, work (t,x) ≤ C * E (t,x))
    (hBalance : ∀ t ∈ Ioo 0 T, ∀ x, timePartial E (t,x) =
      work (t,x) - divergence (fun y => F (t,y)) x)
    (hStart : ∀ x ∈ Metric.ball center R, E (0,x) = 0) :
    E (T,center) = 0 :=
  energy_zero_at_cone_tip_of_local_work hT hspeed hR center hEc hE hF hNonneg hFlux
    (fun t ht x hx => hWork t ht x (Metric.closedBall_subset_closedBall
      (sub_le_self _ (mul_nonneg hspeed ht.1.le)) hx)) hBalance hStart

end ChaplyginBlowup.Gluing

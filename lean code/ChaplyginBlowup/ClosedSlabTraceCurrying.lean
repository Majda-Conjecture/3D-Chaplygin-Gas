import ChaplyginBlowup.TimeTraceBilinearApplication
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! Joint closed-slab regularity gives smooth label dependence in the
continuous time-trace norm. The derivative is taken in the label variables
and keeps the original trace, including the two endpoints. -/

noncomputable section

open Set Filter ContinuousLinearMap Asymptotics
open scoped Topology ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
private theorem closedTrace_hasFDerivAt {T : ℝ} {O : Set D} (hO : IsOpen O)
    (F : D → Trace T E) (G : D → Trace T (D →L[ℝ] E)) (hG : ContinuousOn G O)
    (hSlice : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, HasFDerivAt (fun y => F y t) (G x t) x)
    {x : D} (hx : x ∈ O) :
    HasFDerivAt F ((traceClmApply T (G x)).comp (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T))) x := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply IsLittleO.of_bound
  intro ε hε
  have hSub : ContinuousAt (fun y : D => G y-G x) x :=
    ((hG x hx).continuousAt (hO.mem_nhds hx)).sub continuousAt_const
  have hNormCL : Continuous (fun a : Trace T (D →L[ℝ] E) => ‖a‖) :=
    @continuous_norm (Trace T (D →L[ℝ] E)) _
  have hNorm : ContinuousAt (fun y : D => ‖G y-G x‖) x := hNormCL.continuousAt.comp hSub
  have hNear : ∀ᶠ y in 𝓝 x, ‖G y-G x‖ < ε := by
    have hz : ‖G x-G x‖ = 0 := by
      rw [sub_self]
      exact @norm_zero (Trace T (D →L[ℝ] E)) _
    have hTarget : ∀ᶠ u : ℝ in 𝓝 ‖G x-G x‖, u < ε := by
      rw [hz]
      exact Iio_mem_nhds hε
    exact hNorm.tendsto.eventually hTarget
  have hWithin : ∀ᶠ y in 𝓝 x, y ∈ O := hO.mem_nhds hx
  have hn : ∀ᶠ y in 𝓝 x, y ∈ O ∧ ‖G y - G x‖ < ε :=
    hWithin.and hNear
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hn
  filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with y hy
  let S := Metric.closedBall x (δ/2)
  have hxS : x ∈ S := Metric.mem_closedBall_self (half_pos hδ).le
  have hyS : y ∈ S := Metric.ball_subset_closedBall hy
  have hS : S ⊆ Metric.ball x δ := Metric.closedBall_subset_ball (half_lt_self hδ)
  change ‖F y - F x - ((traceClmApply T (G x)).comp (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T))) (y-x)‖ ≤ _
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  change ‖F y t - F x t - G x t (y-x)‖ ≤ ε * ‖y-x‖
  have hRate (z : D) (hz : z ∈ S) : HasFDerivWithinAt (fun a => F a t) (G z t) S z :=
    (hSlice z (hBall z (hS hz)).1 t).hasFDerivWithinAt
  have hBound (z : D) (hz : z ∈ S) : ‖G z t - G x t‖ ≤ ε :=
    ((G z-G x).norm_coe_le_norm t).trans (hBall z (hS hz)).2.le
  exact (convex_closedBall x (δ/2)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hRate hBound hxS hyS

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
private theorem closedTrace_continuousOn {T : ℝ} {O : Set D} (F : ℝ × D → E)
    (hF : ContinuousOn F (Icc (0:ℝ) T ×ˢ O)) :
    ContinuousOn (fun x => ContinuousMap.mkD (fun t : Icc (0:ℝ) T => F (t,x)) (0 : Trace T E)) O := by
  apply ContinuousMap.continuousOn_mkD_restrict_of_uncurry (fun x t => F (t,x))
  exact hF.comp continuous_swap.continuousOn (fun _ hz => ⟨hz.2,hz.1⟩)

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
private theorem closedTrace_apply_of_continuousOn {T : ℝ} {O : Set D} (F : ℝ × D → E)
    (hF : ContinuousOn F (Icc (0:ℝ) T ×ˢ O)) {x : D} (hx : x ∈ O) (t : Icc (0:ℝ) T) :
    ContinuousMap.mkD (fun s : Icc (0:ℝ) T => F (s,x)) (0 : Trace T E) t = F (t,x) := by
  have hSlice : Continuous (fun s : Icc (0:ℝ) T => F (s,x)) := hF.comp_continuous
    (continuous_subtype_val.prodMk continuous_const) (fun s => ⟨s.property,hx⟩)
  rw [ContinuousMap.mkD_of_continuous hSlice]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
theorem closedTrace_contDiffOn_of_joint {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    (n : ℕ) (F : ℝ × D → E) (hF : ContDiffOn ℝ n F (Icc (0:ℝ) T ×ˢ O)) :
    ContDiffOn ℝ n (fun x => ContinuousMap.mkD (fun t : Icc (0:ℝ) T => F (t,x)) (0 : Trace T E)) O := by
  induction n generalizing E with
  | zero => exact contDiffOn_zero.mpr (closedTrace_continuousOn F hF.continuousOn)
  | succ n ih =>
    let I := Icc (0:ℝ) T
    let S := I ×ˢ O
    let J : D →L[ℝ] ℝ × D := ContinuousLinearMap.inr ℝ ℝ D
    let G (p : ℝ × D) := (fderivWithin ℝ F S p).comp J
    let traceF (x : D) := ContinuousMap.mkD (fun t : I => F (t,x)) (0 : Trace T E)
    let traceG (x : D) := ContinuousMap.mkD (fun t : I => G (t,x)) (0 : Trace T (D →L[ℝ] E))
    have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod hO.uniqueDiffOn
    have hG : ContDiffOn ℝ n G S :=
      (hF.fderivWithin hS (by exact_mod_cast (le_refl (n+1)))).clm_comp contDiffOn_const
    have hTraceG : ContDiffOn ℝ n traceG O := ih G hG
    let lift : Trace T (D →L[ℝ] E) →L[ℝ] D →L[ℝ] Trace T E :=
      ((compL ℝ D (Trace T D) (Trace T E)).flip (ContinuousLinearMap.const ℝ I)).comp (traceClmApply T)
    have hSlice (x : D) (hx : x ∈ O) (t : I) : HasFDerivAt (fun y => traceF y t) (traceG x t) x := by
      have hAt := ((hF.differentiableOn (by simp) (t,x) ⟨t.property,hx⟩).hasFDerivWithinAt.comp x
        ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (t:ℝ) x).hasFDerivWithinAt (s := O))
        (fun y hy => ⟨t.property,hy⟩))
      rw [closedTrace_apply_of_continuousOn G hG.continuousOn hx t]
      have hAlong : HasFDerivWithinAt (fun y => F (t,y)) (G (t,x)) O x := hAt
      exact (hAlong.congr' (fun y hy => closedTrace_apply_of_continuousOn F hF.continuousOn hy t)
        hx).hasFDerivAt (hO.mem_nhds hx)
    have hRate (x : D) (hx : x ∈ O) : HasFDerivAt traceF (lift (traceG x)) x :=
      closedTrace_hasFDerivAt hO traceF traceG hTraceG.continuousOn hSlice hx
    change ContDiffOn ℝ ((n:ℕ∞ω)+1) traceF O
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hO).mpr
    refine ⟨fun x hx => (hRate x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hlift := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n:ℕ∞ω))
      (E := Trace T (D →L[ℝ] E)) (F := D →L[ℝ] Trace T E) lift
    have hLift : ContDiffOn ℝ n (fun x => lift (traceG x)) O := hlift.comp_contDiffOn hTraceG
    exact hLift.congr (fun x hx => (hRate x hx).fderiv)

theorem exists_smooth_closedTrace_of_joint {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    (F : ℝ × D → E) (hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ O)) :
    ∃ f : D → Trace T E, ContDiffOn ℝ ∞ f O ∧ ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, f x t = F (t,x) := by
  refine ⟨fun x => ContinuousMap.mkD (fun t : Icc (0:ℝ) T => F (t,x)) 0,contDiffOn_infty.mpr ?_,?_⟩
  · intro n
    exact closedTrace_contDiffOn_of_joint hT hO n F (hF.of_le (WithTop.coe_le_coe.mpr le_top))
  · exact fun _ hx t => closedTrace_apply_of_continuousOn F hF.continuousOn hx t

set_option backward.isDefEq.respectTransparency false in
/-- Spatial differentiation in the sup norm of the same closed time trace.
The rate and its spatial derivative need only be continuous in time. -/
theorem exists_closedTrace_with_spatialFDeriv {T : ℝ} {O : Set D} (hO : IsOpen O)
    (F : ℝ × D → E) (G : ℝ × D → D →L[ℝ] E)
    (hF : ContinuousOn F (Icc (0:ℝ) T ×ˢ O)) (hG : ContinuousOn G (Icc (0:ℝ) T ×ˢ O))
    (hSlice : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, HasFDerivAt (fun y => F (t,y)) (G (t,x)) x) :
    ∃ (f : D → Trace T E) (g : D → Trace T (D →L[ℝ] E)),
      ContinuousOn f O ∧ ContinuousOn g O ∧
      (∀ x ∈ O, ∀ t : Icc (0:ℝ) T, f x t = F (t,x) ∧ g x t = G (t,x)) ∧
      ∀ x ∈ O, HasFDerivAt f ((traceClmApply T (g x)).comp (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T))) x := by
  let f (x : D) := ContinuousMap.mkD (fun t : Icc (0:ℝ) T => F (t,x)) (0 : Trace T E)
  let g (x : D) := ContinuousMap.mkD (fun t : Icc (0:ℝ) T => G (t,x)) (0 : Trace T (D →L[ℝ] E))
  have hf : ContinuousOn f O := closedTrace_continuousOn F hF
  have hg : ContinuousOn g O := closedTrace_continuousOn G hG
  have hfRead (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) : f x t = F (t,x) :=
    closedTrace_apply_of_continuousOn F hF hx t
  have hgRead (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) : g x t = G (t,x) :=
    closedTrace_apply_of_continuousOn G hG hx t
  refine ⟨f,g,hf,hg,fun x hx t => ⟨hfRead x hx t,hgRead x hx t⟩, ?_⟩
  apply closedTrace_hasFDerivAt hO f g hg
  intro x hx t
  rw [hgRead x hx t]
  exact ((hSlice x hx t).hasFDerivWithinAt (s := O)).congr' (fun y hy => hfRead y hy t) hx
    |>.hasFDerivAt (hO.mem_nhds hx)

end ChaplyginBlowup.TimeSobolev

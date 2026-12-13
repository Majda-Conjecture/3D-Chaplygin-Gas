import ChaplyginBlowup.TimeSobolevCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The actual Hilbert energy of an H¹ time trajectory on any time prefix. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 2300000 in
theorem trace_norm_sq_sub_eq_integral {T : ℝ} (hT : 0 < T) (u : H1 (E := H) T)
    (t : Icc (0 : ℝ) T) :
    (‖trace hT u t‖ ^ 2 - ‖trace hT u (leftEndpoint hT.le)‖ ^ 2) / 2 =
      ∫ s in 0..(t : ℝ), ⟪(u : Graph T H).fst s,(u : Graph T H).snd s⟫ := by
  let S := Ioc (0 : ℝ) (t : ℝ)
  let ν := (timeMeasure T).restrict S
  have hν : ν = (volume : Measure ℝ).restrict S :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl t.property.2)
  let R := LpToLpRestrictCLM ℝ H ℝ (timeMeasure T) 2 S
  have hI (w : H1 (E := H) T) :
      (∫ s in 0..(t : ℝ), ⟪(w : Graph T H).fst s,(w : Graph T H).snd s⟫) =
        ⟪R (w : Graph T H).fst,R (w : Graph T H).snd⟫ := by
    rw [intervalIntegral.integral_of_le t.property.1,L2.inner_def,← hν]
    apply integral_congr_ae
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S (w : Graph T H).fst,
      LpToLpRestrictCLM_coeFn ℝ S (w : Graph T H).snd] with s ha hb
    change (R (w : Graph T H).fst) s = _ at ha
    change (R (w : Graph T H).snd) s = _ at hb
    rw [ha,hb]
  have hTrace (s : Icc (0 : ℝ) T) : Continuous (fun w : H1 (E := H) T => trace hT w s) :=
    (ContinuousMap.evalCLM ℝ s).continuous.comp (trace hT).continuous
  have hL : Continuous (fun w : H1 (E := H) T =>
      (‖trace hT w t‖ ^ 2 - ‖trace hT w (leftEndpoint hT.le)‖ ^ 2) / 2) :=
    (((hTrace t).norm.pow 2).sub ((hTrace (leftEndpoint hT.le)).norm.pow 2)).div_const 2
  have hfst := (WithLp.continuous_fst 2 (TimeL2 T H) (TimeL2 T H)).comp
    (continuous_subtype_val : Continuous ((↑) : H1 (E := H) T → Graph T H))
  have hsnd := (WithLp.continuous_snd 2 (TimeL2 T H) (TimeL2 T H)).comp
    (continuous_subtype_val : Continuous ((↑) : H1 (E := H) T → Graph T H))
  rw [hI]
  refine (denseRange_smoothInH1 T).induction_on u (isClosed_eq hL
    ((R.continuous.comp hfst).inner (R.continuous.comp hsnd))) ?_
  intro f
  rw [← hI,trace_smooth hT,smoothTrace_apply,smoothTrace_apply]
  have hRep :
      (fun s => ⟪(smoothGraph T f).fst s,(smoothGraph T f).snd s⟫) =ᵐ[volume.restrict S]
        fun s => ⟪(f : ℝ → H) s,deriv (f : ℝ → H) s⟫ := by
    rw [← hν]
    filter_upwards [ae_mono Measure.restrict_le_self (smoothGraph_fst_ae T f),
      ae_mono Measure.restrict_le_self (smoothGraph_snd_ae T f)] with s hs hd
    rw [hs,hd]
  have hF : ∀ s, HasDerivAt (fun r => ‖(f : ℝ → H) r‖^2 / 2)
      ⟪(f : ℝ → H) s,deriv (f : ℝ → H) s⟫ s := by
    intro s
    have hd := (smoothPaths_differentiable f s).hasDerivAt.norm_sq.div_const 2
    have hCancel : (2 * ⟪(f : ℝ → H) s,deriv (f : ℝ → H) s⟫) / 2 =
        ⟪(f : ℝ → H) s,deriv (f : ℝ → H) s⟫ := by ring
    exact hCancel ▸ hd
  have hC : Continuous (fun s => ⟪(f : ℝ → H) s,deriv (f : ℝ → H) s⟫) :=
    (smoothPaths_contDiff f).continuous.inner (smoothPaths_contDiff_one f).continuous_deriv_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
    (hC.intervalIntegrable 0 (t : ℝ))
  have hConv :
      (∫ s in 0..(t : ℝ), ⟪(smoothGraph T f).fst s,(smoothGraph T f).snd s⟫) =
        ∫ s in 0..(t : ℝ), ⟪(f : ℝ → H) s,deriv (f : ℝ → H) s⟫ := by
    rw [intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1]
    exact integral_congr_ae hRep
  change (‖(f : ℝ → H) t‖^2 - ‖(f : ℝ → H) 0‖^2) / 2 = _
  rw [show (smoothInH1 T f : Graph T H) = smoothGraph T f from rfl,hConv,hFTC]
  ring

end ChaplyginBlowup.TimeSobolev

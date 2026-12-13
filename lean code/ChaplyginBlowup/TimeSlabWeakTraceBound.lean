import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Pass a uniform slice energy bound to a continuous representative of a
weak time L² limit. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 4100000 in
theorem trace_norm_le_of_weakTimeL2_bound {ι : Type*} {l : Filter ι} [l.NeBot] {T : ℝ}
    (hT : 0 < T) (Y : Trace T H) (U : ι → TimeL2 T H) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i, ∀ᵐ t ∂timeMeasure T, ‖U i t‖ ≤ C)
    (hU : ∀ d : TimeL2 T H, Tendsto (fun i => ⟪U i,d⟫) l (𝓝 ⟪traceToLp hT.le Y,d⟫))
    (t : Icc (0:ℝ) T) : ‖Y t‖ ≤ C := by
  let μ := timeMeasure T
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure,Real.volume_Ioc]⟩
  let X := traceToLp hT.le Y
  have hPairInt (u : TimeL2 T H) (d : H) : Integrable (fun s => ⟪u s,d⟫) μ :=
    ((Lp.memLp u).integrable (by norm_num)).inner_const d
  have hPairAE (d : H) : ∀ᵐ s ∂μ, ⟪X s,d⟫ ≤ C*‖d‖ := by
    apply ae_le_of_forall_setIntegral_le (hPairInt X d) (integrable_const (C*‖d‖))
    intro E hE hE'
    let v : TimeL2 T H := indicatorConstLp 2 hE hE'.ne d
    have hPair (u : TimeL2 T H) : ⟪u,v⟫ = ∫ s in E, ⟪u s,d⟫ ∂μ := by
      simpa only [v,real_inner_comm] using L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ u hE d hE'.ne
    rw [← hPair X]
    apply le_of_tendsto (hU v)
    apply Eventually.of_forall
    intro i
    rw [hPair]
    apply integral_mono_ae (hPairInt (U i) d).integrableOn (integrable_const (C*‖d‖))
    filter_upwards [ae_mono Measure.restrict_le_self (hB i)] with s hs
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  let d := Y t
  let f (s : ℝ) := max (⟪traceExtension hT.le Y s,d⟫ - C*‖d‖) 0
  have hfc : Continuous (fun s : ℝ => ⟪traceExtension hT.le Y s,d⟫) :=
    (Y.continuous.comp continuous_projIcc).inner continuous_const
  have hF : Continuous f := (hfc.sub continuous_const).max continuous_const
  have hAe : f =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hPairAE d,traceToLp_ae hT.le Y] with s hs hXS
    change X s = traceExtension hT.le Y s at hXS
    rw [hXS] at hs
    exact max_eq_right (sub_nonpos.mpr hs)
  have hOpen : EqOn f (fun _ => 0) (Ioo 0 T) := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hAe) isOpen_Ioo hF.continuousOn continuousOn_const
  have hCl : Icc (0:ℝ) T ⊆ closure (Ioo 0 T) := by rw [closure_Ioo (ne_of_lt hT)]
  have hAt := hOpen.of_subset_closure hF.continuousOn continuousOn_const Ioo_subset_Icc_self hCl t.property
  have hSquare : ‖Y t‖^2 ≤ C*‖Y t‖ := by
    have hd : ⟪Y t,Y t⟫ - C*‖Y t‖ ≤ 0 := (le_max_left _ _).trans (by
      simpa only [f,d,traceExtension,projIcc_of_mem hT.le t.property] using hAt.le)
    rw [real_inner_self_eq_norm_sq] at hd
    exact sub_nonpos.mp hd
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (hC.trans_lt h)]

end ChaplyginBlowup.TimeSobolev

import ChaplyginBlowup.ProductL2Slices
import ChaplyginBlowup.AcousticSources
import ChaplyginBlowup.TimeSobolevSpace
import ChaplyginBlowup.AcousticKineticNorm
import ChaplyginBlowup.MomentumTime
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Square-integrable physical forcing is ordinary forcing on a finite
time slab. This is used once before absorbing the local-energy feedback. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 2600000 in
theorem ordinaryNorm_le_spacetimeL2 {T : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    {f : SpaceTime → K}
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space))) :
    ordinaryNorm (timeMeasure T) f ≤
      eLpNorm f 2 ((timeMeasure T).prod volume) * ((timeMeasure T) univ)^((2:ℝ)⁻¹) := by
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  let F := hf.toLp f
  let e := productL2Slices (E := K) (μ := τ) (ν := (volume : Measure Space))
  let G := e F
  have hF : (F : SpaceTime → K) =ᵐ[μ] f := hf.coeFn_toLp
  have hEq : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G t x = f (t,x) := by
    filter_upwards [productL2Slices_ae F,Measure.ae_ae_eq_curry_of_prod hF] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx hy
    exact hx.trans hy
  have hOrd : ordinaryNorm τ f = eLpNorm (G : ℝ → Lp K 2 (volume : Measure Space)) 1 τ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    apply lintegral_congr_ae
    filter_upwards [hEq] with t ht
    rw [Lp.enorm_def, eLpNorm_congr_ae ht]
  have hL2 : eLpNorm (G : ℝ → Lp K 2 (volume : Measure Space)) 2 τ = eLpNorm f 2 μ := by
    rw [← Lp.enorm_def,e.enorm_map,Lp.enorm_toLp hf]
  rw [hOrd]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) (μ := τ) (Lp.aestronglyMeasurable G)
  rw [hL2] at h
  simpa only [ENNReal.toReal_one,ENNReal.toReal_ofNat,one_div,
    show (1:ℝ)⁻¹-(2:ℝ)⁻¹ = (2:ℝ)⁻¹ by norm_num] using h

theorem Variables.ordinaryNorm_finite_of_kineticPair_memLp {T : ℝ} {F : Variables ℝ}
    (hF : MemLp F.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space))) :
    ordinaryNorm (timeMeasure T) F.kinetic ≠ ⊤ := by
  have he : ordinaryNorm (timeMeasure T) F.kinetic = ordinaryNorm (timeMeasure T) F.kineticPair :=
    lintegral_congr fun t => (F.kineticPair_l2 volume t).symm
  have ht : (timeMeasure T) univ < ⊤ := by simp [timeMeasure,Real.volume_Ioc]
  rw [he]
  exact ((ordinaryNorm_le_spacetimeL2 hF).trans_lt
    (ENNReal.mul_lt_top hF.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht.ne))).ne

end ChaplyginBlowup.Acoustic

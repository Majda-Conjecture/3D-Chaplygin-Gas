import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import ChaplyginBlowup.LagrangianMassTransport
import ChaplyginBlowup.TimeSobolevSpace

/-! The canonical spatial supremum of the actual mass residual, with its
same time integral in the ordinary and weighted inverse. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem spatial_lpNorm_top_eq_supNorm (g : Space →ᵇ ℝ) :
    lpNorm (g : Space → ℝ) ⊤ (volume : Measure Space) = ‖g‖ := by
  have hb : ∀ᵐ x ∂(volume : Measure Space), ‖g x‖ ≤ ‖g‖ := Eventually.of_forall g.norm_coe_le_norm
  have hm := memLp_top_of_bound g.continuous.aestronglyMeasurable ‖g‖ hb
  have hb₁ : eLpNorm (g : Space → ℝ) ⊤ volume ≤ ENNReal.ofReal ‖g‖ := eLpNormEssSup_le_of_ae_bound hb
  refine le_antisymm ?_ ?_
  · simpa only [toReal_eLpNorm hm.1,ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb₁
  · let S := lpNorm (g : Space → ℝ) ⊤ volume
    apply (BoundedContinuousFunction.norm_le lpNorm_nonneg).2
    have hAe : (fun x => max ‖g x‖ S) =ᵐ[(volume : Measure Space)] fun _ => S :=
      (ae_le_lpNorm_exponent_top hm).mono fun _ hx => max_eq_right hx
    have hAll := Measure.eq_of_ae_eq hAe (g.continuous.norm.max continuous_const) continuous_const
    exact fun x => (le_max_left _ _).trans (congrFun hAll x).le

set_option maxHeartbeats 2300000 in
/-- The slab envelope is the manuscript's spatial (L^\infty\) norm.
Its pointwise bound and interval integral apply to the original residual,
including along the original particle paths. -/
theorem massResidual_envelope_of_boundedSpatialPath {T : ℝ} (hT : 0 ≤ T)
    {v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hγ : HasContinuousBoundedSpatialDerivativesTo 0
      (fun (t : Icc (0:ℝ) T) x => relativeMassResidual ρ v (t,x))) :
    let B (t : ℝ) := lpNorm (fun x => relativeMassResidual ρ v (t,x)) ⊤ (volume : Measure Space)
    ContinuousOn B (Icc 0 T) ∧ IntervalIntegrable B volume 0 T ∧
    (∀ t ∈ Icc 0 T, ∀ x, |relativeMassResidual ρ v (t,x)| ≤ B t) ∧
    (∫ t in 0..T, B t) = ∫ t, B t ∂timeMeasure T := by
  intro B
  obtain ⟨G,hG,hRep⟩ := hγ [] (by simp)
  have hEq (t : Icc (0:ℝ) T) : (G t : Space → ℝ) = fun x => relativeMassResidual ρ v (t,x) :=
    funext (hRep t)
  have hNorm (t : Icc (0:ℝ) T) : B t = ‖G t‖ := by
    dsimp only [B]
    rw [← hEq t]
    exact spatial_lpNorm_top_eq_supNorm _
  have hContinuous : ContinuousOn B (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr (hG.norm.congr fun t => (hNorm t).symm)
  refine ⟨hContinuous,hContinuous.intervalIntegrable_of_Icc hT,?_,?_⟩
  · intro t ht x
    let i : Icc (0:ℝ) T := ⟨t,ht⟩
    have h := (G i).norm_coe_le_norm x
    rw [← hNorm i] at h
    simpa only [hEq i,Real.norm_eq_abs,i] using h
  · rw [intervalIntegral.integral_of_le hT]

end ChaplyginBlowup.Acoustic

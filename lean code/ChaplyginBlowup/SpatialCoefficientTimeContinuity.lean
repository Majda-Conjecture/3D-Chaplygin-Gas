import ChaplyginBlowup.SpatialCoefficientStrongLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! A uniform-in-space time modulus is inherited by the actual multiplication operator. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem spatialCoefficientL2_sub {A B : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hB : MemLp B ∞ (volume : Measure Space)) :
    spatialCoefficientL2 (hA.sub hB) = spatialCoefficientL2 hA - spatialCoefficientL2 hB := by
  apply ContinuousLinearMap.ext
  intro u
  rw [sub_apply]
  apply Lp.ext
  filter_upwards [spatialCoefficientL2_ae (hA.sub hB) u,spatialCoefficientL2_ae hA u,
    spatialCoefficientL2_ae hB u,Lp.coeFn_sub (spatialCoefficientL2 hA u) (spatialCoefficientL2 hB u)]
    with x hAB hAx hBx hSub
  calc
    _ = (A x) (u x) - (B x) (u x) := hAB.trans (by rfl)
    _ = (spatialCoefficientL2 hA u) x - (spatialCoefficientL2 hB u) x :=
      congrArg₂ (· - ·) hAx.symm hBx.symm
    _ = _ := hSub.symm

theorem spatialCoefficientL2_lipschitzOn {ι : Type*} [PseudoMetricSpace ι] {S : Set ι}
    {A : ι → Space → K →L[ℝ] K} (hA : ∀ t, MemLp (A t) ∞ (volume : Measure Space))
    {L : ℝ≥0}
    (hL : ∀ t ∈ S, ∀ s ∈ S, ∀ᵐ x ∂(volume : Measure Space), ‖A t x - A s x‖ ≤ L * dist t s) :
    LipschitzOnWith L (fun t => spatialCoefficientL2 (hA t)) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  rw [dist_eq_norm,← spatialCoefficientL2_sub]
  apply spatialCoefficientL2_norm_le _ (mul_nonneg L.coe_nonneg dist_nonneg)
  exact hL t ht s hs

open Acoustic

/-- A jointly continuous coefficient with common compact spatial support gives
a continuous path of the actual multiplication operators on the compact time interval. -/
theorem continuousOn_spatialCoefficientL2_of_common_support
    {I : Set ℝ} {S : Set Space} (hI : IsCompact I) (hS : IsCompact S)
    {A : SpaceTime → K →L[ℝ] K} (hAc : ContinuousOn A (I ×ˢ S))
    (hAs : ∀ t ∈ I, ∀ x ∉ S, A (t,x) = 0)
    (hA : ∀ t, MemLp (fun x => A (t,x)) ∞ (volume : Measure Space)) :
    ContinuousOn (fun t => spatialCoefficientL2 (hA t)) I := by
  have hUC := (hI.prod hS).uniformContinuousOn_of_continuous hAc
  intro s hs
  apply (Metric.continuousWithinAt_iff (f := fun t => spatialCoefficientL2 (hA t)) (a := s) (s := I)).2
  intro ε hε
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun t ht hts => ?_⟩
  rw [dist_eq_norm (spatialCoefficientL2 (hA t)) (spatialCoefficientL2 (hA s)),← spatialCoefficientL2_sub]
  have hC (x : Space) : ‖A (t,x) - A (s,x)‖ ≤ ε/2 := by
    by_cases hx : x ∈ S
    · have hd : dist (t,x) (s,x) < δ := by
        simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hts
      simpa only [dist_eq_norm (A (t,x)) (A (s,x))] using
        (hMod (t,x) ⟨ht,hx⟩ (s,x) ⟨hs,hx⟩ hd).le
    · rw [hAs t ht x hx,hAs s hs x hx,sub_zero,norm_zero]
      exact (half_pos hε).le
  exact (spatialCoefficientL2_norm_le ((hA t).sub (hA s)) (half_pos hε).le
    (Filter.Eventually.of_forall hC)).trans_lt (half_lt_self hε)

end ChaplyginBlowup

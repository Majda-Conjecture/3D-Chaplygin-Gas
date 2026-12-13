import ChaplyginBlowup.SeedWeightedJetsSobolevMembership
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.DerivativeWeightMonotonicity
import ChaplyginBlowup.CoordinateJetNorm

/-! Read the norm of the same closed Sobolev trace from the actual
weighted physical spatial tensors. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight TimeSobolev

set_option maxHeartbeats 12000000 in
theorem WeightedSpatialJets.spatialTraceSize_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T a R A r M : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hr : 1 ≤ r) (hM : 0 ≤ M)
    (F : SpaceTime → E) (V : List Space → Trace T (HilbertSpatialL2 E))
    (smooth : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x)))
    (jets : ∀ t : Icc (0:ℝ) T, WeightedSpatialJets a R A r M (fun x => F (t,x)))
    (weak : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (base : ∀ t : Icc (0:ℝ) T, (V [] t : Space → E) =ᵐ[volume] fun x => F (t,x))
    (m : ℕ) : ‖spatialSobolevTraceSize V m‖ ≤ M*weight m A (2*r) := by
  let μ : Measure Space := volume
  let ν := densityMeasure fun x => conjugatingWeight a R x^2
  have measures : μ ≤ ν := calc
    μ = μ.withDensity 1 := withDensity_one.symm
    _ ≤ ν := withDensity_mono (Eventually.of_forall fun x : Space => by
      have W : 1 ≤ conjugatingWeight a R x := by
        unfold conjugatingWeight
        exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
          (div_nonneg ha (by norm_num))
      change (1:ℝ≥0∞) ≤ ENNReal.ofReal (conjugatingWeight a R x^2)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (one_le_pow₀ (n := 2) W))
  have hWeight : 0 ≤ weight m A r := by unfold weight; positivity
  have bounds (t : Icc (0:ℝ) T) (k : ℕ) (i : Fin k → Fin 3) :
      ‖V ((List.ofFn i).map axis) t‖ ≤ M*weight k A r := by
    let f : Space → E := fun x => F (t,x)
    obtain ⟨U,hU,rep⟩ := (jets t).exists_spatial_weak_derivatives ha (smooth t) k
    have same (l : List Space) (hl : l.length ≤ k) : V l t = U l := by
      induction l with
      | nil => exact Lp.ext ((base t).trans (rep [] (Nat.zero_le k)).symm)
      | cons e l ih =>
        have len : l.length < k := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
        have hv := weak k t l e len
        change IsSpatialWeakDerivative e (V l t) (V (e :: l) t) at hv
        rw [ih len.le] at hv
        exact hv.unique (hU l e len)
    have len : ((List.ofFn i).map axis).length ≤ k := by simp
    have repV : (V ((List.ofFn i).map axis) t : Space → E) =ᵐ[volume]
        orderedDerivative ((List.ofFn i).map axis) f := by
      rw [same ((List.ofFn i).map axis) len]
      exact rep _ len
    let g := iteratedFDeriv ℝ k f
    have point (x : Space) : ‖orderedDerivative ((List.ofFn i).map axis) f x‖ ≤ ‖g x‖ := by
      simpa only [Sobolev.coordinateJet,g] using Sobolev.norm_coordinateJet_le_iteratedFDeriv (smooth t) k i x
    obtain ⟨gMem,gNorm,_⟩ := jets t k
    have comparison : eLpNorm (V ((List.ofFn i).map axis) t : Space → E) 2 μ ≤ eLpNorm g 2 ν := by
      refine (eLpNorm_mono_ae ?_).trans (eLpNorm_mono_measure g measures)
      filter_upwards [repV] with x hx
      rw [hx]
      exact point x
    rw [Lp.norm_def]
    rw [← toReal_eLpNorm gMem.1] at gNorm
    exact (ENNReal.toReal_mono gMem.2.ne comparison).trans gNorm
  calc
    ‖spatialSobolevTraceSize V m‖ ≤ (2:ℝ)^m*(M*weight m A r) :=
      spatialSobolevTraceSize_le_of_wordBounds m V (mul_nonneg hM hWeight) fun k hk i =>
        (ContinuousMap.norm_le _ (mul_nonneg hM hWeight)).mpr fun t =>
          (bounds t k i).trans (mul_le_mul_of_nonneg_left (weight_mono_order hA hr hk) hM)
    _ = M*weight m A (2*r) := by unfold weight; rw [mul_pow]; ring

end ChaplyginBlowup.Seed

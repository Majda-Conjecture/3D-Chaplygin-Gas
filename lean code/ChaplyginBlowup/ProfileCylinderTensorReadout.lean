import ChaplyginBlowup.SoundProfilePhysicalWordReadout
import ChaplyginBlowup.ProfileOrderedFDerivNorm

/-! Read the actual multilinear derivatives of a full-space cylindrical
profile from its measured array. The radial weight remains at its
original radius. The comparison applies to each closed time slice. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 6000000 in
theorem profileCylinder_weighted_tensor_le_of_wordJet
    {a R A r H : ℝ} {u : Space × ℝ → E} (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) (2*Real.pi)))
    let J (x : Space × ℝ) := orderedWordJet transverseLabelAngleAxis u x m
    (MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ H*weight m A r) →
    let K (x : Space × ℝ) := conjugatingWeight a R x.1 • iteratedFDeriv ℝ m u x
    MemLp K 2 ν ∧ lpNorm K 2 ν ≤ H*weight m A (4*r) := by
  intro ν J hJ K
  have hc := hu.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hPoint (x : Space × ℝ) : ‖iteratedFDeriv ℝ m u x‖ ≤ (4:ℝ)^m*‖J x‖ := by
    simpa only [iteratedFDerivWithin_univ] using
      norm_iteratedFDerivWithin_le_labelAngle_jet isOpen_univ (mem_univ x) u hu.contDiffOn m
  have h := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hc.aestronglyMeasurable hJ.1
    (show 0 ≤ (4:ℝ)^m by positivity) hPoint
  obtain ⟨hMem,hEq⟩ := profileCylinder_memLp_weight_smul_two (a := a) (R := R) hc h.1
  refine ⟨hMem,hEq.le.trans (h.2.trans ((mul_le_mul_of_nonneg_left hJ.2 (by positivity)).trans_eq ?_))⟩
  simp only [weight,mul_pow]
  ring

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.ClosedParticleFlowFixedPoint
import ChaplyginBlowup.OuterExactLayerHistory

/-! Oddness of an exact outer velocity identifies the central particle
with the spatial origin throughout every strictly covered closed window. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

theorem ExactOuterLayer.closed_particles_fix_origin
    {μ z T : ℝ} {n : ℕ} (layer : ExactOuterLayer μ z n)
    (hT : 0 < T) (inside : T < layer.target+6*outerSlowWidth z n/μ)
    {Φ : ℝ → Space ≃ₜ Space} (init : Φ 0 0 = 0)
    (regular : ClosedSlabFlowRegularity T (fun w => Φ w.1 w.2) (Function.uncurry layer.flow.v))
    (smooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (Φ w.1).symm w.2)
      (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    ∀ t ∈ Icc (0:ℝ) T, Φ t 0 = 0 ∧ (Φ t).symm 0 = 0 := by
  apply regular.fixed_particle_of_zero_velocity hT (smooth.differentiableOn (by simp)) 0 init
  intro t ht
  have odd := layer.odd t ⟨ht.1,ht.2.trans_lt inside⟩ (0:Space)
  rw [neg_zero] at odd
  have sum := add_eq_zero_iff_eq_neg.mpr odd
  rw [← two_smul ℝ] at sum
  exact (smul_eq_zero.mp sum).resolve_left (by norm_num)

end ChaplyginBlowup.Acoustic

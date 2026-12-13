import ChaplyginBlowup.ClosedParticleFlowReflection
import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.PhysicalClosedSlabEssentialBounds

/-! The existing bounds of the initialized physical flow apply to
the flow constructed for the same trial background in the inverse. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal NNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem closedParticleFlow_derivative_budget_of_same_velocity
    {T Kflow : ℝ} (hT : 0 < T) (v X X' Y Y' : SpaceTime → Space)
    (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (hStart : ∀ x, X (0,x) = x) (hStart' : ∀ x, X' (0,x) = x)
    (hODE : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun r => X (r,x))
      (v (t,X (t,x))) (Icc 0 T) t)
    (hODE' : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun r => X' (r,x))
      (v (t,X' (t,x))) (Icc 0 T) t)
    (hXY : ∀ t ∈ Icc (0:ℝ) T, ∀ x, X (t,Y (t,x)) = x)
    (hYX' : ∀ t ∈ Icc (0:ℝ) T, ∀ x, Y' (t,X' (t,x)) = x)
    (hX : ∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal Kflow)
    (hY : ∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal Kflow) :
    (∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => X' (t,x))) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal Kflow) ∧
    ∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (fun x : Space => Y' (t,x))) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal Kflow := by
  let I := Icc (0:ℝ) T
  have hSub : I ×ˢ (univ : Set Space) ⊆ univ := subset_univ _
  have hCoefficients := Pv.physical_coefficients isOpen_univ hv.contDiffOn hSub
  have hJ : HasContinuousBoundedSpatialDerivativesTo 0 (fun (t : I) x => velocityJacobian v (t,x)) :=
    (hCoefficients.2.2.2.1 1).fderiv hCoefficients.1
  let K : ℝ≥0 := ⟨lpNorm (velocityJacobian v) ⊤ (slabVolume T),lpNorm_nonneg⟩
  have hGrad := (hJ.norm_le_slab_lpNorm hT).2
  have hLip (t : ℝ) (ht : t ∈ I) : LipschitzWith K (fun x => v (t,x)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hCoefficients.1 ⟨t,ht⟩).differentiable (by simp))
    intro x
    exact NNReal.coe_le_coe.mp (hGrad (t,x) ⟨ht,mem_univ _⟩)
  have hEq := closedParticleFlow_eq_of_same_velocity v X X' Y Y' hLip hStart hStart' hODE hODE' hXY hYX'
  constructor
  · intro t
    rw [← (hEq t t.property).1]
    exact hX t
  · intro t
    rw [← (hEq t t.property).2]
    exact hY t

end ChaplyginBlowup.Acoustic

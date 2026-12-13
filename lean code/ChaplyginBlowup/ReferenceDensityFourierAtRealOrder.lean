import ChaplyginBlowup.SmoothScalarTaylorComposition
import ChaplyginBlowup.ReciprocalDensityTaylorConstants
import ChaplyginBlowup.Statement

/-! Apply the real Sobolev composition estimate to the sound speed of
the same reference flow, at the time used for compactification. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Sobolev

theorem exists_reference_density_fourier_bound_of_sound {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : Flow),
      let a (x : Space) := (w.trace.ρ x)⁻¹-1
      ContDiff ℝ ∞ a →
      (∀ j, MemLp (iteratedFDeriv ℝ j a) 2 (volume : Measure Space)) →
      (∀ x, ‖a x‖ ≤ 1/2) →
      ∀ {u g : SpatialL2},
        (u : Space → ℂ) =ᵐ[volume] (fun x => (a x : ℂ)) →
        IsWeightedTransform s u g →
        ∃ p h : SpatialL2,
          (p : Space → ℂ) =ᵐ[volume] (fun x => ((w.trace.ρ x-1 : ℝ) : ℂ)) ∧
          IsWeightedTransform s p h ∧ ‖h‖ ≤ C*‖g‖ := by
  obtain ⟨m,hm⟩ := exists_nat_gt s
  obtain ⟨A,hA,hExt,hD⟩ := exists_reciprocalDensityExtension_taylor_bounds m
  obtain ⟨C,_hC,compose⟩ :=
    exists_smoothScalarTaylorComposition_fourier_bound m hs hm
      (B := (1:ℝ)/2) (by norm_num) (zero_le_one.trans hA)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro w a hSmooth hL2 hRange u g hu hg
  obtain ⟨p,h,read,hWeight,hBound⟩ := compose reciprocalDensityExtension
    reciprocalDensityExtension_smooth reciprocalDensityExtension_zero hExt hD
    a hSmooth hL2 hRange hu hg
  have readDensity (x : Space) : reciprocalDensityExtension (a x) = w.trace.ρ x-1 := by
    have hx : |a x| ≤ 1/2 := by simpa only [Real.norm_eq_abs] using hRange x
    have hsnd : 1+a x = (w.trace.ρ x)⁻¹ := by dsimp only [a]; ring
    rw [reciprocalDensityExtension_eq hx,hsnd,inv_inv]
  refine ⟨p,h,read.trans (.of_forall fun x => congrArg Complex.ofReal (readDensity x)),hWeight,?_⟩
  exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end ChaplyginBlowup.Sobolev

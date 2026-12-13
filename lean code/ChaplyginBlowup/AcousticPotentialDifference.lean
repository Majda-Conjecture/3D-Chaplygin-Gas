import ChaplyginBlowup.AcousticHarmonicAmbiguity
import ChaplyginBlowup.AcousticContinuousPotential
import ChaplyginBlowup.LocalizedPoisson
import ChaplyginBlowup.ProjectionLaplacian

/-! The weak gradient determines the potential difference after integrating
the vector equation. The harmonic ambiguity vanishes in L² plus L⁶. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Laplacian

namespace ChaplyginBlowup.Helmholtz

open Newtonian VectorPotential

theorem test_potential_integrable (a : Potential) (φ : ScalarTest) :
    Integrable (fun x => a x * φ x) (volume : Measure Space) := by
  have hl : LocallyIntegrable (a : Space → ℝ) (volume : Measure Space) :=
    (Lp.memLp a).locallyIntegrable (by norm_num)
  simpa only [smul_eq_mul] using
    hl.integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport

set_option maxHeartbeats 2600000 in
theorem potential_laplacian_test {a : Potential} {q : Fields (volume : Measure Space)}
    (ha : (a,q) ∈ homogeneousSpace (volume : Measure Space)) (φ : ScalarTest) :
    (∫ x, a x * laplacianTest φ x) = -⟪q,testGradient volume φ⟫ := by
  let g (i : Fin 3) := coordinateTest φ i
  let d (i : Fin 3) := coordinateTest (g i) i
  have hInt (i : Fin 3) : Integrable (fun x => ⟪q x,axis i⟫ * g i x) volume :=
    ((Lp.memLp q).inner_const (𝕜 := ℝ) (axis i)).integrable_mul
      ((g i).continuous.memLp_of_hasCompactSupport (p := 2) (g i).hasCompactSupport)
  calc
    _ = ∫ x, ∑ i : Fin 3, a x * d i x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← Finset.mul_sum]
      simp only [laplacianTest,d,g,Fin.sum_univ_three] <;> rfl
    _ = ∑ i : Fin 3, ∫ x, a x * d i x :=
      integral_finsetSum _ (fun i _ => test_potential_integrable a (d i))
    _ = ∑ i : Fin 3, -(∫ x, ⟪q x,axis i⟫ * g i x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact weak_gradient (show volume ≤ ((1 : ℝ≥0) : ℝ≥0∞) • volume by simp) ha (g i) (axis i)
    _ = -(∫ x, ∑ i : Fin 3, ⟪q x,axis i⟫ * g i x) := by
      rw [integral_finsetSum _ (fun i _ => hInt i),Finset.sum_neg_distrib]
    _ = _ := by
      rw [L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [testGradient_ae volume φ] with x hx
      rw [hx,PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [show g i x = gradient (φ : Space → ℝ) x i from coord_eq_grad φ i x]
      simp [inner_axis,mul_comm]

set_option maxHeartbeats 2900000 in
/-- If the weak equation determines the spatial Laplacian of the
potential difference, the corresponding scalar identity is exact. -/
theorem potential_difference_of_integrated_flux
    {a : Potential} {q : Fields (volume : Measure Space)}
    (ha : (a,q) ∈ homogeneousSpace (volume : Measure Space))
    (s : ScalarL2) (b : Potential)
    (h : ∀ φ : ScalarTest, -⟪q,testGradient volume φ⟫ =
      (∫ x, s x * laplacianTest φ x) + ∫ x, b x * laplacianTest φ x) :
    (a : Space → ℝ) =ᵐ[volume] fun x => s x+b x := by
  let D := a-b
  have hH : LocalHarmonic.WeaklyHarmonicOn univ (-(s : Space → ℝ) + (D : Space → ℝ)) := by
    intro φ _
    have h₁ : Integrable (fun x => s x * laplacianTest φ x) volume :=
      (Lp.memLp s).integrable_mul
        ((laplacianTest φ).continuous.memLp_of_hasCompactSupport (p := 2) (laplacianTest φ).hasCompactSupport)
    have h₂ := test_potential_integrable D (laplacianTest φ)
    have hD : (∫ x, D x * laplacianTest φ x) =
        (∫ x, a x * laplacianTest φ x) - ∫ x, b x * laplacianTest φ x := by
      rw [← integral_sub (test_potential_integrable a _) (test_potential_integrable b _)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub a b] with x hx
      change D x = a x-b x at hx
      rw [hx,sub_mul]
    have hM : (∫ x, (-(s : Space → ℝ) + (D : Space → ℝ)) x * Δ (φ : Space → ℝ) x) =
        -(∫ x, s x * laplacianTest φ x) + ∫ x, D x * laplacianTest φ x := by
      calc
        _ = ∫ x, ((-(fun y => s y * laplacianTest φ y)) +
            (fun y => D y * laplacianTest φ y)) x := by
          apply integral_congr_ae
          filter_upwards with x
          rw [← laplacianTest_apply]
          simp only [Pi.add_apply,Pi.neg_apply,add_mul,neg_mul]
        _ = _ := by
          simpa only [Pi.add_apply,Pi.neg_apply,integral_neg] using integral_add h₁.neg h₂
    rw [hM,hD,potential_laplacian_test ha]
    linarith only [h φ]
  have hz := LocalHarmonic.harmonic_L2_add_L6_ae_zero (Lp.memLp s).neg (Lp.memLp D) hH
  filter_upwards [hz,Lp.coeFn_sub a b] with x h₁ h₂
  change -s x+D x = 0 at h₁
  change D x = a x-b x at h₂
  linarith only [h₁,h₂]

end ChaplyginBlowup.Helmholtz

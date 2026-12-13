import ChaplyginBlowup.NewtonianPoisson
import ChaplyginBlowup.WeakGradient
import ChaplyginBlowup.ProjectionShell

/-! The distributional equation for the Helmholtz projection implies harmonicity away from the support of the source. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff Laplacian ENNReal

namespace ChaplyginBlowup.Helmholtz
open Newtonian VectorPotential

private theorem coordinate_comm (φ : ScalarTest) (i j : Fin 3) :
    coordinateTest (coordinateTest φ i) j = coordinateTest (coordinateTest φ j) i := by
  have hfinite (n : ℕ) : ContDiff ℝ n (φ : Space → ℝ) := φ.contDiff.of_le (mod_cast le_top)
  exact DFunLike.ext _ _ (partialDerivative_comm φ (hfinite 2) i j)

private theorem coordinate_pair_integrable (G : Fields volume) (i : Fin 3) (φ : ScalarTest) :
    Integrable (fun x => ⟪G x,axis i⟫ * φ x) :=
  ((Lp.memLp G).inner_const (𝕜 := ℝ) (axis i)).integrable_mul
    (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)

private theorem coordinate_pair_swap {G : Fields volume} (hG : G ∈ gradientSpace volume)
    (φ : ScalarTest) (i j : Fin 3) :
    (∫ x, ⟪G x,axis i⟫ * coordinateTest (coordinateTest φ j) j x) =
      ∫ x, ⟪G x,axis j⟫ * coordinateTest (coordinateTest φ i) j x := by
  have hvol : (volume : Measure Space) ≤ ((1 : NNReal) : ENNReal) • volume := by simp
  obtain ⟨u,hu,_⟩ := unique_potential volume 1 hvol hG
  have h (ψ : ScalarTest) (k : Fin 3) :
      (∫ x, u x * coordinateTest ψ k x) = -∫ x, ⟪G x,axis k⟫ * ψ x :=
    weak_gradient hvol hu ψ (axis k)
  have he := (coordinate_comm (coordinateTest φ j) j i).trans
    (congrArg (fun ψ => coordinateTest ψ j) (coordinate_comm φ j i))
  have hleft := h (coordinateTest (coordinateTest φ j) j) i
  rw [he] at hleft
  exact neg_inj.mp (hleft.symm.trans (h (coordinateTest (coordinateTest φ i) j) j))

private theorem pair_test (V : Fields volume) (φ : ScalarTest) :
    (∫ x, ⟪V x, gradient φ x⟫) = ⟪V,testGradient volume φ⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testGradient_ae volume φ] with x hx
  rw [hx]

theorem projection_test (H : Fields volume) (φ : ScalarTest) :
    (∫ x, ⟪projection volume H x, gradient φ x⟫) = ∫ x, ⟪H x, gradient φ x⟫ := by
  have hm : testGradient volume φ ∈ gradientSpace volume :=
    (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
      (Submodule.subset_span ⟨φ,φ.contDiff,φ.hasCompactSupport,testGradient_ae volume φ⟩)
  rw [pair_test, pair_test, projection, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hm]

/-- Δ(QH)ᵢ = ∂ᵢ div H, tested against every smooth compactly supported φ. -/
theorem projection_laplacian_test (H : Fields volume) (φ : ScalarTest) (i : Fin 3) :
    (∫ x, ⟪projection volume H x,axis i⟫ * Δ (φ : Space → ℝ) x) =
      ∫ x, ⟪H x, gradient (coordinateTest φ i) x⟫ := by
  let G := projection volume H
  let term (k : Fin 3) (ψ : ScalarTest) (x : Space) := ⟪G x,axis k⟫ * ψ x
  calc
    _ = ∫ x, ∑ j : Fin 3, term i (coordinateTest (coordinateTest φ j) j) x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [laplacian_eq_coordinate_sum _ φ.contDiff, Finset.mul_sum]
      rfl
    _ = ∑ j : Fin 3, ∫ x, term i (coordinateTest (coordinateTest φ j) j) x :=
      integral_finsetSum _ (fun j _ => coordinate_pair_integrable G i _)
    _ = ∑ j : Fin 3, ∫ x, term j (coordinateTest (coordinateTest φ i) j) x :=
      Finset.sum_congr rfl (fun j _ => coordinate_pair_swap (projection_mem H) φ i j)
    _ = ∫ x, ∑ j : Fin 3, term j (coordinateTest (coordinateTest φ i) j) x :=
      (integral_finsetSum _ (fun j _ => coordinate_pair_integrable G j _)).symm
    _ = ∫ x, ⟪G x, gradient (coordinateTest φ i) x⟫ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [term, inner_axis, coord_eq_grad]
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro j _
      change G x j * gradient (coordinateTest φ i) x j =
        gradient (coordinateTest φ i) x j * G x j
      ring
    _ = _ := projection_test H _

/-- If the source vanishes on the support of φ, each projected component is weakly harmonic there. -/
theorem projection_harmonic_off_source (H : Fields volume) (φ : ScalarTest)
    (hH : ∀ᵐ x ∂volume, x ∈ tsupport (φ : Space → ℝ) → H x = 0) (i : Fin 3) :
    (∫ x, ⟪projection volume H x,axis i⟫ * Δ (φ : Space → ℝ) x) = 0 := by
  rw [projection_laplacian_test]
  apply integral_eq_zero_of_ae
  filter_upwards [hH] with x hx
  by_cases h : x ∈ tsupport (φ : Space → ℝ)
  · simp [hx h]
  · have hn : x ∉ tsupport (coordinateTest φ i : Space → ℝ) :=
      fun hi => h (tsupport_fderiv_apply_subset ℝ (axis i) hi)
    have hg : gradient (coordinateTest φ i) x = 0 := by
      simp [gradient, fderiv_of_notMem_tsupport ℝ hn]
    simp [hg]

/-- The projection of a source restricted to one annulus satisfies the weak Laplace equation against test functions supported off that annulus. -/
theorem restricted_projection_harmonic (s : ℤ) (H : Fields volume) (φ : ScalarTest)
    (hdisj : Disjoint (tsupport (φ : Space → ℝ)) (Dyadic.shell s)) (i : Fin 3) :
    (∫ x, ⟪projection volume (Dyadic.restrictInput s H) x,axis i⟫ *
      Δ (φ : Space → ℝ) x) = 0 := by
  apply projection_harmonic_off_source
  filter_upwards [Dyadic.restrictInput_ae s H] with x hx hφ
  rw [hx, Set.indicator_of_notMem (fun hs => Set.disjoint_left.mp hdisj hφ hs)]

end ChaplyginBlowup.Helmholtz

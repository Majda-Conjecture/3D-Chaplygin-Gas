import ChaplyginBlowup.WeakGradient
import ChaplyginBlowup.MassInverse

/-! Solve the elliptic equation at each fixed time in the homogeneous Sobolev space and prove uniqueness using the Lebesgue integral formulation. -/
noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal

namespace ChaplyginBlowup.Helmholtz

private theorem test_mem (φ : ScalarTest) : testGradient volume φ ∈ gradientSpace volume := by
  apply (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
  apply Submodule.subset_span
  rw [testGradients_eq_range]
  exact ⟨φ,rfl⟩

private theorem snd_mem {u : Potential} {G : VelocityL2} (hp : (u,G) ∈ homogeneousSpace volume) :
    G ∈ gradientSpace volume := by
  have hcl : IsClosed {p : Potential × VelocityL2 | p.2 ∈ gradientSpace volume} :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_snd
  have hsub : ((testValue.prod (testGradient volume)).range : Set (Potential × VelocityL2)) ⊆
      {p | p.2 ∈ gradientSpace volume} := by
    rintro _ ⟨φ,rfl⟩
    exact test_mem φ
  exact closure_minimal hsub hcl hp

private def sourceField (a : SmallCoefficient) (H G : VelocityL2) :=
  H + multiplyField a.val (H - G)

private theorem residual_ae (a : SmallCoefficient) (H G : VelocityL2) (φ : ScalarTest) :
    (fun x => ⟪(sourceField a H G - G) x, testGradient volume φ x⟫) =ᵐ[volume]
    fun x => (1 + a.val x) * ⟪H x - G x, gradient φ x⟫ := by
  filter_upwards [Lp.coeFn_sub (sourceField a H G) G, Lp.coeFn_add H (multiplyField a.val (H-G)),
    multiplyField_ae a.val (H-G), Lp.coeFn_sub H G, testGradient_ae volume φ] with x h₁ h₂ h₃ h₄ h₅
  simp only [Pi.sub_apply, Pi.add_apply] at h₁ h₂ h₄
  rw [h₁,sourceField,h₂,h₃,h₄,h₅,inner_sub_left,inner_add_left,real_inner_smul_left,inner_sub_left]
  ring

theorem normalized_test_integrable (a : SmallCoefficient) (H G : VelocityL2) (φ : ScalarTest) :
    Integrable (fun x => (1 + a.val x) * ⟪H x - G x, gradient φ x⟫) volume :=
  (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (sourceField a H G - G) (testGradient volume φ)).congr
    (residual_ae a H G φ)

private theorem residual_test (a : SmallCoefficient) (H G : VelocityL2) (φ : ScalarTest) :
    ⟪sourceField a H G - G, testGradient volume φ⟫ =
    ∫ x, (1 + a.val x) * ⟪H x - G x, gradient φ x⟫ := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (residual_ae a H G φ)

/-- Testing against all smooth compactly supported scalar functions is equivalent to orthogonality of the residual to the closed subspace of gradients. -/
private theorem residual_orthogonal_iff (a : SmallCoefficient) (H G : VelocityL2) :
    sourceField a H G - G ∈ (gradientSpace volume)ᗮ ↔
    ∀ φ : ScalarTest, (∫ x, (1 + a.val x) * ⟪H x - G x, gradient φ x⟫) = 0 := by
  let W := sourceField a H G - G
  constructor
  · intro h φ
    rw [← residual_test]
    exact Submodule.inner_left_of_mem_orthogonal (test_mem φ) h
  · intro h
    have hle : gradientSpace volume ≤ (ℝ ∙ W)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rw [testGradients_eq_range]
        rintro _ ⟨φ,rfl⟩
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        exact (residual_test a H G φ).trans (h φ)
      · exact Submodule.isClosed_orthogonal _
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro g hg
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hg)

/-- The distributional equation for the mass potential, with the potential and its weak gradient represented by a pair (u, G) in L⁶ × L². -/
def SolvesPotential (a : SmallCoefficient) (H : VelocityL2) (p : Potential × VelocityL2) : Prop :=
  p ∈ homogeneousSpace volume ∧
    ∀ φ : ScalarTest, (∫ x, (1 + a.val x) * ⟪H x - p.2 x, gradient φ x⟫) = 0

theorem normalized_solves {a : SmallCoefficient} {H : VelocityL2} {u : Potential}
    (hu : (u, normalizedProjection a H) ∈ homogeneousSpace volume) :
    SolvesPotential a H (u, normalizedProjection a H) := by
  let G := normalizedProjection a H
  have he : G = projection volume (sourceField a H G) := normalized_equation a H
  refine ⟨hu, (residual_orthogonal_iff a H G).mp ?_⟩
  have hp := Submodule.sub_starProjection_mem_orthogonal (K := gradientSpace volume) (sourceField a H G)
  change sourceField a H G - projection volume (sourceField a H G) ∈ (gradientSpace volume)ᗮ at hp
  simpa only [← he] using hp

theorem unique_elliptic_solution (a : SmallCoefficient) (H : VelocityL2) :
    ∃! p : Potential × VelocityL2, SolvesPotential a H p := by
  let G := normalizedProjection a H
  have hk : (volume : Measure Space) ≤ ((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure Space) := by simp
  obtain ⟨u,hu,hunique⟩ := unique_potential volume 1 hk (normalized_mem a H)
  refine ⟨(u,G), normalized_solves hu, ?_⟩
  rintro ⟨v,V⟩ ⟨hpair,hv⟩
  have hOrth := (residual_orthogonal_iff a H V).mpr hv
  have hproj : projection volume (sourceField a H V) = V :=
    Submodule.eq_starProjection_of_mem_orthogonal (snd_mem hpair) hOrth
  have hV : V = G := eq_normalized_of_equation _ _ _ hproj.symm
  subst V
  exact Prod.ext (hunique _ hpair) rfl

theorem elliptic_solution_gradient {a : SmallCoefficient} {H : VelocityL2} {p : Potential × VelocityL2}
    (hp : SolvesPotential a H p) (φ : ScalarTest) (e : Space) :
    ∫ x, p.1 x * fderiv ℝ φ x e = - ∫ x, ⟪p.2 x,e⟫ * φ x :=
  weak_gradient (k := 1) (by simp) hp.1 φ e

end ChaplyginBlowup.Helmholtz

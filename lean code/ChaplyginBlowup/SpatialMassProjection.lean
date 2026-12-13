import ChaplyginBlowup.SpatialNormalisedEquivalence
import ChaplyginBlowup.LagrangianMovingProjection

/-! The moving label projector is the physical mass-solenoidal projector. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Variational

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Orthogonality identifies a Gram projection with the complementary
projection of a unitarily equivalent Hilbert space. -/
theorem gramProjection_eq_unitary_complement (U : E →L[ℝ] F) (L : H ≃ₗᵢ[ℝ] F)
    (W : Submodule ℝ H) [CompleteSpace W] (hG : IsUnit (gramOperator U))
    (hRange : ∀ x : H, (∃ q : E, U q = L x) ↔ x ∈ Wᗮ) (x : H) :
    gramProjection U (L x) = L (x - W.starProjection x) := by
  let g := W.starProjection x
  obtain ⟨q,hq⟩ := (hRange (x - g)).mpr (W.sub_starProjection_mem_orthogonal x)
  have hSub : gramProjection U (L (x - g)) = L (x - g) :=
    hq ▸ gramProjection_eq_self_of_range U hG q
  have hAdj : U.adjoint (L g) = 0 := by
    apply ext_inner_right ℝ
    intro p
    obtain ⟨y,hy⟩ := L.surjective (U p)
    have hy₀ := (hRange y).mp ⟨p, hy.symm⟩
    have hg : g ∈ W := (W.orthogonalProjectionOnto x).property
    rw [adjoint_inner_left, ← hy, L.inner_map_map, inner_zero_left]
    exact Submodule.inner_right_of_mem_orthogonal hg hy₀
  have hGrad : gramProjection U (L g) = 0 := by
    rw [gramProjection_apply, hAdj, map_zero, map_zero]
  rw [map_sub, map_sub, hGrad, sub_zero] at hSub
  simpa only [map_sub, g] using hSub

end ChaplyginBlowup.Variational

namespace ChaplyginBlowup.Helmholtz

private theorem weakDivergence_iff_mem_orthogonal {μ : Measure Space} [IsLocallyFiniteMeasure μ] (H : Fields μ) :
    (∀ φ : ScalarTest, (∫ x, ⟪H x,gradient φ x⟫ ∂μ) = 0) ↔ H ∈ (gradientSpace μ)ᗮ := by
  have he (φ : ScalarTest) : ⟪H,testGradient μ φ⟫ = ∫ x, ⟪H x,gradient φ x⟫ ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((testGradient_ae μ φ).mono fun _ h => congrArg (fun y : Space => ⟪_,y⟫) h)
  constructor
  · intro h
    have hspan : gradientSpace μ ≤ (ℝ ∙ H)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rw [testGradients_eq_range μ]
        rintro _ ⟨φ,rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ((he φ).trans (h φ))
      · exact Submodule.isClosed_orthogonal _
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro g hg
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hspan hg)
  · intro h φ
    rw [← he]
    have hg : testGradient μ φ ∈ gradientSpace μ := by
      apply (Submodule.span ℝ (testGradients μ)).le_topologicalClosure
      apply Submodule.subset_span
      rw [testGradients_eq_range μ]
      exact ⟨φ,rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal hg h

end ChaplyginBlowup.Helmholtz

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational ChaplyginBlowup.Helmholtz

set_option maxHeartbeats 3000000 in
/-- On each spatial slice the actual mass-scaled Jacobian maps the fixed
Piola space onto the pulled-back mass-solenoidal space. -/
theorem gramProjection_eq_normalisedMassSolenoidal {X : Space ≃ₜ Space}
    (hX : ContDiff ℝ ∞ (X : Space → Space)) (hY : ContDiff ℝ ∞ (X.symm : Space → Space))
    {ρ w : Space → ℝ} (hρ : Continuous ρ) (hwm : Continuous w) (hwp : ∀ a, 0 < w a)
    (hpres : MeasurePreserving X (massMeasure w) (massMeasure ρ))
    (hF : ∀ a, IsUnit (fderiv ℝ (X : Space → Space) a))
    (U : PiolaSolenoidal →L[ℝ] SpatialL2) (hG : IsUnit (gramOperator U))
    (hU : ∀ q : PiolaSolenoidal, ∀ᵐ a ∂(volume : Measure Space),
      U q a = (Real.sqrt (w a))⁻¹ • fderiv ℝ (X : Space → Space) a ((q : SpatialL2) a))
    {C : ℝ} (hC : ∀ a, ‖Real.sqrt (w a) • Ring.inverse (fderiv ℝ (X : Space → Space) a)‖ ≤ C) :
    ∃ L : Fields (massMeasure ρ) ≃ₗᵢ[ℝ] SpatialL2,
      (∀ H : Fields (massMeasure ρ), ∀ᵐ a ∂(volume : Measure Space), L H a = Real.sqrt (w a) • H (X a)) ∧
      ∀ H : Fields (massMeasure ρ), gramProjection U (L H) = L (H - projection (massMeasure ρ) H) := by
  let μ := massMeasure ρ
  let ν : Measure Space := volume
  let : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  obtain ⟨L,hL⟩ := exists_normalisedSpatialEquiv hpres hwm.aemeasurable (Eventually.of_forall hwp)
  let F := fderiv ℝ (X : Space → Space)
  let A (a : Space) := Real.sqrt (w a) • Ring.inverse (F a)
  have hFc : Continuous F := hX.continuous_fderiv (by simp)
  have hIc : Continuous (fun a => Ring.inverse (F a)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨u,hu⟩ := hF a
    have hi : ContinuousAt Ring.inverse (F a) := by
      change ContinuousAt Ring.inverse (fderiv ℝ (X : Space → Space) a)
      rw [← hu]
      exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
    exact hi.comp hFc.continuousAt
  have hA : MemLp A ∞ ν :=
    memLp_top_of_bound ((Real.continuous_sqrt.comp hwm).smul hIc).aestronglyMeasurable C
      (Eventually.of_forall hC)
  let N := operatorFieldOnL2 ν (hA.toLp A)
  have hN (x : SpatialL2) : ∀ᵐ a ∂ν, N x a = A a (x a) := by
    filter_upwards [operatorFieldOnL2_ae ν (hA.toLp A) x, hA.coeFn_toLp] with a h₁ h₂
    exact h₁.trans (congrArg (fun f : Space →L[ℝ] Space => f (x a)) h₂)
  have hPiola (H : Fields μ) : (N (L H) ∈ PiolaSolenoidal) ↔ H ∈ (gradientSpace μ)ᗮ := by
    rw [mem_piolaSolenoidal_iff, ← weakDivergence_iff_mem_orthogonal]
    rw [weak_massDivergence_iff_weakPiola hX hY hwm.aemeasurable (fun a => (hwp a).le) hpres hF H]
    apply forall_congr'
    intro φ
    have he : (∫ a, ⟪N (L H) a, gradient φ a⟫) =
        ∫ a, ⟪w a • Ring.inverse (F a) (H (X a)), gradient φ a⟫ := by
      apply integral_congr_ae
      filter_upwards [hN (L H), hL H] with a ha ha'
      rw [ha,ha']
      have hAt : A a (Real.sqrt (w a) • H (X a)) = w a • Ring.inverse (F a) (H (X a)) := by
        simp only [A, smul_apply, map_smul, smul_smul, ← pow_two, Real.sq_sqrt (hwp a).le]
      rw [hAt]
    rw [he]
  have hLeft (q : PiolaSolenoidal) : N (U q) = (q : SpatialL2) := by
    apply Lp.ext
    filter_upwards [hN (U q), hU q] with a ha ha'
    rw [ha,ha']
    change (Real.sqrt (w a) • Ring.inverse (F a))
      ((Real.sqrt (w a))⁻¹ • F a ((q : SpatialL2) a)) = (q : SpatialL2) a
    rw [smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hwp a)).ne', one_smul]
    change (Ring.inverse (F a) * F a) ((q : SpatialL2) a) = _
    rw [Ring.inverse_mul_cancel _ (hF a), one_apply_eq_self]
  have hRight (H : Fields μ) (hq : N (L H) ∈ PiolaSolenoidal) :
      U ⟨N (L H), hq⟩ = L H := by
    apply Lp.ext
    filter_upwards [hU ⟨N (L H),hq⟩, hN (L H)] with a ha ha'
    change U ⟨N (L H),hq⟩ a = (L H) a
    rw [ha]
    change (Real.sqrt (w a))⁻¹ • F a (N (L H) a) = (L H) a
    rw [ha']
    change (Real.sqrt (w a))⁻¹ • F a (Real.sqrt (w a) • Ring.inverse (F a) ((L H) a)) = _
    rw [map_smul, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hwp a)).ne', one_smul]
    change (F a * Ring.inverse (F a)) ((L H) a) = _
    rw [Ring.mul_inverse_cancel _ (hF a), one_apply_eq_self]
  have hRange (H : Fields μ) :
      (∃ q : PiolaSolenoidal, U q = L H) ↔ H ∈ (gradientSpace μ)ᗮ := by
    rw [← hPiola]
    constructor
    · rintro ⟨q,hq⟩
      rw [← hq, hLeft q]
      exact q.property
    · intro h
      exact ⟨⟨N (L H),h⟩, hRight H h⟩
  exact ⟨L,hL,gramProjection_eq_unitary_complement U L (gradientSpace μ) hG hRange⟩

end ChaplyginBlowup.Acoustic

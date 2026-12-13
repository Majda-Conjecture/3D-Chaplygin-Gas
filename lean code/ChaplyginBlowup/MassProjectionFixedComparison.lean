import ChaplyginBlowup.L2MeasureComparison
import ChaplyginBlowup.UnweightedMassVariational

/-! Identifying the fixed-space Sobolev solution with the original
weighted projection requires the same vector field in both L² spaces.
Positive bounded density supplies this identification. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev

set_option maxHeartbeats 7100000 in
theorem exists_massProjection_fixedComparison {ρ : Space → ℝ} (hρ : Continuous ρ)
    {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hLower : ∀ x, m ≤ ρ x) (hUpper : ∀ x, ρ x ≤ C) :
    let μ := massMeasure ρ
    ∃ J : SpatialL2 →L[ℝ] Fields μ, ‖J‖ ≤ Real.sqrt C ∧
      (∀ u : SpatialL2, (J u : Space → Space) =ᵐ[μ] u) ∧
      ∀ (q Y : SpatialL2), Y ∈ gradientSpace (volume : Measure Space) →
        (∀ φ : ScalarTest, (∫ x, ρ x*⟪Y x-q x,gradient φ x⟫) = 0) →
        J Y = projection μ (J q) := by
  intro μ
  let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρ
  have hU : μ ≤ ENNReal.ofReal C • (volume : Measure Space) := by
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hUpper x))
  obtain ⟨J,hJ,hRep⟩ := exists_L2_measureComparison (E := Space) hC hU
  have hAc₁ : μ ≪ (volume : Measure Space) := Measure.absolutelyContinuous_of_le_smul hU
  obtain ⟨k,hL⟩ := volume_le_massMeasure hm hLower
  have hAc₂ : (volume : Measure Space) ≪ μ := Measure.absolutelyContinuous_of_le_smul hL
  refine ⟨J,hJ,hRep,?_⟩
  intro q Y hY hWeak
  let W := gradientSpace μ
  have hMap : gradientSpace (volume : Measure Space) ≤ W.comap J.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro g ⟨φ,hφ,hSupp,hg⟩
      change J g ∈ W
      exact (Submodule.span ℝ (testGradients μ)).le_topologicalClosure (Submodule.subset_span
        ⟨φ,hφ,hSupp,(hRep g).trans (hAc₁.ae_le hg)⟩)
    · exact (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (testGradients μ))).preimage J.continuous
  have hGrad : J Y ∈ W := hMap hY
  let H := J q-J Y
  have hTest (φ : ScalarTest) : ⟪H,testGradient μ φ⟫ = 0 := by
    rw [L2.inner_def]
    change (∫ x, ⟪H x,testGradient μ φ x⟫ ∂(volume : Measure Space).withDensity
      (fun x => ENNReal.ofReal (ρ x))) = 0
    rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hEq : (fun x => (ENNReal.ofReal (ρ x)).toReal • ⟪H x,testGradient μ φ x⟫) =ᵐ[volume]
        fun x => -(ρ x*⟪Y x-q x,gradient φ x⟫) := by
      filter_upwards [hAc₂.ae_le (Lp.coeFn_sub (J q) (J Y)),
        hAc₂.ae_le (hRep q),hAc₂.ae_le (hRep Y), hAc₂.ae_le (testGradient_ae μ φ)]
        with x h₁ h₂ h₃ h₄
      change H x = J q x-J Y x at h₁
      rw [h₁,h₂,h₃,h₄,ENNReal.toReal_ofReal (hm.le.trans (hLower x)),smul_eq_mul,
        ← neg_sub,inner_neg_left,mul_neg]
    rw [integral_congr_ae hEq,integral_neg,hWeak φ,neg_zero]
  have hOrth : W ≤ (ℝ ∙ H)ᗮ := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rw [testGradients_eq_range μ]
      rintro _ ⟨φ,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hTest φ)
    · exact Submodule.isClosed_orthogonal _
  symm
  apply W.eq_starProjection_of_mem_of_inner_eq_zero hGrad
  intro y hy
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hOrth hy)

end ChaplyginBlowup.Helmholtz

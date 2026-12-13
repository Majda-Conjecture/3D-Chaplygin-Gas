import ChaplyginBlowup.FixedProjectionVariational
import ChaplyginBlowup.PiolaSpatialTranslation
import ChaplyginBlowup.SpatialCoefficientStrongLimit
import ChaplyginBlowup.OrdinarySource

/-! The exact mass projection equation on the fixed unweighted gradient space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev Variational

set_option maxHeartbeats 2000000 in
/-- The gradient projection in unweighted space commutes with spatial translations. -/
theorem gradientProjection_translate (d : Space) (u : SpatialL2) :
    (gradientSpace volume).starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d ((gradientSpace volume).starProjection u) := by
  let W := gradientSpace (volume : Measure Space)
  let V := PiolaSolenoidal
  let τ := translateSpatialL2 (E := Space) d
  have hQ (x : SpatialL2) : V.starProjection x = x - W.starProjection x := by
    exact W.starProjection_orthogonal_val x
  have hP (x : SpatialL2) : W.starProjection x = x - V.starProjection x := by
    rw [hQ,sub_sub_cancel]
  change W.starProjection (τ u) = τ (W.starProjection u)
  rw [hP,hP,map_sub]
  exact congrArg (τ u - ·) (translateSpatialL2_piolaProjection d u)

def densityOperator (ρ : Space → ℝ) (x : Space) : Space →L[ℝ] Space :=
  ρ x • 1

theorem densityOperator_memLp {ρ : Space → ℝ}
    (hρ : MemLp ρ ∞ (volume : Measure Space)) :
    MemLp (densityOperator ρ) ∞ (volume : Measure Space) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)).comp_memLp' hρ

set_option maxHeartbeats 1700000 in
theorem densityOperator_coercive {ρ : Space → ℝ} {c : ℝ}
    (hρ : MemLp ρ ∞ (volume : Measure Space)) (hc : ∀ᵐ x ∂(volume : Measure Space), c ≤ ρ x)
    (u : SpatialL2) : c * ‖u‖ ^ 2 ≤ ⟪spatialCoefficientL2 (densityOperator_memLp hρ) u,u⟫ := by
  let M := spatialCoefficientL2 (densityOperator_memLp hρ)
  have hI : Integrable (fun x : Space => ‖u x‖ ^ 2) volume := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) u u
  have hEu : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hEu,← integral_const_mul,L2.inner_def]
  apply integral_mono_ae (hI.const_mul c) (L2.integrable_inner (𝕜 := ℝ) (M u) u)
  filter_upwards [spatialCoefficientL2_ae (densityOperator_memLp hρ) u,hc] with x hM hc
  rw [hM,densityOperator,smul_apply,one_apply_eq_self,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

set_option maxHeartbeats 4000000 in
/-- The real fixed-gradient variational problem has the original coefficient
and its exact mass-divergence test against every compact smooth scalar field. -/
theorem exists_unweightedMassGradientEquation {ρ : Space → ℝ} {c : ℝ}
    (hρ : MemLp ρ ∞ (volume : Measure Space)) (hc : 0 < c)
    (hcbd : ∀ᵐ x ∂(volume : Measure Space), c ≤ ρ x) (q : SpatialL2) :
    let W := gradientSpace (volume : Measure Space)
    let M := spatialCoefficientL2 (densityOperator_memLp hρ)
    ∃ Y : SpatialL2, Y ∈ W ∧ W.starProjection (M Y) = W.starProjection (M q) ∧
      c * ‖Y‖ ≤ ‖W.starProjection (M q)‖ ∧
      (∀ φ : ScalarTest, (∫ x, ρ x * ⟪Y x - q x,gradient φ x⟫) = 0) ∧
      ∀ Z : SpatialL2, Z ∈ W → W.starProjection (M Z) = W.starProjection (M q) → Z = Y := by
  intro W M
  obtain ⟨Y,hEq,hbd,hUnique⟩ := exists_fixedProjection_solution W M hc
    (fun u _ => densityOperator_coercive hρ hcbd u) (M q)
  refine ⟨Y,Y.property,hEq,hbd,?_,?_⟩
  swap
  · intro Z hZ he
    exact congrArg Subtype.val (hUnique ⟨Z,hZ⟩ he)
  intro φ
  let hφ := gradient_memLp (μ := (volume : Measure Space)) φ.contDiff φ.hasCompactSupport
  let g := hφ.toLp (gradient φ)
  have hg : g ∈ W := (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
    (Submodule.subset_span ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ.coeFn_toLp⟩)
  have hP : W.starProjection (M Y - M q) = 0 := by rw [map_sub,hEq,sub_self]
  have ho := W.starProjection_inner_eq_zero (M Y - M q) g hg
  rw [hP,sub_zero,L2.inner_def] at ho
  refine (integral_congr_ae ?_).trans ho
  filter_upwards [spatialCoefficientL2_ae (densityOperator_memLp hρ) Y,
    spatialCoefficientL2_ae (densityOperator_memLp hρ) q,Lp.coeFn_sub (M Y) (M q),hφ.coeFn_toLp]
    with x hY hq hSub hφx
  change (M Y - M q) x = M Y x - M q x at hSub
  change g x = gradient φ x at hφx
  rw [hSub,hY,hq,hφx]
  simp only [densityOperator,smul_apply,one_apply_eq_self,← smul_sub,real_inner_smul_left]


set_option maxHeartbeats 2200000 in
/-- Under the normalized density bound, the fixed-space solution is
exactly the same gradient as the one in the radial source estimates. -/
theorem sourceGradient_eq_unweightedMassGradient {ρ : Space → ℝ}
    (h₀ : 0 < ρ 0) (hm : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂(volume : Measure Space), |relativeDensity ρ x| ≤ 1/2)
    {q Y : SpatialL2} (hY : Y ∈ gradientSpace (volume : Measure Space))
    (hWeak : ∀ φ : ScalarTest, (∫ x, ρ x * ⟪Y x-q x,gradient φ x⟫) = 0) :
    (sourceGradient (densityCoefficient ρ hm hb) q).val = Y := by
  let a := densityCoefficient ρ hm hb
  let g := sourceGradient a q
  let p : gradientSpace (volume : Measure Space) := ⟨Y,hY⟩
  have hp : SolvesMassEquation ρ q (potentialOf p,Y) := by
    refine ⟨potentialOf_mem p,fun φ => ?_⟩
    have he : (fun x => ρ x * ⟪q x-Y x,gradient φ x⟫) =
        fun x => -(ρ x * ⟪Y x-q x,gradient φ x⟫) := by
      funext x
      rw [← neg_sub,inner_neg_left,mul_neg]
    rw [he,integral_neg,hWeak φ,neg_zero]
  have hg : SolvesMassEquation ρ q (potentialOf g,g.val) :=
    (solves_iff_physical h₀ hm hb q _).mp (normalized_solves (potentialOf_mem g))
  exact congrArg Prod.snd ((existsUnique_mass_equation h₀ hm hb q).unique hg hp)

end ChaplyginBlowup.Helmholtz

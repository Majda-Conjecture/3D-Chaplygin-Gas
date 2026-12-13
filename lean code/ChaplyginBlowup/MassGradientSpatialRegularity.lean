import ChaplyginBlowup.UnweightedMassVariational
import ChaplyginBlowup.FixedProjectionHighOrderOperators
import ChaplyginBlowup.SpatialWeakOperatorProduct

/-! The differentiated equation for the same actual mass-weighted gradient. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev Variational

set_option maxHeartbeats 5100000 in
theorem exists_massGradient_spatialWeakDerivatives (n : ℕ)
    {ρ : Space → ℝ} {c : ℝ}
    (hρ : MemLp ρ ∞ (volume : Measure Space)) (hc : 0 < c)
    (hcbd : ∀ᵐ x ∂(volume : Measure Space), c ≤ ρ x)
    (hAs : ∀ l : List Space, l.length ≤ n →
      MemLp (orderedDerivative l (densityOperator ρ)) ∞ (volume : Measure Space))
    (hCs : ∀ l : List Space, l.length < n →
      ContDiff ℝ 1 (orderedDerivative l (densityOperator ρ)) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (orderedDerivative l (densityOperator ρ)) x‖ ≤ D)
    (q : List Space → SpatialL2) (hq : HasSpatialWeakDerivativesTo n q) :
    let W := gradientSpace (volume : Measure Space)
    let B (l : List Space) : SpatialL2 →L[ℝ] SpatialL2 :=
      if hl : l.length ≤ n then spatialCoefficientL2 (hAs l hl) else 0
    ∃ u : List Space → SpatialL2, HasSpatialWeakDerivativesTo n u ∧
      (∀ φ : ScalarTest, ∫ x, ρ x * ⟪u [] x - q [] x,gradient φ x⟫ = 0) ∧
      ∀ l : List Space, l.length ≤ n →
        let G := B [] (q l) + spatialWeakCommutator B (fun k => q k - u k) l
        u l ∈ W ∧ W.starProjection (B [] (u l)) = W.starProjection G ∧
          c * ‖u l‖ ≤ ‖W.starProjection G‖ := by
  intro W B
  have hB (l : List Space) (hl : l.length ≤ n) : B l = spatialCoefficientL2 (hAs l hl) := dif_pos hl
  have hB₀ : B [] = spatialCoefficientL2 (densityOperator_memLp hρ) := hB [] (Nat.zero_le _)
  have hDiff (l : List Space) (hl : l.length < n) (e : Space) :
      ∃ D : ℝ, 0 ≤ D ∧ (∀ h ∈ Ioc (0 : ℝ) 1, ∀ u : SpatialL2,
        ‖spatialDifferenceCommutator e h (B l) u‖ ≤ D * ‖u‖) ∧
        ∀ u : SpatialL2, Tendsto (fun i => spatialDifferenceCommutator e (differenceStep i) (B l) u)
          atTop (𝓝 (B (e :: l) u)) := by
    obtain ⟨hA,D,hD,hDer⟩ := hCs l hl
    refine ⟨D * ‖e‖,mul_nonneg hD (norm_nonneg e),?_,?_⟩
    · rw [hB l hl.le]
      exact fun h _ z => spatialDifferenceCommutator_norm_le (hAs l hl.le) hA hD hDer e h z
    · rw [hB l hl.le,hB (e :: l) (show (e :: l).length ≤ n from hl)]
      exact fun z => spatialDifferenceCommutator_tendsto (hAs l hl.le) hA hD hDer e z
  let g (l : List Space) := B [] (q l) + spatialWeakCommutator B q l
  have hg : HasSpatialWeakDerivativesTo n g := hq.operatorProduct B (fun l hl e => by
    obtain ⟨_,_,_,hLim⟩ := hDiff l hl e
    exact hLim)
  obtain ⟨Y,hY,hEq,_,hMass,_⟩ := exists_unweightedMassGradientEquation hρ hc hcbd (q [])
  have hEq₀ : W.starProjection (B [] Y) = W.starProjection (g []) := by
    simpa only [g,spatialWeakCommutator_nil,add_zero,hB₀] using hEq
  have hCo : ∀ z ∈ W, c * ‖z‖^2 ≤ ⟪B [] z,z⟫ := by
    rw [hB₀]
    exact fun z _ => densityOperator_coercive hρ hcbd z
  obtain ⟨u,h₀,hu,hU⟩ := exists_fixedProjection_spatialWeakDerivatives_of_commutators
    n W gradientProjection_translate B hDiff hc hCo g hg hY hEq₀
  refine ⟨u,hu,by simpa only [h₀] using hMass,?_⟩
  intro l hl
  have hG : g l - spatialWeakCommutator B u l =
      B [] (q l) + spatialWeakCommutator B (fun k => q k - u k) l := by
    rw [spatialWeakCommutator_sub]
    exact add_sub_assoc _ _ _
  simpa only [hG] using hU l hl

end ChaplyginBlowup.Helmholtz

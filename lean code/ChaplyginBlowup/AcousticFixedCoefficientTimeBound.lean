import ChaplyginBlowup.ComplexCoefficientTimeJets
import ChaplyginBlowup.SpatialWordTimeControl

/-! The fixed logarithmic weight in the Jacobi source uses bounded
coefficient derivatives and does not require a spatial (L^2) norm
of the weight itself. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 14400000 in
theorem exists_boundedComplexCoefficient_timeJets_norm {T : ℝ} (m : ℕ)
    (a : ℝ → Space → ℂ) (ha : ∀ t, ContDiff ℝ ∞ (a t)) (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (a t) x‖ ≤ b l)
    (hma : ∀ l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space)))
    (hMem : ∀ t, MemLp (a t) ⊤ (volume : Measure Space))
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo m U)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hCoef : ∀ J : List (Fin 3), J.length ≤ m → b (J.map axis) ≤ B)
    (hNorm : ∀ J : List (Fin 3), J.length ≤ m → ‖U (J.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = scalarCoefficientL2 (hMem t) (U [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo m V ∧
      ∀ I : List (Fin 3), I.length ≤ m →
        ‖V (I.map axis)‖ ≤ ((2:ℝ)^I.length*(3:ℝ)^(I.length+1))*(B*M) := by
  obtain ⟨V,hV,hV₀,hDV⟩ := exists_complexCoefficient_timeJets m a ha b hb hma U hU
  refine ⟨V,hV₀,hDV,?_⟩
  let P := ContinuousLinearMap.mul ℝ ℂ
  let f (t : ℝ) (l : List Space) := orderedDerivative l (a t)
  have hf (t : ℝ) (l : List Space) : MemLp (f t l) ⊤ (volume : Measure Space) :=
    memLp_top_of_bound
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (ha t).contDiffOn)).continuous.aestronglyMeasurable
      (b l) (Eventually.of_forall (hb t l))
  let A (t : ℝ) (l : List Space) := spatialCoefficientL2 (P.comp_memLp' (hf t l))
  have hA (t : ℝ) (l : List Space) (u : SpatialL2) : A t l u = scalarCoefficientL2 (hf t l) u := by
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae (P.comp_memLp' (hf t l)) u,scalarCoefficientL2_ae (hf t l) u]
      with x h₁ h₂
    change A t l u x = P (f t l x) (u x) at h₁
    rw [h₁,h₂]
    rfl
  intro I hI
  apply norm_timeL2_orderedJetProduct_le_of_operatorBound A U (V (I.map axis)) I hB hM
  · exact Eventually.of_forall fun t J hJ => by
      apply spatialCoefficientL2_norm_le _ hB
      exact Eventually.of_forall fun x =>
        (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (f t (J.map axis) x)).trans
          ((hb t (J.map axis) x).trans (hCoef J (hJ.trans hI)))
  · exact fun J hJ => hNorm J (hJ.trans hI)
  · filter_upwards [hV (I.map axis)] with t h
    simpa only [orderedJetProduct,hA] using h

end ChaplyginBlowup.Sobolev

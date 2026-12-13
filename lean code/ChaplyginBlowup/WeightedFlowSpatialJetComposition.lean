import ChaplyginBlowup.WeightedFlowMeasure
import ChaplyginBlowup.DerivativeWeightLpComposition

/-! Apply the partition estimate to the actual spatial flow on the
weighted physical measure, retaining the same order-sixteen exponent. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

set_option maxHeartbeats 13000000 in
theorem weightedFlow_spatialJets_comp_of_map_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Space → Space} {f : Space → E} (hX : ContDiff ℝ ∞ X) (hf : ContDiff ℝ ∞ f)
    {μ : Measure Space} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Q A B D R S : ℝ}
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hMap : μ.map X ≤ ENNReal.ofReal Q • μ)
    (hXJet : ∀ j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j X x‖ ≤ D*weight j A R)
    (hfJet : ∀ j, eLpNorm (iteratedFDeriv ℝ j f) p μ ≤ ENNReal.ofReal (B*weight j A S))
    (m : ℕ) :
    eLpNorm (iteratedFDeriv ℝ m (f ∘ X)) p μ ≤
      ENNReal.ofReal ((Q^(1/p).toReal*B)*weight m A (R*(D*S+2)*Real.exp A)) := by
  let C := Q^(1/p).toReal
  have hC : 0 ≤ C := Real.rpow_nonneg hQ _
  have hCont (j : ℕ) : Continuous (iteratedFDeriv ℝ j f) :=
    hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  have hBound (j : ℕ) : eLpNorm (fun x => iteratedFDeriv ℝ j f (X x)) p μ ≤
      ENNReal.ofReal ((C*B)*weight j A S) := by
    let U := iteratedFDeriv ℝ j f
    have h₀ : eLpNorm U p (μ.map X) = eLpNorm (U ∘ X) p μ :=
      eLpNorm_map_measure (hCont j).aestronglyMeasurable hX.continuous.measurable.aemeasurable
    change eLpNorm (U ∘ X) p μ ≤ _
    rw [← h₀]
    calc
      _ ≤ eLpNorm U p (ENNReal.ofReal Q • μ) := eLpNorm_mono_measure U hMap
      _ ≤ (ENNReal.ofReal Q)^(1/p).toReal*eLpNorm U p μ := eLpNorm_smul_measure_le _ U p μ
      _ ≤ (ENNReal.ofReal Q)^(1/p).toReal*ENNReal.ofReal (B*weight j A S) :=
        mul_le_mul' le_rfl (hfJet j)
      _ = _ := by
        have he : ENNReal.ofReal C = (ENNReal.ofReal Q)^(1/p).toReal :=
          (ENNReal.ofReal_rpow_of_nonneg hQ (show (0:ℝ) ≤ (1/p).toReal from ENNReal.toReal_nonneg)).symm
        rw [← he,← ENNReal.ofReal_mul hC,mul_assoc]
  have h := eLpNorm_iteratedFDerivWithin_comp_le_weight
    (f := X) (g := f) (s := univ) (t := univ) uniqueDiffOn_univ uniqueDiffOn_univ
    (fun _ _ => mem_univ _) hX.contDiffOn hf.contDiffOn μ (Eventually.of_forall fun _ => mem_univ _)
    hp (fun _ => (1:ℝ)) hA (mul_nonneg hC hB) hD hR hS
    (fun j hj x _ => by simpa only [iteratedFDerivWithin_univ] using hXJet j hj x)
    (fun j => by
      simpa only [iteratedFDerivWithin_univ,one_smul,Function.comp_def] using
        ((hCont j).comp hX.continuous).aestronglyMeasurable (μ := μ))
    (fun j => by simpa only [iteratedFDerivWithin_univ,one_smul] using hBound j) m
  simpa only [iteratedFDerivWithin_univ,one_smul,C] using h

end ChaplyginBlowup.Acoustic

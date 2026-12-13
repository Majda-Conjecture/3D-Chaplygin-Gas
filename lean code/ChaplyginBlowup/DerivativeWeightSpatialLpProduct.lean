import ChaplyginBlowup.DerivativeWeightLpProduct

/-! The spatial product estimate on the whole physical space, with
one factor carrying the prescribed weight. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.DerivativeWeight

theorem eLpNorm_iteratedFDeriv_bilinear_le_weight
    {X E F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1)
    {f : X → E} {g : X → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (μ : Measure X) {p : ℝ≥0∞} (hp : 1 ≤ p) (χ : X → ℝ) (hχ : Continuous χ)
    {A R C D : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : ∀ m x, ‖iteratedFDeriv ℝ m f x‖ ≤ C*weight m A R)
    (hG : ∀ m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m g x) p μ ≤ ENNReal.ofReal (D*weight m A R))
    (m : ℕ) :
    eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x) p μ ≤
      ENNReal.ofReal (3*C*D*weight m A R) := by
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x => χ x • iteratedFDeriv ℝ n g x) μ :=
    (hχ.smul (hg.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))).aestronglyMeasurable
  have h := eLpNorm_iteratedFDerivWithin_bilinear_le_weight B uniqueDiffOn_univ
    hf.contDiffOn hg.contDiffOn μ (Eventually.of_forall fun _ => mem_univ _) hp χ hA hR hR hC hD
    (fun n x _ => by simpa only [iteratedFDerivWithin_univ] using hF n x)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hMeas n)
    (fun n => by simpa only [iteratedFDerivWithin_univ] using hG n) m
  simp only [iteratedFDerivWithin_univ,max_self] at h
  have hW : 0 ≤ weight m A R := by unfold weight; positivity
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 3)) hC) hD) hW

end ChaplyginBlowup.DerivativeWeight

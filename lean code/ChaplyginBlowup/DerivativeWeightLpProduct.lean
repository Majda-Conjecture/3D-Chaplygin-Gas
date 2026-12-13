import ChaplyginBlowup.DerivativeWeightProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! A weighted Lp product estimate with one factor in the uniform
derivative class. The weight stays on the same physical Lp factor. -/

noncomputable section

open Filter MeasureTheory Set Finset
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.DerivativeWeight

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 8400000 in
theorem eLpNorm_iteratedFDerivWithin_bilinear_le_weight
    (B : Y →L[ℝ] Z →L[ℝ] W) {f : X → Y} {g : X → Z} {O : Set X}
    (hO : UniqueDiffOn ℝ O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (μ : Measure X) (hμ : ∀ᵐ x ∂μ, x ∈ O) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (spatialWeight : X → ℝ)
    {A R S C D : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hS : 0 ≤ S) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : ∀ n x, x ∈ O → ‖iteratedFDerivWithin ℝ n f O x‖ ≤ C*weight n A R)
    (mG : ∀ n, AEStronglyMeasurable (fun x => spatialWeight x • iteratedFDerivWithin ℝ n g O x) μ)
    (hG : ∀ n, eLpNorm (fun x => spatialWeight x • iteratedFDerivWithin ℝ n g O x) p μ ≤
      ENNReal.ofReal (D*weight n A S)) (m : ℕ) :
    eLpNorm (fun x => spatialWeight x • iteratedFDerivWithin ℝ m (fun y => B (f y) (g y)) O x) p μ ≤
      ENNReal.ofReal (3*‖B‖*C*D*weight m A (max R S)) := by
  let k (j : ℕ) := ‖B‖*(m.choose j:ℝ)*C*weight j A R
  let H (j : ℕ) (x : X) := ‖spatialWeight x • iteratedFDerivWithin ℝ (m-j) g O x‖
  let F (j : ℕ) := k j • H j
  have hk (j : ℕ) : 0 ≤ k j := by dsimp only [k]; unfold weight; positivity
  have hWeight {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : 0 ≤ weight j A s := by
    unfold weight
    positivity
  have hDominated :
      eLpNorm (fun x => spatialWeight x • iteratedFDerivWithin ℝ m (fun y => B (f y) (g y)) O x) p μ ≤
      eLpNorm (∑ j ∈ range (m+1), F j) p μ := by
    apply eLpNorm_mono_ae_real
    filter_upwards [hμ] with x hx
    have hb := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hO hx
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
    rw [norm_smul,Finset.sum_apply]
    calc
      _ ≤ ‖spatialWeight x‖*(‖B‖*∑ j ∈ range (m+1), (m.choose j:ℝ)*‖iteratedFDerivWithin ℝ j f O x‖*
          ‖iteratedFDerivWithin ℝ (m-j) g O x‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ∑ j ∈ range (m+1), ‖spatialWeight x‖*(‖B‖*((m.choose j:ℝ)*‖iteratedFDerivWithin ℝ j f O x‖*
          ‖iteratedFDerivWithin ℝ (m-j) g O x‖)) := by simp only [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        let G := ‖iteratedFDerivWithin ℝ (m-j) g O x‖
        let a := (m.choose j:ℝ)
        have ha : 0 ≤ a := Nat.cast_nonneg (m.choose j)
        have hg₀ : 0 ≤ G := norm_nonneg _
        have h :
            ‖spatialWeight x‖*(‖B‖*(a*‖iteratedFDerivWithin ℝ j f O x‖*G)) ≤
              ‖spatialWeight x‖*(‖B‖*(a*(C*weight j A R)*G)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF j x hx) ha) hg₀) B.opNorm_nonneg)
            (norm_nonneg (spatialWeight x))
        refine h.trans_eq ?_
        simp only [F,H,k,a,G,Pi.smul_apply,smul_eq_mul,norm_smul]
        ring
  have hEach (j : ℕ) : eLpNorm (F j) p μ ≤ ENNReal.ofReal (k j*(D*weight (m-j) A S)) := by
    change eLpNorm (k j • H j) p μ ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (hk j),
      show H j = (fun x => ‖spatialWeight x • iteratedFDerivWithin ℝ (m-j) g O x‖) from rfl,
      eLpNorm_norm,ENNReal.ofReal_mul (hk j)]
    exact mul_le_mul' le_rfl (hG (m-j))
  refine hDominated.trans ((eLpNorm_sum_le (f := F) (s := range (m+1))
    (fun j _ => (mG (m-j)).norm.const_smul (k j)) hp).trans ?_)
  have h0 (j : ℕ) : 0 ≤ k j*(D*weight (m-j) A S) := mul_nonneg (hk j) (mul_nonneg hD (hWeight hS _))
  calc
    _ ≤ ∑ j ∈ range (m+1), ENNReal.ofReal (k j*(D*weight (m-j) A S)) :=
      Finset.sum_le_sum fun j _ => hEach j
    _ = ENNReal.ofReal (∑ j ∈ range (m+1), k j*(D*weight (m-j) A S)) :=
      (ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      let M := ‖B‖*C*D*weight m A (max R S)
      have hM : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg B.opNorm_nonneg hC) hD)
        (hWeight (hR.trans (le_max_left _ _)) _)
      calc
        _ ≤ ∑ j ∈ range (m+1), M*(m.choose j:ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro j hj
          have h := choose_mul_weights_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
            hA hR hS (le_max_left _ _) (le_max_right _ _)
          convert mul_le_mul_of_nonneg_left h (show 0 ≤ ‖B‖*C*D by positivity) using 1 <;>
            simp only [k,M] <;> ring
        _ = M*(∑ j ∈ range (m+1), (m.choose j:ℝ)⁻¹) := by rw [Finset.mul_sum]
        _ ≤ M*3 := mul_le_mul_of_nonneg_left (sum_inv_choose_le_three m) hM
        _ = _ := by dsimp only [M]; ring

end ChaplyginBlowup.DerivativeWeight

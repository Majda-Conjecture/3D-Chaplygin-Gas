import ChaplyginBlowup.SobolevDyadicTaylorSum

/-! The real-order bound passes from the finite Taylor sums to their
physical L² limit, using the same finite sets of output bands. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped Topology FourierTransform

namespace ChaplyginBlowup.Sobolev

private theorem continuous_fourierBand (k : ℕ) : Continuous (fourierBand k) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have diff : fourierBand k (u-v) = fourierBand k u-fourierBand k v := by
    apply eq_sub_of_add_eq
    rw [← fourierBand_add,sub_add_cancel]
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul,diff] using norm_fourierBand_le k (u-v)

theorem exists_weightedTransform_of_dyadic_sums_tendsto
    {s : ℝ} (m : ℕ) (hs : 0 < s) (hsm : s < (m:ℝ))
    {B : ℝ} (hB : 0 ≤ B) (term high : ℕ → SpatialL2) (size : ℕ → ℝ)
    (hSize : ∀ j, 0 ≤ size j) (hHigh : ∀ j, IsWeightedTransform m (term j) (high j))
    (zeroth : ∀ j, ‖term j‖ ≤ size j)
    (integer : ∀ j, ‖high j‖ ≤ (2:ℝ)^((m:ℝ)*(j:ℝ))*size j)
    (energy : ∀ N, (∑ j ∈ Finset.range N, ((2:ℝ)^(s*(j:ℝ))*size j)^2) ≤ B^2)
    (u : SpatialL2) (limit : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, term j) atTop (𝓝 u)) :
    let C := (1-(2:ℝ)^(s-m))⁻¹+(1-(2:ℝ)^(-s))⁻¹
    ∃ g : SpatialL2, IsWeightedTransform s u g ∧ ‖g‖ ≤ (2:ℝ)^(2*s)*C*B := by
  intro C
  let prefixSum (N : ℕ) := ∑ j ∈ Finset.range N, term j
  let M := ((2:ℝ)^s*C)*B
  have finite (N : ℕ) : ∃ g : SpatialL2, IsWeightedTransform s (prefixSum N) g ∧ ‖g‖ ≤ M :=
    exists_weightedTransform_finset_sum_of_dyadic_bounds (Finset.range N) m hs hsm hB term high size
      (fun j _ => hSize j) (fun j _ => hHigh j) (fun j _ => zeroth j) (fun j _ => integer j) (energy N)
  choose G hG hNorm using finite
  have hM : 0 ≤ M := (norm_nonneg (G 0)).trans (hNorm 0)
  have sums (J : Finset ℕ) : (∑ j ∈ J, ((2:ℝ)^(s*(j:ℝ))*‖fourierBand j u‖)^2) ≤ M^2 := by
    have hsum : Continuous (fun v : SpatialL2 => ∑ j ∈ J, ((2:ℝ)^(s*(j:ℝ))*‖fourierBand j v‖)^2) :=
      continuous_finsetSum _ fun j _ => (((continuous_fourierBand j).norm).const_mul _).pow 2
    refine le_of_tendsto ((hsum.tendsto u).comp limit) (Eventually.of_forall fun N => ?_)
    exact (sum_fourierBand_norm_sq_le_of_weightedTransform hs.le (hG N) J).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hNorm N) 2)
  obtain ⟨J,hJ,hCap⟩ := exists_weightedTransform_of_fourierBand_sum hs.le hM u sums
  refine ⟨J,hJ,hCap.trans_eq ?_⟩
  dsimp only [M]
  rw [← mul_assoc,← mul_assoc,← Real.rpow_add (by norm_num),← two_mul]

end ChaplyginBlowup.Sobolev

import ChaplyginBlowup.SobolevTaylorBandOverlap
import ChaplyginBlowup.SobolevTrajectory
import Mathlib.Analysis.Real.Pi.Bounds

/-! The input square sum in Taylor's proof is a Plancherel bound for
the actual difference of consecutive smooth low-passes. -/

noncomputable section

open MeasureTheory Finset
open scoped ENNReal FourierTransform SchwartzMap

namespace ChaplyginBlowup.Sobolev

private theorem l2_norm_sq_as_integral (u : SpatialL2) :
    ‖u‖^2 = ∫ ξ : Space, ‖u ξ‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem weightedSchwartz_norm_sq_eq (u : 𝓢(Space,ℂ)) (a : ℝ) :
    (a*‖u.toLp 2‖)^2 = ∫ ξ : Space, (a*‖(𝓕 u) ξ‖)^2 := by
  have hf := Lp.norm_fourier_eq (u.toLp 2)
  rw [SchwartzMap.toLp_fourier_eq] at hf
  let v : SpatialL2 := (𝓕 u).toLp 2
  calc
    _ = a^2*‖v‖^2 := by rw [← hf,mul_pow]
    _ = a^2*(∫ ξ : Space, ‖v ξ‖^2) := by rw [l2_norm_sq_as_integral]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(𝓕 u).coeFn_toLp 2 volume] with ξ hξ
      rw [show v ξ = (𝓕 u) ξ from hξ,mul_pow]

private theorem integrable_weightedSchwartz_norm_sq (u : 𝓢(Space,ℂ)) (a : ℝ) :
    Integrable (fun ξ : Space => (a*‖(𝓕 u) ξ‖)^2) volume := by
  have hf := (𝓕 u).memLp 2 (volume : Measure Space)
  have h := ((memLp_two_iff_integrable_sq_norm hf.1).mp hf).const_mul (a^2)
  simpa only [mul_pow] using h

private theorem norm_rpow_le_weight {s : ℝ} (hs : 0 ≤ s) (ξ : Space) : ‖ξ‖^s ≤ weight s ξ := by
  have hξ : ‖ξ‖ ≤ ‖(2*Real.pi) • ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [Real.pi_gt_three])
  have hSq : ‖ξ‖^2 ≤ 1+‖(2*Real.pi) • ξ‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hξ 2).trans (le_add_of_nonneg_left zero_le_one)
  have h := Real.rpow_le_rpow (sq_nonneg ‖ξ‖) hSq (div_nonneg hs zero_le_two)
  rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg ξ)] at h
  simpa only [Nat.cast_ofNat,show (2:ℝ)*(s/2) = s by ring,weight] using h

set_option maxHeartbeats 1500000 in
private theorem taylorDelta_pointwise_square_sum {s : ℝ} (hs : 0 ≤ s) (J : Finset ℕ)
    (f : 𝓢(Space,ℂ)) (ξ : Space) :
    (∑ j ∈ J, ((2:ℝ)^(s*(j:ℝ))*‖(𝓕 (taylorDelta j f)) ξ‖)^2) ≤
      2*(weight s ξ*‖(𝓕 f) ξ‖)^2 := by
  let W (j : ℕ) := (2:ℝ)^(s*(j:ℝ))
  have overlap (ξ : Space) :
      (∑ j ∈ J, (W j*‖(𝓕 (taylorDelta j f)) ξ‖)^2) ≤
        2*(weight s ξ*‖(𝓕 f) ξ‖)^2 := by
    have scale (j : ℕ) : W j = ((2:ℝ)^j)^s := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm (j:ℝ)]
    have hSymbols := sum_taylorDeltaSymbol_weight_sq_le hs J ξ
    have expBound := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg ξ) _) (norm_rpow_le_weight hs ξ) 2
    calc
      _ = (∑ j ∈ J, (((2:ℝ)^j)^s*‖taylorDeltaSymbol j ξ‖)^2)*‖(𝓕 f) ξ‖^2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [scale,fourier_taylorDelta,norm_mul]
        ring
      _ ≤ (2*(‖ξ‖^s)^2)*‖(𝓕 f) ξ‖^2 := mul_le_mul_of_nonneg_right hSymbols (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left expBound zero_le_two) (sq_nonneg _)
  exact overlap ξ

set_option maxHeartbeats 1500000 in
theorem sum_taylorDelta_l2_sq_le {s : ℝ} (hs : 0 ≤ s) (J : Finset ℕ)
    (f : 𝓢(Space,ℂ)) (g : SpatialL2) (hg : IsWeightedTransform s (f.toLp 2) g) :
    (∑ j ∈ J, ((2:ℝ)^(s*(j:ℝ))*‖(taylorDelta j f).toLp 2‖)^2) ≤ 2*‖g‖^2 := by
  let W (j : ℕ) := (2:ℝ)^(s*(j:ℝ))
  let F (j : ℕ) (ξ : Space) := (W j*‖(𝓕 (taylorDelta j f)) ξ‖)^2
  let H (ξ : Space) := 2*‖g ξ‖^2
  have hF (j : ℕ) : Integrable (F j) volume := integrable_weightedSchwartz_norm_sq (taylorDelta j f) (W j)
  have hH : Integrable H volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp g).1).mp (Lp.memLp g)).const_mul 2
  have hFourier : (𝓕 (f.toLp 2) : SpatialL2) =ᵐ[volume] (𝓕 f : 𝓢(Space,ℂ)) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 f).coeFn_toLp 2 volume
  have bound : ∀ᵐ ξ : Space, (∑ j ∈ J, F j ξ) ≤ H ξ := by
    filter_upwards [hg,hFourier] with ξ hG hRead
    have hNorm : ‖g ξ‖ = weight s ξ*‖(𝓕 f) ξ‖ := by
      have w₀ : 0 ≤ weight s ξ := by unfold weight; positivity
      rw [hG,hRead,norm_smul,Real.norm_of_nonneg w₀]
    dsimp only [H]
    rw [hNorm]
    exact taylorDelta_pointwise_square_sum hs J f ξ
  calc
    _ = ∑ j ∈ J, ∫ ξ : Space, F j ξ :=
      Finset.sum_congr rfl fun j _ => weightedSchwartz_norm_sq_eq (taylorDelta j f) (W j)
    _ = ∫ ξ : Space, ∑ j ∈ J, F j ξ := (integral_finsetSum J (fun j _ => hF j)).symm
    _ ≤ ∫ ξ : Space, H ξ := integral_mono_ae (integrable_finsetSum J (fun j _ => hF j)) hH bound
    _ = _ := by dsimp only [H]; rw [integral_const_mul,← l2_norm_sq_as_integral]

end ChaplyginBlowup.Sobolev

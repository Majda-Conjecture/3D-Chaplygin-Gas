import ChaplyginBlowup.AcousticTail
import ChaplyginBlowup.ExteriorCutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The compact-data reduction needs only integer derivative control.
A fixed smooth cutoff dilated to infinity converges in the actual L²
norm of each relevant spatial derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology ENNReal

namespace ChaplyginBlowup.Sobolev

open ChaplyginBlowup.Dyadic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem uniform_scaledCutoff_jets {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : Space,
      ‖iteratedFDeriv ℝ m (fun y : Space => χ (r⁻¹ • y)) x‖ ≤ C := by
  have hD : HasCompactSupport (iteratedFDeriv ℝ m χ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedFDeriv_subset m)
  have hm := ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl m
  obtain ⟨A,hA⟩ := hD.exists_bound_of_continuous (hχ.continuous_iteratedFDeriv hm)
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro r hr x
  let L := r⁻¹ • ContinuousLinearMap.id ℝ Space
  change ‖iteratedFDeriv ℝ m (χ ∘ L) x‖ ≤ max A 0
  rw [L.iteratedFDeriv_comp_right hχ x hm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ 1 := by
    have hpos : 0 < r := zero_lt_one.trans_le hr
    rw [show L = r⁻¹ • ContinuousLinearMap.id ℝ Space by rfl,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),norm_id,mul_one]
    exact (inv_le_one₀ hpos).2 hr
  have hL' : ∏ _ : Fin m, ‖L‖ ≤ 1 := by
    simp only [Finset.prod_const,Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc
    _ ≤ ‖iteratedFDeriv ℝ m χ (L x)‖ * 1 := mul_le_mul_of_nonneg_left hL' (norm_nonneg _)
    _ ≤ max A 0 := by rw [mul_one]; exact (hA _).trans (le_max_left _ _)

set_option maxHeartbeats 5600000 in
/-- Multiplication by a dilated cutoff has a derivative bound independent
of its radius. The support of the cutoff can move to infinity. -/
theorem scaledCutoff_jet_bound {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) (m : ℕ) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ {g : Space → E}, ContDiff ℝ ∞ g →
      ∀ r : ℝ, 1 ≤ r → ∀ x : Space,
      ‖iteratedFDeriv ℝ m (fun y : Space => χ (r⁻¹ • y) • g y) x‖ ≤
        ∑ i ∈ Finset.range (m+1), ((m.choose i : ℝ) * C i) * ‖iteratedFDeriv ℝ (m-i) g x‖ := by
  choose C hC hB using fun j => uniform_scaledCutoff_jets hχ hK j
  refine ⟨C,hC,?_⟩
  intro g hg r hr x
  have hχR : ContDiff ℝ ∞ (fun y : Space => χ (r⁻¹ • y)) :=
    hχ.comp (contDiff_id.const_smul _)
  have hm := ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl m
  apply (norm_iteratedFDeriv_smul_le hχR hg x (n := m) hm).trans
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB i r hr x) (by positivity)) (norm_nonneg _)

set_option maxHeartbeats 5800000 in
theorem scaledCutoff_jet_converges {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ)
    {a r₀ : ℝ} (hr₀ : 0 < r₀) (hLocal : ∀ x : Space, ‖x‖ < r₀ → χ x = a)
    {g : Space → E} (hg : ContDiff ℝ ∞ g)
    (hL2 : ∀ n : ℕ, MemLp (iteratedFDeriv ℝ n g) 2 (volume : Measure Space)) (m : ℕ) :
    Tendsto (fun k : ℕ => eLpNorm
      (fun x => iteratedFDeriv ℝ m (fun y : Space => χ (((k:ℝ)+1)⁻¹ • y) • g y) x -
        a • iteratedFDeriv ℝ m g x) 2 (volume : Measure Space)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := scaledCutoff_jet_bound hχ hK (E := E) m
  let R (k : ℕ) := (k : ℝ) + 1
  let χR (k : ℕ) (x : Space) := χ ((R k)⁻¹ • x)
  let D (x : Space) := (∑ i ∈ Finset.range (m+1), ((m.choose i:ℝ)*C i) *
    ‖iteratedFDeriv ℝ (m-i) g x‖) + |a| * ‖iteratedFDeriv ℝ m g x‖
  have hD : MemLp D 2 (volume : Measure Space) := by
    have hSum := memLp_finsetSum (Finset.range (m+1))
      (fun i _ => (hL2 (m-i)).norm.const_mul ((m.choose i:ℝ)*C i))
    exact hSum.add ((hL2 m).norm.const_mul _)
  have hD₀ (x : Space) : 0 ≤ D x := by
    dsimp only [D]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (by positivity) (hC i)) (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hχR (k : ℕ) : ContDiff ℝ ∞ (χR k) := hχ.comp (contDiff_id.const_smul _)
  have hm := ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl m
  apply Acoustic.l2_vanish_dominated (D := D)
  · intro k
    exact ((((hχR k).smul hg).continuous_iteratedFDeriv hm).sub
      ((hg.continuous_iteratedFDeriv hm).const_smul a)).aestronglyMeasurable
  · exact hD.eLpNorm_ne_top
  · intro k
    filter_upwards with x
    rw [Real.norm_of_nonneg (hD₀ x)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add
      (hBound hg (R k) (by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) k]) x) le_rfl
  · filter_upwards with x
    obtain ⟨N,hN⟩ := exists_nat_gt (‖x‖ / r₀)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hR : 0 < R k := by dsimp only [R]; positivity
    have hNR : (N:ℝ) ≤ R k := by dsimp only [R]; exact (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)
    have hX : ‖(R k)⁻¹ • x‖ < r₀ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),inv_mul_eq_div]
      exact (div_lt_iff₀ hR).2 (by
        have := (div_lt_iff₀ hr₀).1 (hN.trans_le hNR)
        linarith only [this])
    have hXev : ∀ᶠ y : Space in 𝓝 x, ‖(R k)⁻¹ • y‖ < r₀ :=
      ((continuous_id.const_smul (R k)⁻¹).norm.continuousAt.eventually_lt continuousAt_const hX)
    have hE : (fun y => χR k y • g y) =ᶠ[𝓝 x] fun y => a • g y :=
      hXev.mono fun y hy => congrArg (fun z : ℝ => z • g y) (hLocal _ hy)
    have h := (hE.iteratedFDeriv ℝ m).eq_of_nhds
    rw [iteratedFDeriv_const_smul_apply' (hg.of_le hm).contDiffAt] at h
    change iteratedFDeriv ℝ m (fun y => χR k y • g y) x - a • iteratedFDeriv ℝ m g x = 0
    rw [h,sub_self]

open Acoustic

private theorem outerCutoff_dilate (r s : ℝ) (x : Space) :
    outerCutoff (r*s) x = outerCutoff s (r⁻¹ • x) := by
  have hScale : (4 * (r*s))⁻¹ = (4*s)⁻¹ * r⁻¹ := by
    rw [show 4 * (r*s) = (4*s)*r by ring, mul_inv_rev, mul_comm]
  simp only [outerCutoff,cutoffScale,smul_smul,hScale]

/-- Exact initial cutoff in Section 7, in integer derivative norms. -/
theorem reference_cutoff_jets_converge {g : Space → E} (hg : ContDiff ℝ ∞ g)
    (hg₂ : ∀ m, MemLp (iteratedFDeriv ℝ m g) 2 (volume : Measure Space)) (m : ℕ) :
    Tendsto (fun k : ℕ => eLpNorm
      (fun x => iteratedFDeriv ℝ m (fun y : Space => outerCutoff ((k:ℝ)+1) y • g y) x -
        iteratedFDeriv ℝ m g x) 2 (volume : Measure Space)) atTop (𝓝 0) := by
  have h := scaledCutoff_jet_converges (outerCutoff_smooth 1) (outerCutoff_compact one_pos)
    one_pos (fun x hx => outerCutoff_inner one_pos hx.le) hg hg₂ m
  have he (r : ℝ) (x : Space) : outerCutoff 1 (r⁻¹ • x) = outerCutoff r x := by
    rw [← outerCutoff_dilate,mul_one]
  simpa only [he,one_smul] using h

/-- The exterior initial perturbation tends to zero in each integer
derivative norm with the same two cutoffs as in the manuscript. -/
theorem exterior_cutoff_jets_vanish {g : Space → E} (hg : ContDiff ℝ ∞ g)
    (hg₂ : ∀ m, MemLp (iteratedFDeriv ℝ m g) 2 (volume : Measure Space)) (m : ℕ) :
    Tendsto (fun k : ℕ => eLpNorm
      (iteratedFDeriv ℝ m (fun y : Space =>
        ((1-outerCutoff (((k:ℝ)+1)/8) y) * outerCutoff ((k:ℝ)+1) y) • g y))
      2 (volume : Measure Space)) atTop (𝓝 0) := by
  let χ (y : Space) := (1-outerCutoff (1/8) y) * outerCutoff 1 y
  have hχ : ContDiff ℝ ∞ χ := (contDiff_const.sub (outerCutoff_smooth _)).mul (outerCutoff_smooth _)
  have hχK : HasCompactSupport χ :=
    (outerCutoff_compact one_pos).of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  have hχZ (y : Space) (hy : ‖y‖ < (1:ℝ)/8) : χ y = 0 := by
    simp only [χ,outerCutoff_inner (by norm_num : 0 < (1:ℝ)/8) hy.le,sub_self,zero_mul]
  have h := scaledCutoff_jet_converges hχ hχK (show (0:ℝ)<1/8 by norm_num) hχZ hg hg₂ m
  have he (r : ℝ) (y : Space) :
      χ (r⁻¹ • y) = (1-outerCutoff (r/8) y) * outerCutoff r y := by
    simp only [χ,← outerCutoff_dilate,mul_one,mul_one_div]
  simpa only [he,zero_smul,sub_zero] using h

end ChaplyginBlowup.Sobolev

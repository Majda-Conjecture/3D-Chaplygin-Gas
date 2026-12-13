import ChaplyginBlowup.ScaledCutoffJets

/-! The existing scaled-cutoff convergence with the weighted spatial
measure retained. Its pointwise derivative bound is unchanged. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology ENNReal

namespace ChaplyginBlowup.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 5800000 in
theorem scaledCutoff_jet_converges_measure {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ)
    {a r₀ : ℝ} (hr₀ : 0 < r₀) (hLocal : ∀ x : Space, ‖x‖ < r₀ → χ x = a)
    (μ : Measure Space) {g : Space → E} (hg : ContDiff ℝ ∞ g)
    (hL2 : ∀ n : ℕ, MemLp (iteratedFDeriv ℝ n g) 2 μ) (m : ℕ) :
    Tendsto (fun k : ℕ => eLpNorm
      (fun x => iteratedFDeriv ℝ m (fun y : Space => χ (((k:ℝ)+1)⁻¹ • y) • g y) x -
        a • iteratedFDeriv ℝ m g x) 2 μ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := scaledCutoff_jet_bound hχ hK (E := E) m
  let R (k : ℕ) := (k : ℝ) + 1
  let χR (k : ℕ) (x : Space) := χ ((R k)⁻¹ • x)
  let D (x : Space) := (∑ i ∈ Finset.range (m+1), ((m.choose i:ℝ)*C i) *
    ‖iteratedFDeriv ℝ (m-i) g x‖) + |a| * ‖iteratedFDeriv ℝ m g x‖
  have hD : MemLp D 2 μ := by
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

theorem reference_cutoff_jets_converge_measure (μ : Measure Space)
    {g : Space → E} (hg : ContDiff ℝ ∞ g)
    (hg₂ : ∀ m, MemLp (iteratedFDeriv ℝ m g) 2 μ) (m : ℕ) :
    Tendsto (fun k : ℕ => eLpNorm
      (fun x => iteratedFDeriv ℝ m (fun y : Space => Acoustic.outerCutoff ((k:ℝ)+1) y • g y) x -
        iteratedFDeriv ℝ m g x) 2 μ) atTop (𝓝 0) := by
  have h := scaledCutoff_jet_converges_measure
    (Acoustic.outerCutoff_smooth 1) (Acoustic.outerCutoff_compact one_pos)
    one_pos (fun x hx => Acoustic.outerCutoff_inner one_pos hx.le) μ hg hg₂ m
  have he (r : ℝ) (x : Space) : Acoustic.outerCutoff 1 (r⁻¹ • x) = Acoustic.outerCutoff r x := by
    simp only [Acoustic.outerCutoff,Acoustic.cutoffScale,smul_smul,mul_one,mul_inv_rev]
    rw [mul_comm (4:ℝ)⁻¹ r⁻¹]
  simpa only [he,one_smul] using h

theorem eventually_cutoff_eq_germ (g : Space → E) (x : Space) :
    ∀ᶠ k : ℕ in atTop, (fun y => Acoustic.outerCutoff ((k:ℝ)+1) y • g y) =ᶠ[𝓝 x] g := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with k hk
  have h0 : ‖x‖ < (k:ℝ)+1 :=
    hN.trans_le ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one))
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const h0] with y hy
  rw [Acoustic.outerCutoff_inner (by positivity) hy.le,one_smul]

end ChaplyginBlowup.Sobolev

import ChaplyginBlowup.AcousticFiniteTimeSourceApproximation

/-! Match the uniform time L² budget of the continuous Friedrichs sources
to the original sum of finite derivative norms. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5800000 in
/-- One common scalar normalization keeps the actual derivative relations
and bounds the approximating source by the original finite word budget. -/
theorem exists_acousticFinite_timeSourceApproximation_norm_le {T : ℝ} (m : ℕ)
    (src : List Space → TimeL2 T EnergySpace) (hs : HasTimeL2SpatialWeakDerivativesTo m src) :
    ∃ (F : ℕ → List Space → ℝ → EnergySpace)
      (hFc : ∀ n (a : AcousticCoordinateWord m), ContinuousOn (F n a.directions) (Icc 0 T)),
      (∀ n t, HasSpatialWeakDerivativesTo m (fun l => F n l t)) ∧
      (∀ a : AcousticCoordinateWord m,
        Tendsto (fun n => continuousTimeL2 (hFc n a)) atTop (𝓝 (src a.directions))) ∧
      ∀ n, (∑ a : AcousticCoordinateWord m, ‖continuousTimeL2 (hFc n a)‖) ≤
        ∑ a : AcousticCoordinateWord m, ‖src a.directions‖ := by
  let W := AcousticCoordinateWord m
  obtain ⟨F,hFc,hFw,hFl,_⟩ := exists_acousticFinite_timeSourceApproximation m src hs
  let M := ∑ a : W, ‖src a.directions‖
  let B (n : ℕ) := ∑ a : W, ‖continuousTimeL2 (hFc n a)‖
  let r (n : ℕ) := M / max M (B n)
  have hM : 0 ≤ M := sum_nonneg fun _ _ => norm_nonneg _
  have hB (n : ℕ) : 0 ≤ B n := sum_nonneg fun _ _ => norm_nonneg _
  have hr (n : ℕ) : 0 ≤ r n := div_nonneg hM ((hB n).trans (le_max_right _ _))
  let G (n : ℕ) (l : List Space) (t : ℝ) := r n • F n l t
  have hGc (n : ℕ) (a : W) : ContinuousOn (G n a.directions) (Icc 0 T) := (hFc n a).const_smul (r n)
  have hLp (n : ℕ) (a : W) : continuousTimeL2 (hGc n a) = r n • continuousTimeL2 (hFc n a) := by
    apply Lp.ext
    filter_upwards [continuousTimeL2_ae (hGc n a),continuousTimeL2_ae (hFc n a),
      Lp.coeFn_smul (r n) (continuousTimeL2 (hFc n a))] with t h₁ h₂ h₃
    change (continuousTimeL2 (hGc n a)) t = G n a.directions t at h₁
    change (continuousTimeL2 (hFc n a)) t = F n a.directions t at h₂
    change (r n • continuousTimeL2 (hFc n a)) t = r n • (continuousTimeL2 (hFc n a)) t at h₃
    rw [h₁,h₃,h₂]
  refine ⟨G,hGc,?_,?_,?_⟩
  · intro n t l e hl φ
    have h := hFw n t l e hl φ
    simp only [G,real_inner_smul_left,h,mul_neg]
  · intro a
    by_cases hzero : M = 0
    · have ha : ‖src a.directions‖ ≤ M := Finset.single_le_sum (f := fun b : W => ‖src b.directions‖)
        (fun _ _ => norm_nonneg _) (mem_univ a)
      have hSrc : src a.directions = 0 := norm_eq_zero.mp (le_antisymm (hzero ▸ ha) (norm_nonneg _))
      simp only [hLp,r,hzero,zero_div,zero_smul,hSrc]
      exact tendsto_const_nhds
    · have hBlim : Tendsto B atTop (𝓝 M) := tendsto_finsetSum univ fun b _ => (hFl b).norm
      have hConst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
      have hrl : Tendsto r atTop (𝓝 (1:ℝ)) := by
        have hD : Tendsto (fun n => max M (B n)) atTop (𝓝 M) := by
          simpa only [max_self] using hConst.max hBlim
        simpa only [Pi.div_def,div_self hzero] using hConst.div hD hzero
      simpa only [hLp,one_smul] using hrl.smul (hFl a)
  · intro n
    simp only [hLp,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr n),← mul_sum]
    change r n * B n ≤ M
    by_cases h : 0 < max M (B n)
    · change M / max M (B n) * B n ≤ M
      rw [div_mul_eq_mul_div,div_le_iff₀ h]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM
    · have hBn : B n = 0 := le_antisymm ((le_max_right _ _).trans (le_of_not_gt h)) (hB n)
      simpa only [hBn,mul_zero] using hM

end ChaplyginBlowup.Acoustic

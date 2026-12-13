import ChaplyginBlowup.HomogeneousAgmonWeights

/-! The Fourier split depends only on the two homogeneous \(L^2\)
weights. Optimizing the radius gives the product of their square roots. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Sobolev

local notation "μ" => (volume : Measure Space)

private theorem integral_mul_le_lpNorm_two {f g : Space → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x, f x*g x) ≤ lpNorm f 2 μ*lpNorm g 2 μ := by
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hf₀) (Eventually.of_forall hg₀) hf' hg'
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.1]
  norm_num only [ENNReal.toReal_ofNat]
  simpa only [Real.norm_of_nonneg (hf₀ _),Real.norm_of_nonneg (hg₀ _)] using h

set_option maxHeartbeats 9000000 in
theorem agmon_fourierSplit_integral {f : Space → ℂ} (hf : AEStronglyMeasurable f μ)
    (h₁ : MemLp (fun ξ => ‖ξ‖*‖f ξ‖) 2 μ)
    (h₂ : MemLp (fun ξ => ‖ξ‖^2*‖f ξ‖) 2 μ) {R : ℝ} (hR : 0 < R) :
    Integrable f μ ∧
      (∫ ξ, ‖f ξ‖) ≤ Real.sqrt agmonSphereCost*
        (Real.sqrt R*lpNorm (fun ξ => ‖ξ‖*‖f ξ‖) 2 μ+
         Real.sqrt R⁻¹*lpNorm (fun ξ => ‖ξ‖^2*‖f ξ‖) 2 μ) := by
  let u (ξ : Space) := ‖ξ‖*‖f ξ‖
  let v (ξ : Space) := ‖ξ‖^2*‖f ξ‖
  let L := agmonLowWeight R
  let H := agmonHighWeight R
  obtain ⟨hL,hLN⟩ := agmonLowWeight_l2 hR
  obtain ⟨hH,hHN⟩ := agmonHighWeight_l2 hR
  have hL₀ (ξ : Space) : 0 ≤ L ξ := by
    by_cases h : ‖ξ‖ < R
    · simpa only [L,agmonLowWeight,indicator_of_mem (show ‖ξ‖ ∈ Iio R from h)] using
        inv_nonneg.mpr (norm_nonneg ξ)
    · simp only [L,agmonLowWeight,indicator_of_notMem (show ‖ξ‖ ∉ Iio R from h),le_refl]
  have hH₀ (ξ : Space) : 0 ≤ H ξ := by
    by_cases h : R ≤ ‖ξ‖
    · simpa only [H,agmonHighWeight,indicator_of_mem (show ‖ξ‖ ∈ Ici R from h)] using
        inv_nonneg.mpr (sq_nonneg ‖ξ‖)
    · simp only [H,agmonHighWeight,indicator_of_notMem (show ‖ξ‖ ∉ Ici R from h),le_refl]
  have hf₀ : ∀ᵐ ξ ∂μ, ξ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (0:Space) : μ {0} = 0)
  have he : (fun ξ => ‖f ξ‖) =ᵐ[μ] fun ξ => L ξ*u ξ+H ξ*v ξ := by
    filter_upwards [hf₀] with ξ hξ
    have hx : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    by_cases hb : ‖ξ‖ < R
    · have hb' : ‖ξ‖ ∉ Ici R := not_le_of_gt hb
      simp only [L,agmonLowWeight,indicator_of_mem (show ‖ξ‖ ∈ Iio R from hb),
        H,agmonHighWeight,indicator_of_notMem hb',zero_mul,add_zero,u,← mul_assoc,inv_mul_cancel₀ hx,one_mul]
    · have hb' : ‖ξ‖ ∈ Ici R := le_of_not_gt hb
      simp only [L,agmonLowWeight,indicator_of_notMem (show ‖ξ‖ ∉ Iio R from hb),
        H,agmonHighWeight,indicator_of_mem hb',zero_mul,zero_add,v,← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 hx),one_mul]
  have hU : Integrable (fun ξ => L ξ*u ξ) μ := hL.integrable_mul h₁
  have hV : Integrable (fun ξ => H ξ*v ξ) μ := hH.integrable_mul h₂
  refine ⟨(integrable_norm_iff hf).mp ((hU.add hV).congr he.symm),?_⟩
  rw [integral_congr_ae he,integral_add hU hV]
  have hN₁ : lpNorm L 2 μ = Real.sqrt agmonSphereCost*Real.sqrt R := by
    rw [← Real.sqrt_sq (lpNorm_nonneg : 0 ≤ lpNorm L 2 μ),show (lpNorm L 2 μ)^2 = _ from hLN,
      Real.sqrt_mul agmonSphereCost_nonneg]
  have hN₂ : lpNorm H 2 μ = Real.sqrt agmonSphereCost*Real.sqrt R⁻¹ := by
    rw [← Real.sqrt_sq (lpNorm_nonneg : 0 ≤ lpNorm H 2 μ),show (lpNorm H 2 μ)^2 = _ from hHN,
      Real.sqrt_mul agmonSphereCost_nonneg]
  have hA := integral_mul_le_lpNorm_two hL h₁ hL₀ (fun x => mul_nonneg (norm_nonneg x) (norm_nonneg (f x)))
  have hB := integral_mul_le_lpNorm_two hH h₂ hH₀ (fun x => mul_nonneg (sq_nonneg _) (norm_nonneg (f x)))
  exact (add_le_add hA hB).trans_eq (by rw [hN₁,hN₂] <;> ring)

set_option maxHeartbeats 9800000 in
theorem agmon_fourierSplit_optimized {f : Space → ℂ} (hf : AEStronglyMeasurable f μ)
    (h₁ : MemLp (fun ξ => ‖ξ‖*‖f ξ‖) 2 μ)
    (h₂ : MemLp (fun ξ => ‖ξ‖^2*‖f ξ‖) 2 μ) :
    Integrable f μ ∧
      (∫ ξ, ‖f ξ‖) ≤ 2*Real.sqrt agmonSphereCost*
        Real.sqrt (lpNorm (fun ξ => ‖ξ‖*‖f ξ‖) 2 μ*lpNorm (fun ξ => ‖ξ‖^2*‖f ξ‖) 2 μ) := by
  refine ⟨(agmon_fourierSplit_integral hf h₁ h₂ zero_lt_one).1,?_⟩
  let A := lpNorm (fun ξ => ‖ξ‖*‖f ξ‖) 2 μ
  let B := lpNorm (fun ξ => ‖ξ‖^2*‖f ξ‖) 2 μ
  have hA : 0 ≤ A := lpNorm_nonneg
  have hB : 0 ≤ B := lpNorm_nonneg
  let M (δ : ℝ) := 2*Real.sqrt agmonSphereCost*Real.sqrt ((A+δ)*(B+δ))
  have hM : Continuous M := by dsimp only [M]; fun_prop
  have hL : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 (M 0)) := hM.continuousAt.continuousWithinAt
  have hBound (δ : ℝ) (hδ : 0 < δ) : (∫ ξ, ‖f ξ‖) ≤ M δ := by
    let a := A+δ
    let b := B+δ
    have ha : 0 < a := add_pos_of_nonneg_of_pos hA hδ
    have hb : 0 < b := add_pos_of_nonneg_of_pos hB hδ
    let R := b/a
    have hR : 0 < R := div_pos hb ha
    have hFirst : Real.sqrt R*a = Real.sqrt (a*b) := calc
      _ = Real.sqrt R*Real.sqrt (a^2) := congrArg (Real.sqrt R * ·) (Real.sqrt_sq ha.le).symm
      _ = Real.sqrt (R*a^2) := (Real.sqrt_mul hR.le _).symm
      _ = _ := congrArg Real.sqrt (by dsimp only [R]; field_simp [ha.ne'] <;> ring)
    have hSecond : Real.sqrt R⁻¹*b = Real.sqrt (a*b) := calc
      _ = Real.sqrt R⁻¹*Real.sqrt (b^2) := congrArg (Real.sqrt R⁻¹ * ·) (Real.sqrt_sq hb.le).symm
      _ = Real.sqrt (R⁻¹*b^2) := (Real.sqrt_mul (inv_nonneg.mpr hR.le) _).symm
      _ = _ := congrArg Real.sqrt (by dsimp only [R]; field_simp [ha.ne',hb.ne'] <;> ring)
    calc
      _ ≤ Real.sqrt agmonSphereCost*(Real.sqrt R*A+Real.sqrt R⁻¹*B) :=
        (agmon_fourierSplit_integral hf h₁ h₂ hR).2
      _ ≤ Real.sqrt agmonSphereCost*(Real.sqrt R*a+Real.sqrt R⁻¹*b) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)
      _ = _ := by rw [hFirst,hSecond]; dsimp only [M,a,b]; ring
  have hEventually : ∀ᶠ δ in 𝓝[>] (0:ℝ), (∫ ξ, ‖f ξ‖) ≤ M δ := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with δ hδ
    exact hBound δ hδ
  simpa only [M,add_zero] using ge_of_tendsto hL hEventually

end ChaplyginBlowup.Sobolev

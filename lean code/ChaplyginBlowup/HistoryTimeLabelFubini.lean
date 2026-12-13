import ChaplyginBlowup.L2SliceIntegralNorm

/-! The historical time norm is taken for each label before applying the
spatial estimate. Fubini controls its weighted label norm by the uniform
bound on the genuine spatial slices, with only the square-root duration. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [SFinite ν] [IsSeparable μ] [IsSeparable ν]

set_option maxHeartbeats 3400000 in
theorem lpNorm_timeSlices_le_of_spatialSlices_le {F : α × β → E} (hF : MemLp F 2 (μ.prod ν))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ᵐ t ∂μ, lpNorm (fun y => F (t,y)) 2 ν ≤ M) :
    MemLp (fun y => lpNorm (fun t => F (t,y)) 2 μ) 2 ν ∧
      lpNorm (fun y => lpNorm (fun t => F (t,y)) 2 μ) 2 ν ≤ Real.sqrt (μ.real univ)*M := by
  let G (z : β × α) := F z.swap
  have hG : MemLp G 2 (ν.prod μ) := hF.comp_measurePreserving
    (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  obtain ⟨hSpatial,hSpatialEnergy⟩ := l2Slice_energy hF
  obtain ⟨hTime,hTimeEnergy⟩ := l2Slice_energy hG
  let q (y : β) := lpNorm (fun t => F (t,y)) 2 μ
  have hqEq : (fun y => ‖l2Slice μ G y‖) =ᵐ[ν] q := by
    filter_upwards [l2Slice_ae hG,hG.1.prodMk_left] with y hy hm
    change ‖l2Slice μ G y‖ = lpNorm (fun t => G (y,t)) 2 μ
    rw [Lp.norm_def,eLpNorm_congr_ae hy,toReal_eLpNorm hm]
  have hq : MemLp q 2 ν := (memLp_congr_ae hqEq).mp hTime.norm
  have hqNorm : (lpNorm q 2 ν)^2 = ∫ y, q y^2 ∂ν := by
    have h := Lp.norm_toLp (f := q) hq
    rw [toReal_eLpNorm hq.1] at h
    rw [← h,← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp] with y hy
    rw [hy,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hqEnergy : (∫ y, q y^2 ∂ν) = ∫ t, ‖l2Slice ν F t‖^2 ∂μ := by
    calc
      _ = ∫ y, ‖l2Slice μ G y‖^2 ∂ν :=
        integral_congr_ae (hqEq.symm.mono fun _ h => congrArg (fun b : ℝ => b^2) h)
      _ = ∫ z, ‖F z‖^2 ∂μ.prod ν := hTimeEnergy.trans
        (integral_prod_swap (μ := μ) (ν := ν) (fun z : α × β => ‖F z‖^2))
      _ = _ := hSpatialEnergy.symm
  have hEnergy : (∫ t, ‖l2Slice ν F t‖^2 ∂μ) ≤ μ.real univ*M^2 := by
    have hSq := (memLp_two_iff_integrable_sq_norm hSpatial.1).mp hSpatial
    calc
      _ ≤ ∫ _ : α, M^2 ∂μ := by
        apply integral_mono_ae hSq (integrable_const _)
        filter_upwards [hBound,ae_norm_l2Slice_eq_lpNorm hF] with t h₁ h₂
        exact (sq_le_sq₀ (norm_nonneg _) hM).mpr (h₂.trans_le h₁)
      _ = _ := by rw [integral_const,smul_eq_mul]
  refine ⟨hq,?_⟩
  apply (sq_le_sq₀ (lpNorm_nonneg : 0 ≤ lpNorm q 2 ν)
    (mul_nonneg (Real.sqrt_nonneg _) hM)).mp
  rw [hqNorm,hqEnergy,mul_pow,Real.sq_sqrt (by positivity)]
  exact hEnergy

end ChaplyginBlowup

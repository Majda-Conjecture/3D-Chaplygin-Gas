import ChaplyginBlowup.L2BochnerPairing
import ChaplyginBlowup.OpenAIGeometry.LpParameterIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! An L¹-in-time estimate for integrating genuine spatial L² slices.
Testing against the actual integral is the Hilbert-space version of the
Minkowski estimate used in the forced Euler formalization. It preserves
the time-dependent norm needed by the Chaplygin flow estimate. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [SFinite ν] [IsSeparable ν]

theorem ae_norm_l2Slice_eq_lpNorm {F : α × β → E} (hF : MemLp F 2 (μ.prod ν)) :
    (fun t => ‖l2Slice ν F t‖) =ᵐ[μ] fun t => lpNorm (fun x => F (t,x)) 2 ν := by
  filter_upwards [l2Slice_ae hF,hF.1.prodMk_left] with t ht hm
  rw [Lp.norm_def, eLpNorm_congr_ae ht, toReal_eLpNorm hm]

theorem integrable_lpNorm_l2Slice {F : α × β → E} (hF : MemLp F 2 (μ.prod ν)) :
    Integrable (fun t => lpNorm (fun x => F (t,x)) 2 ν) μ :=
  ((memLp_one_iff_integrable.mp ((l2Slice_energy hF).1.mono_exponent (by norm_num))).norm).congr
    (ae_norm_l2Slice_eq_lpNorm hF)

set_option maxHeartbeats 6300000 in
theorem lpNorm_integral_le_integral_sliceNorm {F : α × β → E}
    (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (fun x => ∫ t, F (t,x) ∂μ) 2 ν ∧
      lpNorm (fun x => ∫ t, F (t,x) ∂μ) 2 ν ≤ ∫ t, lpNorm (fun x => F (t,x)) 2 ν ∂μ := by
  let Q (x : β) := ∫ t, F (t,x) ∂μ
  have hSq := (memLp_two_iff_integrable_sq_norm hF.1).mp hF
  have hTime : ∀ᵐ x ∂ν, MemLp (fun t => F (t,x)) 2 μ := by
    filter_upwards [hSq.prod_left_ae,hF.1.prodMk_right] with x hx hm
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hx
  have hQm : AEStronglyMeasurable Q ν := hF.1.prod_swap.integral_prod_right'
  have hQ : MemLp Q 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm hQm).mpr
    apply (hSq.integral_prod_right.const_mul (μ.real Set.univ)).mono' (hQm.norm.pow 2)
    filter_upwards [hTime] with x hx
    change ‖‖Q x‖ ^ 2‖ ≤ μ.real Set.univ * ∫ t, ‖F (t,x)‖ ^ 2 ∂μ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact EulerLpParameterIntegral.norm_integral_sq_le μ _ hx
  refine ⟨hQ,?_⟩
  let q := hQ.toLp Q
  have hq : ‖q‖ = lpNorm Q 2 ν := by
    rw [Lp.norm_toLp, toReal_eLpNorm hQ.1]
  have hF2 := (l2Slice_energy hF).1
  have hInt : Integrable (fun t => ‖l2Slice ν F t‖) μ :=
    (memLp_one_iff_integrable.mp (hF2.mono_exponent (by norm_num))).norm
  have hqS : MemLp (fun z : α × β => q z.2) 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq_norm ((Lp.memLp q).1.comp_snd)).mpr
    have h := (memLp_two_iff_integrable_sq_norm (Lp.memLp q).1).mp (Lp.memLp q)
    simpa only [Function.uncurry,mul_comm,one_mul] using
      ((integrable_const (1:ℝ) : Integrable (fun _ : α => (1:ℝ)) μ).mul_prod h)
  have hi : Integrable (fun z : α × β => ⟪F z,q z.2⟫_ℝ) (μ.prod ν) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hF.toLp F) (hqS.toLp _)).congr ?_
    filter_upwards [hF.coeFn_toLp,hqS.coeFn_toLp] with z hz hqz
    rw [hz,hqz]
  have hFs : ∀ᵐ x ∂ν, Integrable (fun t => F (t,x)) μ := by
    filter_upwards [hTime] with x hx
    exact memLp_one_iff_integrable.mp (hx.mono_exponent (by norm_num))
  have hRead : ‖q‖^2 = ∫ t, ⟪l2Slice ν F t,q⟫_ℝ ∂μ := by
    calc
      _ = ∫ x, ⟪q x,q x⟫_ℝ ∂ν := by rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      _ = ∫ x, ∫ t, ⟪F (t,x),q x⟫_ℝ ∂μ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hQ.coeFn_toLp,hFs] with x hx hFx
        calc
          ⟪q x,q x⟫_ℝ = ⟪Q x,q x⟫_ℝ := congrArg (fun y : E => ⟪y,q x⟫_ℝ) hx
          ⟪Q x,q x⟫_ℝ = ⟪q x,Q x⟫_ℝ := real_inner_comm _ _
          _ = ∫ t, ⟪q x,F (t,x)⟫_ℝ ∂μ :=
            ((innerSL ℝ (q x)).integral_comp_comm hFx).symm
          _ = _ := integral_congr_ae (Eventually.of_forall fun t => real_inner_comm _ _)
      _ = ∫ z : α × β, ⟪F z,q z.2⟫_ℝ ∂μ.prod ν := (integral_prod_symm _ hi).symm
      _ = _ := by
        simpa only [one_mul] using
          l2Slice_integral_inner hF q (fun _ => (1:ℝ)) (by simpa only [one_mul] using hi)
  have hBound : ‖q‖^2 ≤ (∫ t, ‖l2Slice ν F t‖ ∂μ)*‖q‖ := by
    rw [hRead,← integral_mul_const]
    apply integral_mono ?_ (hInt.mul_const _) (fun t => real_inner_le_norm _ _)
    exact (hInt.mul_const ‖q‖).mono' (hF2.1.inner aestronglyMeasurable_const)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _)
  have hNorm : ‖q‖ ≤ ∫ t, ‖l2Slice ν F t‖ ∂μ := by
    by_cases hz : ‖q‖ = 0
    · rw [hz]
      exact integral_nonneg fun _ => norm_nonneg _
    rw [pow_two] at hBound
    exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hBound
  rw [← hq,← integral_congr_ae (ae_norm_l2Slice_eq_lpNorm hF)]
  exact hNorm

section Banach

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre] [CompleteSpace Fibre]

private theorem ae_lpNorm_normSlice {F : α × β → Fibre} (hF : MemLp F 2 (μ.prod ν)) :
    (fun t => lpNorm (fun x => ‖F (t,x)‖) 2 ν) =ᵐ[μ] fun t => lpNorm (fun x => F (t,x)) 2 ν := by
  filter_upwards [hF.1.prodMk_left] with t ht
  exact lpNorm_norm ht 2

theorem integrable_lpNorm_slice {F : α × β → Fibre} (hF : MemLp F 2 (μ.prod ν)) :
    Integrable (fun t => lpNorm (fun x => F (t,x)) 2 ν) μ :=
  (integrable_lpNorm_l2Slice hF.norm).congr (ae_lpNorm_normSlice hF)

set_option maxHeartbeats 7000000 in
theorem integral_lpNorm_fintype_sum_le {ι : Type*} [Fintype ι] (F : ι → α × β → Fibre)
    (hF : ∀ i, MemLp (F i) 2 (μ.prod ν)) :
    (∫ t, lpNorm (fun x => ∑ i, F i (t,x)) 2 ν ∂μ) ≤
      ∑ i, ∫ t, lpNorm (fun x => F i (t,x)) 2 ν ∂μ := by
  let A (i : ι) (t : α) := lpNorm (fun x => F i (t,x)) 2 ν
  have hA (i : ι) : Integrable (A i) μ := integrable_lpNorm_slice (hF i)
  have hW : MemLp (fun z => ∑ i, F i z) 2 (μ.prod ν) := memLp_finsetSum _ (fun i _ => hF i)
  have hSlice (i : ι) : ∀ᵐ t ∂μ, MemLp (fun x => F i (t,x)) 2 ν := by
    have h := (memLp_two_iff_integrable_sq_norm (hF i).1).mp (hF i)
    filter_upwards [(hF i).1.prodMk_left,h.prod_right_ae] with t hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  change (∫ t, lpNorm (fun x => ∑ i, F i (t,x)) 2 ν ∂μ) ≤ ∑ i, ∫ t, A i t ∂μ
  rw [← integral_finsetSum (Finset.univ : Finset ι) (fun i _ => hA i)]
  apply integral_mono_ae (integrable_lpNorm_slice hW) (integrable_finsetSum _ (fun i _ => hA i))
  filter_upwards [ae_all_iff.mpr hSlice] with t ht
  have hEq : (fun x => ∑ i, F i (t,x)) = ∑ i, fun x => F i (t,x) :=
    funext fun x => by rw [Finset.sum_apply]
  rw [hEq]
  exact lpNorm_sum_le (s := Finset.univ) (f := fun i x => F i (t,x)) (fun i _ => ht i) (by norm_num)

/-- The same estimate for any complete normed value space, including
the actual multilinear derivative of the flow. -/
theorem lpNorm_integral_le_normSlice_integral {F : α × β → Fibre}
    (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (fun x => ∫ t, F (t,x) ∂μ) 2 ν ∧
      lpNorm (fun x => ∫ t, F (t,x) ∂μ) 2 ν ≤ ∫ t, lpNorm (fun x => F (t,x)) 2 ν ∂μ := by
  obtain ⟨hN,hB⟩ := lpNorm_integral_le_integral_sliceNorm hF.norm
  have hDom (x : β) : ‖∫ t, F (t,x) ∂μ‖ ≤ ∫ t, ‖F (t,x)‖ ∂μ := norm_integral_le_integral_norm _
  refine ⟨hN.of_le (hF.1.prod_swap.integral_prod_right') (Eventually.of_forall fun x => ?_),?_⟩
  · exact (hDom x).trans (le_abs_self _)
  · exact (lpNorm_mono_real hN hDom).trans (hB.trans_eq (integral_congr_ae (ae_lpNorm_normSlice hF)))

end Banach

end ChaplyginBlowup

import ChaplyginBlowup.LocalizedPoisson
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A compact smooth scalar field at the origin is bounded by its
second spatial derivatives through the actual Newtonian potential.
This yields the local H²-to-L∞ bound needed for the small-data proof. -/

noncomputable section

open Set Metric Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Convolution Laplacian ENNReal

namespace ChaplyginBlowup.Sobolev

open Helmholtz Newtonian VectorPotential SpatialCutoff

private def localNewtonian : Space → ℝ :=
  (ball (0 : Space) 1).indicator Newtonian.potential

private theorem localNewtonian_memLp : MemLp localNewtonian 2 (volume : Measure Space) := by
  let K := ball (0 : Space) 1
  let μ := (volume : Measure Space).restrict K
  apply (memLp_indicator_iff_restrict measurableSet_ball).2
  have hm : AEStronglyMeasurable Newtonian.potential μ :=
    potential_locally_integrable.aestronglyMeasurable.restrict
  apply (memLp_two_iff_integrable_sq hm).2
  change IntegrableOn (fun x : Space => Newtonian.potential x ^ 2) K
  apply (integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => (-normalization*r⁻¹)^2)).mpr
  have hi : IntegrableOn (fun _ : ℝ => normalization^2) (Ioo 0 (1:ℝ)) :=
    continuous_const.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply hi.congr_fun _ measurableSet_Ioo
  intro r hr
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul]
  field_simp [hr.1.ne']

private theorem poisson_partial_pair (g : ScalarTest) (i : Fin 3) :
    partialDerivative (partialDerivative (poisson g) i) i =
      poisson (coordinateTest (coordinateTest g i) i) := by
  rw [poisson_partial,poisson_partial]

set_option maxHeartbeats 7600000 in
private theorem compact_scalar_zero_le_secondDerivatives (g : ScalarTest)
    (hG : tsupport (g : Space → ℝ) ⊆ ball (0 : Space) 1) :
    ‖g 0‖ ≤ lpNorm localNewtonian 2 (volume : Measure Space) *
      ∑ i : Fin 3, lpNorm (coordinateTest (coordinateTest g i) i : Space → ℝ) 2 volume := by
  let μ : Measure Space := volume
  let K := ball (0 : Space) 1
  let d (i : Fin 3) : ScalarTest := coordinateTest (coordinateTest g i) i
  have hS (i : Fin 3) : tsupport (d i : Space → ℝ) ⊆ K := by
    apply Subset.trans _ hG
    exact (tsupport_fderiv_apply_subset ℝ (axis i) : tsupport (d i : Space → ℝ) ⊆
      tsupport (coordinateTest g i : Space → ℝ)).trans (tsupport_fderiv_apply_subset ℝ (axis i))
  have hEq (i : Fin 3) : poisson (d i) 0 = ∫ y, localNewtonian y*d i (-y) ∂μ := by
    change (∫ y, Newtonian.potential y * d i (0-y) ∂μ) = _
    simp only [zero_sub]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ K
    · rw [localNewtonian,indicator_of_mem hy]
    · have hn : -y ∉ K := by
        simpa only [K,Metric.mem_ball,dist_zero_right,norm_neg] using hy
      have hd : d i (-y) = 0 := Function.notMem_support.mp
        (fun h => hn (hS i (subset_tsupport (d i : Space → ℝ) h)))
      rw [hd,mul_zero,mul_zero]
  have hNorm (i : Fin 3) : ‖poisson (d i) 0‖ ≤
      lpNorm localNewtonian 2 μ * lpNorm (d i : Space → ℝ) 2 μ := by
    have hd : MemLp (d i : Space → ℝ) 2 μ :=
      (d i).continuous.memLp_of_hasCompactSupport (d i).hasCompactSupport
    have hNeg : MemLp (fun y => d i (-y)) 2 μ := hd.comp_measurePreserving (μ.measurePreserving_neg)
    have hNegNorm : lpNorm (fun y => d i (-y)) 2 μ = lpNorm (d i : Space → ℝ) 2 μ := by
      rw [← toReal_eLpNorm hNeg.1,← toReal_eLpNorm hd.1]
      exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hd.1 (μ.measurePreserving_neg))
    have h₁ : MemLp (fun y => ‖localNewtonian y‖) (ENNReal.ofReal 2) μ := by
      simpa using localNewtonian_memLp.norm
    have h₂ : MemLp (fun y => ‖d i (-y)‖) (ENNReal.ofReal 2) μ := by simpa using hNeg.norm
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun y => norm_nonneg (localNewtonian y))
      (Eventually.of_forall fun y => norm_nonneg (d i (-y))) h₁ h₂
    rw [hEq]
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul]
    apply hH.trans_eq
    have e₁ := lpNorm_eq_integral_norm_rpow_toReal (p := (2:ℝ≥0∞)) (by norm_num) (by norm_num)
      localNewtonian_memLp.1
    have e₂ := lpNorm_eq_integral_norm_rpow_toReal (p := (2:ℝ≥0∞)) (by norm_num) (by norm_num) hNeg.1
    rw [← hNegNorm,e₁,e₂]
    norm_num only [ENNReal.toReal_ofNat] <;> rfl
  have hPoisson : g 0 = ∑ i : Fin 3, poisson (d i) 0 := by
    rw [← poisson_laplacian g 0,laplacian_eq_coordinate_sum _ (poisson_smooth g)]
    exact Finset.sum_congr rfl fun i _ => congrFun (poisson_partial_pair g i) 0
  rw [hPoisson,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hNorm i)

private theorem lpNorm_bounded_mul {a b : Space → ℝ} (ha : Continuous a) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ x, ‖a x‖ ≤ C) (hb : MemLp b 2 (volume : Measure Space)) :
    MemLp (a*b) 2 (volume : Measure Space) ∧ lpNorm (a*b) 2 volume ≤ C*lpNorm b 2 volume := by
  have hBound (x : Space) : ‖(a*b) x‖ ≤ C*‖b x‖ := by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  refine ⟨hb.of_le_mul (ha.aestronglyMeasurable.mul hb.1) (Eventually.of_forall hBound),?_⟩
  have h : lpNorm (a*b) 2 volume ≤ lpNorm (C • fun x => ‖b x‖) 2 volume :=
    lpNorm_mono_real (hb.norm.const_mul C) hBound
  rw [lpNorm_const_smul] at h
  change lpNorm (a*b) 2 volume ≤ ‖C‖ * lpNorm (fun x => ‖b x‖) 2 volume at h
  rwa [Real.norm_of_nonneg hC,lpNorm_norm hb.1] at h

private theorem partialDerivative_translate (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Space) (i : Fin 3) :
    partialDerivative (fun y => f (x+y)) i = fun y => partialDerivative f i (x+y) := by
  funext y
  have h : HasFDerivAt (fun z => f (x+z))
      ((fderiv ℝ f (x+y)).comp (ContinuousLinearMap.id ℝ Space)) y :=
    (hf.differentiable (by simp) (x+y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add x)
  unfold partialDerivative
  rw [h.fderiv,comp_apply,id_apply]

private theorem lpNorm_translate {f : Space → ℝ} (hf : MemLp f 2 (volume : Measure Space))
    (x : Space) :
    MemLp (fun y => f (x+y)) 2 (volume : Measure Space) ∧
      lpNorm (fun y => f (x+y)) 2 volume = lpNorm f 2 volume := by
  let μ : Measure Space := volume
  have hmp := measurePreserving_add_left μ x
  have hF := hf.comp_measurePreserving hmp
  refine ⟨hF,?_⟩
  change lpNorm (f ∘ fun y => x+y) 2 μ = lpNorm f 2 μ
  rw [← toReal_eLpNorm hF.1,← toReal_eLpNorm hf.1]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.1 hmp)

set_option maxHeartbeats 9400000 in
theorem exists_scalar_sup_bound_of_two_derivatives :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Space → ℝ), ContDiff ℝ ∞ f → MemLp f 2 (volume : Measure Space) →
        (∀ i, MemLp (partialDerivative f i) 2 (volume : Measure Space)) →
        (∀ i, MemLp (partialDerivative (partialDerivative f i) i) 2 (volume : Measure Space)) →
        ∀ x, ‖f x‖ ≤ C*∑ i : Fin 3, (lpNorm f 2 (volume : Measure Space) +
          2*lpNorm (partialDerivative f i) 2 (volume : Measure Space) +
          lpNorm (partialDerivative (partialDerivative f i) i) 2 (volume : Measure Space)) := by
  let μ : Measure Space := volume
  let χ : Space → ℝ := cutoffTest
  let d (i : Fin 3) : ScalarTest := coordinateTest cutoffTest i
  let d₂ (i : Fin 3) : ScalarTest := coordinateTest (d i) i
  let χ₁ : Fin 3 → Space → ℝ := fun i => d i
  let χ₂ : Fin 3 → Space → ℝ := fun i => d₂ i
  have hχ : ContDiff ℝ ∞ χ := cutoffTest.contDiff
  obtain ⟨C₀,h₀⟩ := cutoffTest.hasCompactSupport.exists_bound_of_continuous cutoffTest.continuous
  have hB₁ (i : Fin 3) := (d i).hasCompactSupport.exists_bound_of_continuous (d i).continuous
  have hB₂ (i : Fin 3) := (d₂ i).hasCompactSupport.exists_bound_of_continuous (d₂ i).continuous
  choose C₁ h₁ using hB₁
  choose C₂ h₂ using hB₂
  let A := C₀ + ∑ i : Fin 3, (C₁ i+C₂ i)
  have h₀n : 0 ≤ C₀ := (norm_nonneg _).trans (h₀ 0)
  have h₁n (i : Fin 3) : 0 ≤ C₁ i := (norm_nonneg _).trans (h₁ i 0)
  have h₂n (i : Fin 3) : 0 ≤ C₂ i := (norm_nonneg _).trans (h₂ i 0)
  have hA : 0 ≤ A := add_nonneg h₀n (Finset.sum_nonneg fun i _ => add_nonneg (h₁n i) (h₂n i))
  have hAB (i : Fin 3) : C₁ i+C₂ i ≤ A := by
    apply le_trans (Finset.single_le_sum (f := fun j : Fin 3 => C₁ j+C₂ j)
      (fun j _ => add_nonneg (h₁n j) (h₂n j)) (Finset.mem_univ i))
    exact le_add_of_nonneg_left h₀n
  have hA₀ (y : Space) : ‖χ y‖ ≤ A :=
    (h₀ y).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => add_nonneg (h₁n i) (h₂n i)))
  have hA₁ (i : Fin 3) (y : Space) : ‖χ₁ i y‖ ≤ A :=
    (h₁ i y).trans ((le_add_of_nonneg_right (h₂n i)).trans (hAB i))
  have hA₂ (i : Fin 3) (y : Space) : ‖χ₂ i y‖ ≤ A :=
    (h₂ i y).trans ((le_add_of_nonneg_left (h₁n i)).trans (hAB i))
  let K := lpNorm localNewtonian 2 μ
  have hK : 0 ≤ K := lpNorm_nonneg
  refine ⟨K*A+1,add_pos_of_nonneg_of_pos (mul_nonneg hK hA) zero_lt_one,?_⟩
  intro f hf hF hF₁ hF₂ x
  let F (y : Space) := f (x+y)
  have hFs : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
  let g : ScalarTest := ⟨χ*F,hχ.mul hFs,cutoffTest.hasCompactSupport.mul_right,fun _ _ => trivial⟩
  have hG : tsupport (g : Space → ℝ) ⊆ ball (0 : Space) 1 := by
    exact tsupport_mul_subset_left.trans (SpatialCutoff.cutoff_support.trans (ball_subset_ball (by norm_num)))
  have hg : g 0 = f x := by
    change SpatialCutoff.χ₀ 0 * f (x+0) = f x
    rw [SpatialCutoff.cutoff_one (by simp),add_zero,one_mul]
  have hD (i : Fin 3) : lpNorm (coordinateTest (coordinateTest g i) i : Space → ℝ) 2 μ ≤
      A*(lpNorm f 2 μ+2*lpNorm (partialDerivative f i) 2 μ+
        lpNorm (partialDerivative (partialDerivative f i) i) 2 μ) := by
    let f₁ := partialDerivative f i
    let f₂ := partialDerivative f₁ i
    let F₁ (y : Space) := f₁ (x+y)
    let F₂ (y : Space) := f₂ (x+y)
    have hₚ₁ : partialDerivative F i = F₁ := partialDerivative_translate f hf x i
    have hₚ₂ : partialDerivative F₁ i = F₂ :=
      partialDerivative_translate f₁ (contDiff_partialDerivative f hf i) x i
    have hEq : (coordinateTest (coordinateTest g i) i : Space → ℝ) =
        (χ₂ i*F) + (2:ℝ) • (χ₁ i*F₁) + (χ*F₂) := by
      funext y
      change partialDerivative (partialDerivative (χ*F) i) i y =
        χ₂ i y*F y+2*(χ₁ i y*F₁ y)+χ y*F₂ y
      rw [secondPartial_mul χ F hχ hFs,hₚ₁,hₚ₂]
      change F y*χ₂ i y+2*χ₁ i y*F₁ y+χ y*F₂ y = _
      ring
    obtain ⟨hF',hF'e⟩ := lpNorm_translate hF x
    obtain ⟨hF₁',hF₁'e⟩ := lpNorm_translate (hF₁ i) x
    obtain ⟨hF₂',hF₂'e⟩ := lpNorm_translate (hF₂ i) x
    obtain ⟨hP,hPbd⟩ := lpNorm_bounded_mul (d₂ i).continuous hA (hA₂ i) hF'
    obtain ⟨hQ,hQbd⟩ := lpNorm_bounded_mul (d i).continuous hA (hA₁ i) hF₁'
    obtain ⟨_,hRbd⟩ := lpNorm_bounded_mul cutoffTest.continuous hA hA₀ hF₂'
    rw [hF'e] at hPbd
    rw [hF₁'e] at hQbd
    rw [hF₂'e] at hRbd
    rw [hEq]
    apply (lpNorm_add_le (hP.add (hQ.const_smul (2:ℝ))) (by norm_num)).trans
    apply (add_le_add (lpNorm_add_le hP (by norm_num)) le_rfl).trans
    rw [lpNorm_const_smul]
    norm_num only [show (↑‖(2:ℝ)‖₊ : ℝ) = 2 by change ‖(2:ℝ)‖ = 2; norm_num]
    exact (add_le_add (add_le_add hPbd (mul_le_mul_of_nonneg_left hQbd (by norm_num))) hRbd).trans_eq
      (by ring)
  rw [← hg]
  refine (compact_scalar_zero_le_secondDerivatives g hG).trans ?_
  calc
    _ ≤ K*(∑ i : Fin 3, A*(lpNorm f 2 μ+2*lpNorm (partialDerivative f i) 2 μ+
        lpNorm (partialDerivative (partialDerivative f i) i) 2 μ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hD i) lpNorm_nonneg
    _ = K*A*∑ i : Fin 3, (lpNorm f 2 μ+2*lpNorm (partialDerivative f i) 2 μ+
        lpNorm (partialDerivative (partialDerivative f i) i) 2 μ) := by rw [← Finset.mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Finset.sum_nonneg fun i _ => add_nonneg
        (add_nonneg lpNorm_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg)) lpNorm_nonneg)

end ChaplyginBlowup.Sobolev

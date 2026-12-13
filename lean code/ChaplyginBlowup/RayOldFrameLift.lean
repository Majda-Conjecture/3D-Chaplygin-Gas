import ChaplyginBlowup.Ray
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The unit frame in the Chaplygin manuscript is the normalization of
actual, nonvanishing ray and amplitude paths for the older matrix. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.Ray

private theorem positive_exponential_weight {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ A : ℝ → ℝ, A a = 1 ∧ (∀ t, 0 < A t) ∧
      ∀ t ∈ Icc a b, HasDerivAt A (f t*A t) t := by
  let g (t : ℝ) := f (projIcc a b hab t : ℝ)
  have hg : Continuous g := hf.domRestrict.comp continuous_projIcc
  let A (t : ℝ) := Real.exp (∫ s in a..t, g s)
  refine ⟨A, by simp [A], fun t => Real.exp_pos _, ?_⟩
  intro t ht
  have hD : HasDerivAt (fun s => ∫ u in a..s, g u) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have hgt : g t = f t := by simp only [g,projIcc_of_mem hab ht]
  simpa only [A,hgt,mul_comm] using hD.exp

private theorem amplitudeRhs_smul_of_unit (B : Space →L[ℝ] Space) (p q : Space)
    (A D : ℝ) (hA : 0 < A) (hp : ‖p‖ = 1) :
    amplitudeRhs B (A • p) (D • q) =
      D • (-(B q)+(2*⟪p,B q⟫_ℝ) • p) := by
  rw [amplitudeRhs]
  have hCoeff :
      ((2*⟪A • p,B (D • q)⟫_ℝ/‖A • p‖^2)*A) = D*(2*⟪p,B q⟫_ℝ) := by
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hA,hp,mul_one]
    field_simp [hA.ne']
    <;> ring
  rw [smul_smul,hCoeff,mul_smul,map_smul,← smul_neg,← smul_add]

set_option maxHeartbeats 11000000 in
theorem exists_ray_amplitude_of_unit_frame {a b h₀ : ℝ} (hab : a ≤ b) (hh₀ : 0 < h₀)
    (B : ℝ → Space →L[ℝ] Space) (p q : ℝ → Space) (h : ℝ → ℝ)
    (hB : ContinuousOn B (Icc a b)) (hhStart : h a = h₀)
    (hpNorm : ∀ t ∈ Icc a b, ‖p t‖ = 1) (hqNorm : ∀ t ∈ Icc a b, ‖q t‖ = 1)
    (hOrth : ∀ t ∈ Icc a b, ⟪p t,q t⟫_ℝ = 0)
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p
      (-(B t).adjoint (p t)+⟪p t,B t (p t)⟫_ℝ • p t) (Icc a b) t)
    (hq : ∀ t ∈ Icc a b, HasDerivWithinAt q
      (-(B t) (q t)+(2*⟪p t,B t (q t)⟫_ℝ) • p t+⟪q t,B t (q t)⟫_ℝ • q t) (Icc a b) t)
    (hh : ∀ t ∈ Icc a b, HasDerivWithinAt h
      ((-⟪p t,B t (p t)⟫_ℝ-⟪q t,B t (q t)⟫_ℝ)*h t) (Icc a b) t) :
    ∃ m v : ℝ → Space,
      (∀ t ∈ Icc a b, m t ≠ 0 ∧ v t ≠ 0 ∧ ⟪m t,v t⟫_ℝ = 0) ∧
      (∀ t ∈ Icc a b, ‖m t‖⁻¹ • m t = p t ∧ ‖v t‖⁻¹ • v t = q t) ∧
      (∀ t ∈ Icc a b, h t = h₀*(‖m t‖*‖v t‖)) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt m (-(B t).adjoint (m t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt v (amplitudeRhs (B t) (m t) (v t)) (Icc a b) t) := by
  let f (t : ℝ) := -⟪p t,B t (p t)⟫_ℝ
  let g (t : ℝ) := -⟪q t,B t (q t)⟫_ℝ
  have hpC : ContinuousOn p (Icc a b) := fun t ht => (hp t ht).continuousWithinAt
  have hqC : ContinuousOn q (Icc a b) := fun t ht => (hq t ht).continuousWithinAt
  have hf : ContinuousOn f (Icc a b) := (hpC.inner (hB.clm_apply hpC)).neg
  have hg : ContinuousOn g (Icc a b) := (hqC.inner (hB.clm_apply hqC)).neg
  obtain ⟨A,hA₀,hA,hDA⟩ := positive_exponential_weight hab hf
  obtain ⟨D,hD₀,hD,hDD⟩ := positive_exponential_weight hab hg
  let m (t : ℝ) := A t • p t
  let v (t : ℝ) := D t • q t
  have hmN (t : ℝ) (ht : t ∈ Icc a b) : ‖m t‖ = A t := by
    simp only [m,norm_smul,Real.norm_of_nonneg (hA t).le,hpNorm t ht,mul_one]
  have hvN (t : ℝ) (ht : t ∈ Icc a b) : ‖v t‖ = D t := by
    simp only [v,norm_smul,Real.norm_of_nonneg (hD t).le,hqNorm t ht,mul_one]
  have hprod (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun s => A s*D s)
      ((f t+g t)*(A t*D t)) (Icc a b) t := by
    apply (((hDA t ht).hasDerivWithinAt).mul (hDD t ht).hasDerivWithinAt).congr_deriv
    ring
  have hratio (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun s => h s/(A s*D s))
      0 (Icc a b) t := by
    apply ((hh t ht).div (hprod t ht) (mul_pos (hA t) (hD t)).ne').congr_deriv
    change (((f t+g t)*h t)*(A t*D t)-h t*((f t+g t)*(A t*D t)))/
      (A t*D t)^2 = 0
    ring
  have hEq := constant_of_has_deriv_right_zero
    (fun t ht => (hratio t ht).continuousWithinAt)
    (fun t ht => (hratio t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
  refine ⟨m,v,?_,?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨norm_pos_iff.mp (by rw [hmN t ht]; exact hA t),
      norm_pos_iff.mp (by rw [hvN t ht]; exact hD t),?_⟩
    simp only [m,v,real_inner_smul_left,real_inner_smul_right,hOrth t ht,mul_zero]
  · intro t ht
    rw [hmN t ht,hvN t ht]
    simp only [m,v,smul_smul,inv_mul_cancel₀ (hA t).ne',
      inv_mul_cancel₀ (hD t).ne',one_smul,and_self]
  · intro t ht
    have hVal := hEq t ht
    rw [hA₀,hD₀,one_mul,div_one,hhStart] at hVal
    exact (div_eq_iff (mul_pos (hA t) (hD t)).ne').mp hVal |>.trans
      (by rw [hmN t ht,hvN t ht])
  · intro t ht
    apply ((hDA t ht).hasDerivWithinAt.smul (hp t ht)).congr_deriv
    simp only [f,m,smul_add,map_smul,smul_neg,smul_smul,neg_mul]
    module
  · intro t ht
    apply ((hDD t ht).hasDerivWithinAt.smul (hq t ht)).congr_deriv
    change _ = amplitudeRhs (B t) (A t • p t) (D t • q t)
    rw [amplitudeRhs_smul_of_unit _ _ _ _ _ (hA t) (hpNorm t ht)]
    simp only [g,smul_add,smul_smul,neg_mul]
    module

end ChaplyginBlowup.Ray

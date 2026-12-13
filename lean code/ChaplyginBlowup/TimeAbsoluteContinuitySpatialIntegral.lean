import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the pointwise time primitive over space. This keeps the
ordinary integrable rate and the two original endpoint fields. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Interval

namespace ChaplyginBlowup.TimeSobolev

/-- A continuous representative identified by its actual time primitive is
absolutely continuous on the closed window. -/
theorem absolutelyContinuousOnInterval_of_closed_scalar_primitive {a b : ℝ} (hab : a ≤ b)
    {u w : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    (h : ∀ t ∈ Icc a b, u t-u a = ∫ r in a..t, w r) :
    AbsolutelyContinuousOnInterval u a b := by
  let P (t : ℝ) := ∫ r in a..t, w r
  have hP : AbsolutelyContinuousOnInterval P a b :=
    hw.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  unfold AbsolutelyContinuousOnInterval at hP ⊢
  refine hP.congr' ?_
  unfold Filter.EventuallyEq
  rw [eventually_inf_principal]
  filter_upwards with E hE
  apply Finset.sum_congr rfl
  intro i hi
  have hEnds := hE.1 i hi
  have h₁ : (E.2 i).1 ∈ Icc a b := by simpa only [uIcc_of_le hab] using hEnds.1
  have h₂ : (E.2 i).2 ∈ Icc a b := by simpa only [uIcc_of_le hab] using hEnds.2
  have he : ∀ t ∈ Icc a b, P t = u t-u a := fun t ht => (h t ht).symm
  rw [he _ h₁,he _ h₂,Real.dist_eq,Real.dist_eq]
  congr 1
  ring

/-- The spatial integral of a closed-time balance with an integrable rate
has the actual two endpoint integrals. -/
theorem integral_spatial_sub_eq_of_absoluteContinuity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {a b : ℝ} (hab : a ≤ b) {U W : ℝ × X → ℝ}
    (hU : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => U (t,x)) a b)
    (hD : ∀ᵐ x ∂μ, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b),
      HasDerivAt (fun r => U (r,x)) (W (t,x)) t)
    (hW : Integrable W (((volume : Measure ℝ).restrict (Ioc a b)).prod μ))
    (hA : Integrable (fun x => U (a,x)) μ) (hB : Integrable (fun x => U (b,x)) μ) :
    (∫ t in a..b, ∫ x, W (t,x) ∂μ) = (∫ x, U (b,x) ∂μ)-(∫ x, U (a,x) ∂μ) := by
  rw [intervalIntegral.integral_of_le hab,← integral_prod W hW,integral_prod_symm W hW,← integral_sub hB hA]
  apply integral_congr_ae
  filter_upwards [hU,hD] with x hx hd
  rw [← intervalIntegral.integral_of_le hab,← hx.integral_deriv_eq_sub,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_congr_ae (hd.mono fun _ ht => ht.deriv.symm)

end ChaplyginBlowup.TimeSobolev

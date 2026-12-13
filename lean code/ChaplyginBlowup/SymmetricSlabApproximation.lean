import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.TimeL2SourceApproximation

/-! A uniformly L² bounded sequence of actual constrained evolutions. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 3000000 in
theorem exists_symmetricSlabApproximation {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {F : ℕ → ℝ → L²} (hF : ∀ n, ContinuousOn (F n) (Icc 0 T))
    {M : ℝ} (hM : 0 ≤ M) (hFM : ∀ n, ‖continuousTimeL2 (hF n)‖ ≤ M) (x : L²) :
    let J (n : ℕ) := (spatialMollifier n).comp W.starProjection
    ∃ (M : ℝ) (u : ℕ → ℝ → L²), 0 ≤ M ∧
      (∀ n, u n 0 = J n x) ∧
      (∀ n t, t ∈ Icc 0 T → u n t ∈ W) ∧
      (∀ n t, t ∈ Icc 0 T → HasDerivAt (u n) (S.regularised W n t (u n t) + J n (F n t)) t) ∧
      ∀ n t, t ∈ Icc 0 T → ‖u n t‖ ≤ M := by
  intro J
  let C := S.energyGrowth
  have hA (n : ℕ) := exists_symmetricSpatialRegularisation hT n W hW S.principal S.principalMemLp
    S.principalContinuous S.principalSpatial S.derivativeBoundNonneg S.principalDerivativeNorm
    (fun t ht i => Filter.Eventually.of_forall (S.principalSymmetric t ht i)) S.lower
    S.lowerBoundNonneg S.lowerContinuous S.lowerNorm (hF n) x
  choose u h₀ hUS hUD hUE using hA
  have hC : 0 ≤ C := S.energyGrowth_nonneg
  let B := Real.exp (C*T) * (‖x‖ + Real.sqrt T*M)
  refine ⟨B,u,mul_nonneg (Real.exp_pos _).le (add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)),
    h₀,hUS,hUD,?_⟩
  intro n t ht
  have hOne : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hWeight : Continuous (fun s : ℝ => Real.exp (-(C*s))) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id').neg)
  have hEn : (∫ s in 0..t, Real.exp (-(C*s)) * ‖F n s‖) ≤ Real.sqrt T*M := by
    calc
      _ ≤ ∫ s in 0..t, ‖F n s‖ := by
        apply intervalIntegral.integral_mono_on ht.1
          ((hWeight.continuousOn.mul (hF n).norm).mono hOne).intervalIntegrable
          (((hF n).norm).mono hOne).intervalIntegrable
        intro s hs
        have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
        have hE : Real.exp (-(C*s)) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.2 (neg_nonpos.mpr (mul_nonneg hC hs'.1))
        change Real.exp (-(C*s)) * ‖F n s‖ ≤ ‖F n s‖
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hE (norm_nonneg (F n s))
      _ ≤ Real.sqrt T * ‖continuousTimeL2 (hF n)‖ := integral_norm_le_continuousTimeL2 ht (hF n)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hFM n) (Real.sqrt_nonneg _)
  calc
    ‖u n t‖ ≤ Real.exp (C*t) * (‖x‖ + ∫ s in 0..t, Real.exp (-(C*s)) * ‖F n s‖) := hUE n t ht
    _ ≤ Real.exp (C*t) * (‖x‖ + Real.sqrt T*M) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hEn _) (Real.exp_pos _).le
    _ ≤ B := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hC))
      (add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM))

end ChaplyginBlowup

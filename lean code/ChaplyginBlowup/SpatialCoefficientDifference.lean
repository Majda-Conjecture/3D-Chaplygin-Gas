import ChaplyginBlowup.SpatialDifferenceTests
import ChaplyginBlowup.L2OperatorField

/-! The exact coefficient error in spatial difference quotients. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
set_option maxHeartbeats 1600000 in
/-- Translating multiplication translates its actual coefficient, and a
Lipschitz coefficient gives a uniform bound for the difference quotient. -/
theorem exists_spatialCoefficientDifference {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) {C : ℝ≥0} (hC : LipschitzWith C A)
    (e : Space) {h : ℝ} (hh : h ≠ 0) :
    let P := operatorFieldOnL2 (volume : Measure Space) (hA.toLp A)
    let d := h • e
    let L := translateSpatialL2 (E := K) d
    ∃ Q : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K,
      (∀ u : HilbertSpatialL2 K, L (P u) = Q (L u)) ∧
      ∀ u : HilbertSpatialL2 K,
        ‖h⁻¹ • (Q (L u) - P (L u))‖ ≤ ((C : ℝ) * ‖e‖) * ‖u‖ := by
  intro P d L
  let μ : Measure Space := volume
  let A₁ (x : Space) := A (d + x)
  have hTrans := measurePreserving_add_left μ d
  have hA₁ : MemLp A₁ ∞ μ := hA.comp_measurePreserving hTrans
  let Q := operatorFieldOnL2 μ (hA₁.toLp A₁)
  have hP (u : HilbertSpatialL2 K) :
      ∀ᵐ x ∂μ, P u x = A x (u x) := by
    filter_upwards [operatorFieldOnL2_ae μ (hA.toLp A) u,hA.coeFn_toLp] with x hx ha
    exact hx.trans (congrArg (fun B : K →L[ℝ] K => B (u x)) ha)
  have hQ (u : HilbertSpatialL2 K) :
      ∀ᵐ x ∂μ, Q u x = A₁ x (u x) := by
    filter_upwards [operatorFieldOnL2_ae μ (hA₁.toLp A₁) u,hA₁.coeFn_toLp] with x hx ha
    exact hx.trans (congrArg (fun B : K →L[ℝ] K => B (u x)) ha)
  refine ⟨Q,?_ ,?_⟩
  · intro u
    apply Lp.ext
    filter_upwards [translateSpatialL2_ae d (P u), hTrans.quasiMeasurePreserving.ae (hP u),
      hQ (L u), translateSpatialL2_ae d u] with x ht hp hq hl
    change P u (d + x) = A (d + x) (u (d + x)) at hp
    change L u x = u (d + x) at hl
    change L (P u) x = Q (L u) x
    rw [ht,hp,hq,hl]
  · intro u
    rw [← L.norm_map u]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    let v := L u
    filter_upwards [hQ v,hP v,Lp.coeFn_sub (Q v) (P v), Lp.coeFn_smul h⁻¹ (Q v - P v)]
      with x hq hp hs hsm
    change (h⁻¹ • (Q v - P v)) x = h⁻¹ • (Q v - P v) x at hsm
    change (Q v - P v) x = Q v x - P v x at hs
    change ‖(h⁻¹ • (Q v - P v)) x‖ ≤ ((C : ℝ) * ‖e‖) * ‖v x‖
    rw [hsm,hs,hq,hp,← sub_apply,norm_smul]
    have hLip : ‖A₁ x - A x‖ ≤ (C : ℝ) * |h| * ‖e‖ := by
      have hLc := hC.dist_le_mul (d + x) x
      simpa only [A₁, dist_eq_norm, add_sub_cancel_right, d, norm_smul, Real.norm_eq_abs, mul_assoc] using hLc
    calc
      ‖h⁻¹‖ * ‖(A₁ x - A x) (v x)‖ ≤ ‖h⁻¹‖ * (‖A₁ x - A x‖ * ‖v x‖) :=
        mul_le_mul_of_nonneg_left ((A₁ x - A x).le_opNorm (v x)) (norm_nonneg _)
      _ ≤ ‖h⁻¹‖ * (((C : ℝ) * |h| * ‖e‖) * ‖v x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLip (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by
        rw [norm_inv, Real.norm_eq_abs]
        field_simp [abs_ne_zero.mpr hh]

end ChaplyginBlowup

import ChaplyginBlowup.SpatialTranslationAverage

/-! Quantified spatial smoothing error for genuine first weak derivatives. -/

noncomputable section

open Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
private theorem translateSpatialL2_sub_le (u : HilbertSpatialL2 K) (x y : Space) :
    ‖translateSpatialL2 (x+y) u - u‖ ≤
      ‖translateSpatialL2 x u - u‖ + ‖translateSpatialL2 y u - u‖ := by
  let L := translateSpatialL2 (E := K) x
  have h : translateSpatialL2 (x+y) u - u =
      (L u - u) + L (translateSpatialL2 y u - u) := by
    rw [← translateSpatialL2_add, map_sub]
    change L (translateSpatialL2 y u) - u = _
    abel
  rw [h]
  exact (norm_add_le _ _).trans_eq (congrArg (_ + ·) (L.norm_map _))

omit [CompleteSpace K] in
private theorem translateSpatialL2_axisError (u w : HilbertSpatialL2 K) (i : Fin 3)
    (h : IsSpatialWeakDerivative (axis i) u w) (s : ℝ) :
    ‖translateSpatialL2 (s • axis i) u - u‖ ≤ |s| * ‖w‖ := by
  by_cases hz : s = 0
  · simp [hz,translateSpatialL2_zero]
  have hb := spatialDifference_norm_le_of_weakDerivative (axis i) u w h s
  rw [spatialDifference,norm_smul,norm_inv, Real.norm_eq_abs] at hb
  have hb' : ‖translateSpatialL2 (s • axis i) u - u‖ / |s| ≤ ‖w‖ := by
    simpa only [div_eq_mul_inv,mul_comm] using hb
  rw [mul_comm |s|]
  exact (div_le_iff₀ (abs_pos.mpr hz)).mp hb' 

omit [CompleteSpace K] in
set_option maxHeartbeats 1400000 in
theorem translateSpatialL2_error_of_weakDerivatives (u : HilbertSpatialL2 K)
    (w : Fin 3 → HilbertSpatialL2 K) (h : ∀ i, IsSpatialWeakDerivative (axis i) u (w i)) (x : Space) :
    ‖translateSpatialL2 x u - u‖ ≤ ‖x‖ * ∑ i, ‖w i‖ := by
  have hCoord : (∑ i : Fin 3, x i • axis i) = x := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hSum : ∀ s : Finset (Fin 3), ‖translateSpatialL2 (∑ i ∈ s, x i • axis i) u - u‖ ≤
      ∑ i ∈ s, |x i| * ‖w i‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [translateSpatialL2_zero]
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (translateSpatialL2_sub_le u _ _).trans (add_le_add
          (translateSpatialL2_axisError u (w j) j (h j) (x j)) ih)
  have hBd (i : Fin 3) : |x i| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x i
  have hu := hSum Finset.univ
  rw [hCoord] at hu
  exact (hu.trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hBd i) (norm_nonneg _))).trans_eq (Finset.mul_sum ..).symm

set_option maxHeartbeats 1250000 in
/-- Approximation in strong L² at the actual spatial radius. -/
theorem spatialMollifier_error_le (n : ℕ) (u : HilbertSpatialL2 K)
    (w : Fin 3 → HilbertSpatialL2 K) (h : ∀ i, IsSpatialWeakDerivative (axis i) u (w i)) :
    ‖spatialMollifier n u - u‖ ≤ smoothingRadius n * ∑ i, ‖w i‖ := by
  let k := spatialSmoothingKernel n
  let hk := (spatialSmoothingKernel_smooth n).continuous
  let hK := spatialSmoothingKernel_compact n
  have hI : Integrable k volume := hk.integrable_of_hasCompactSupport hK
  have hAvg : Integrable (fun x => k x • translateSpatialL2 x u) volume :=
    (hk.smul (continuous_translateSpatialL2 u)).integrable_of_hasCompactSupport hK.smul_right
  have hRewrite : spatialMollifier n u - u = ∫ x, k x • (translateSpatialL2 x u - u) := by
    change (∫ x, k x • translateSpatialL2 x u) - u = _
    simp_rw [smul_sub]
    rw [integral_sub hAvg (hI.smul_const u),integral_smul_const,spatialSmoothingKernel_mass n,one_smul]
  let C := smoothingRadius n * ∑ i, ‖w i‖
  rw [hRewrite, show (smoothingRadius n * ∑ i, ‖w i‖) = C from rfl]
  calc
    _ ≤ ∫ x, k x * C := by
      apply norm_integral_le_of_norm_le (hI.mul_const C)
      filter_upwards with x
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (spatialSmoothingKernel_nonneg n x)]
      change k x * ‖translateSpatialL2 x u - u‖ ≤ k x * C
      by_cases hx : k x = 0
      · rw [hx,zero_mul,zero_mul]
      · have hB := spatialSmoothingKernel_support n hx
        rw [Metric.mem_ball,dist_zero_right] at hB
        apply mul_le_mul_of_nonneg_left _ (spatialSmoothingKernel_nonneg n x)
        exact (translateSpatialL2_error_of_weakDerivatives u w h x).trans
          (mul_le_mul_of_nonneg_right hB.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    _ = C := by rw [integral_mul_const,spatialSmoothingKernel_mass n,one_mul]

end ChaplyginBlowup

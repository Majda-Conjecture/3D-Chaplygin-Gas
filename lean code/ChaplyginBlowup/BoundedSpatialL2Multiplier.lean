import ChaplyginBlowup.SpatialCoefficientStrongLimit
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! A bounded continuous coefficient acts on the same spatial Hilbert
space. The operator map is continuous for the uniform coefficient norm,
so time differentiation can be transported through it. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def boundedSpatialL2Multiplier :
    (Space →ᵇ (K →L[ℝ] K)) →L[ℝ] (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K) := by
  let μ : Measure Space := volume
  let f : (Space →ᵇ (K →L[ℝ] K)) →ₗ[ℝ] Lp (K →L[ℝ] K) ∞ μ :=
    { toFun := fun A => (A.memLp_top (μ := μ)).toLp (A : Space → K →L[ℝ] K)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let j := f.mkContinuous 1 (fun (A : Space →ᵇ (K →L[ℝ] K)) => by
    rw [one_mul]
    change ‖(A.memLp_top (μ := μ)).toLp (A : Space → K →L[ℝ] K)‖ ≤ ‖A‖
    rw [Lp.norm_toLp,eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall A.norm_coe_le_norm))).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg A)))
  exact (operatorFieldOnL2 μ).comp j

theorem boundedSpatialL2Multiplier_ae (A : Space →ᵇ (K →L[ℝ] K)) (u : HilbertSpatialL2 K) :
    ∀ᵐ x ∂(volume : Measure Space), boundedSpatialL2Multiplier A u x = A x (u x) := by
  let hA := A.memLp_top (μ := (volume : Measure Space))
  filter_upwards [operatorFieldOnL2_ae (volume : Measure Space) (hA.toLp _) u,hA.coeFn_toLp]
    with x hx hA'
  exact hx.trans (congrArg (fun M : K →L[ℝ] K => M (u x)) hA')

theorem boundedSpatialL2Multiplier_eq (A : Space →ᵇ (K →L[ℝ] K))
    {B : Space → K →L[ℝ] K} (hB : MemLp B ∞ (volume : Measure Space))
    (h : ∀ x, A x = B x) :
    boundedSpatialL2Multiplier A = spatialCoefficientL2 hB := by
  ext u : 1
  apply Lp.ext
  filter_upwards [boundedSpatialL2Multiplier_ae A u,spatialCoefficientL2_ae hB u] with x hx hBx
  exact hx.trans ((congrArg (fun M : K →L[ℝ] K => M (u x)) (h x)).trans hBx.symm)

end ChaplyginBlowup

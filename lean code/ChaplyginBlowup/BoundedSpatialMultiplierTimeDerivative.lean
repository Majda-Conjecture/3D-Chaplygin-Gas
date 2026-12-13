import ChaplyginBlowup.ClosedSlabComplexCoefficientGraph

/-! A bounded continuous spatial coefficient acts on the original
Hilbert L² fields by a bounded linear multiplier. Closed-time strong
differentiation of the coefficient therefore differentiates that
same multiplier. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The same spatial multiplier construction as the complex energy graph,
for any real Hilbert-valued physical field. -/
def boundedHilbertSpatialMultiplier :
    (Space →ᵇ (K →L[ℝ] K)) →L[ℝ] (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K) := by
  let A : (Space →ᵇ (K →L[ℝ] K)) →ₗ[ℝ] Lp (K →L[ℝ] K) ∞ (volume : Measure Space) :=
    { toFun := fun f => (f.memLp_top (μ := (volume : Measure Space))).toLp (f : Space → K →L[ℝ] K)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B := A.mkContinuous 1 (fun (f : Space →ᵇ (K →L[ℝ] K)) => by
    rw [one_mul]
    change ‖(f.memLp_top (μ := (volume : Measure Space))).toLp (f : Space → K →L[ℝ] K)‖ ≤ ‖f‖
    rw [Lp.norm_toLp,eLpNorm_exponent_top]
    calc
      _ ≤ (ENNReal.ofReal ‖f‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.norm_coe_le_norm))
      _ = ‖f‖ := ENNReal.toReal_ofReal (norm_nonneg f))
  exact (operatorFieldOnL2 (volume : Measure Space)).comp B

omit [CompleteSpace K] in
theorem boundedHilbertSpatialMultiplier_ae (f : Space →ᵇ (K →L[ℝ] K)) (u : HilbertSpatialL2 K) :
    ∀ᵐ x ∂(volume : Measure Space), boundedHilbertSpatialMultiplier f u x = f x (u x) := by
  let hf := f.memLp_top (μ := (volume : Measure Space))
  filter_upwards [operatorFieldOnL2_ae (volume : Measure Space) (hf.toLp _) u,hf.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (fun M : K →L[ℝ] K => M (u x)) hy)

set_option maxHeartbeats 4000000 in
/-- The product rate on the closed time interval applies to the same
coefficient and field and has both original Leibniz terms. -/
theorem boundedHilbertSpatialMultiplier_hasDerivWithinAt_apply {I : Set ℝ} {t : ℝ}
    {A : ℝ → Space →ᵇ (K →L[ℝ] K)} {B : Space →ᵇ (K →L[ℝ] K)}
    {U : ℝ → HilbertSpatialL2 K} {V : HilbertSpatialL2 K}
    (hA : HasDerivWithinAt A B I t) (hU : HasDerivWithinAt U V I t) :
    HasDerivWithinAt (fun s => boundedHilbertSpatialMultiplier (A s) (U s))
      (boundedHilbertSpatialMultiplier B (U t)+boundedHilbertSpatialMultiplier (A t) V) I t := by
  let P := boundedHilbertSpatialMultiplier (K := K)
  have hP : HasFDerivAt (⇑P) P (A t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (x := A t) P
  have hF := HasFDerivAt.comp_hasFDerivWithinAt (𝕜 := ℝ) (f := A) (g := ⇑P)
    (f' := toSpanSingleton ℝ B) (g' := P) (s := I) t hP hA.hasFDerivWithinAt
  have h : HasDerivWithinAt (⇑P ∘ A) (P B) I t := by
    simpa only [ContinuousLinearMap.comp_apply,toSpanSingleton_apply,one_smul] using hF.hasDerivWithinAt
  exact h.clm_apply hU

end ChaplyginBlowup.Acoustic

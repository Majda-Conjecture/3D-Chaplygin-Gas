import ChaplyginBlowup.SpatialTranslationAverage

/-! Genuine weak derivatives of the spatial smoothing operators. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology Distributions ContDiff RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 1250000 in
theorem spatialDifference_spatialTranslationAverage (φ : SpatialTest ℝ) (e : Space) (h : ℝ)
    (u : HilbertSpatialL2 K) :
    spatialDifference e h (spatialTranslationAverage φ φ.contDiff.continuous φ.hasCompactSupport u) =
      ∫ x, (h⁻¹ * (φ (-(h • e) + x) - φ x)) • translateSpatialL2 x u := by
  let k := (φ : Space → ℝ)
  let U := translateSpatialL2 (E := K) (h • e)
  let d := h • e
  let f (x : Space) := k (-d+x) • translateSpatialL2 x u
  have hF : Integrable f volume :=
    ((φ.contDiff.continuous.comp (continuous_const.add continuous_id)).smul
      (continuous_translateSpatialL2 u)).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.comp_homeomorph (Homeomorph.addLeft (-d))).smul_right)
  have hK : Integrable (fun x => k x • translateSpatialL2 x u) volume :=
    (φ.contDiff.continuous.smul (continuous_translateSpatialL2 u)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.smul_right)
  have hShift : U (∫ x, k x • translateSpatialL2 x u) = ∫ x, f x := by
    let L := U.toLinearIsometry.toContinuousLinearMap
    change L (∫ x, k x • translateSpatialL2 x u) = ∫ x, f x
    rw [← L.integral_comp_comm hK, ← integral_add_left_eq_self f d]
    apply integral_congr_ae
    filter_upwards with x
    change U (k x • translateSpatialL2 x u) = k (-d + (d + x)) • translateSpatialL2 (d+x) u
    rw [neg_add_cancel_left,map_smul,show U (translateSpatialL2 x u) =
      translateSpatialL2 (d+x) u from translateSpatialL2_add d x u]
  change h⁻¹ • (U (∫ x, k x • translateSpatialL2 x u) - ∫ x, k x • translateSpatialL2 x u) = _
  rw [hShift,← integral_sub hF hK,← integral_smul]
  congr 1
  funext x
  dsimp only [f,k,d]
  rw [← sub_smul,smul_smul]

set_option maxHeartbeats 850000 in
/-- A compact smooth kernel regularizes every spatial L² field. The exact
spatial derivative is convolution by the negative differentiated kernel
because the translation operator acts by `x ↦ x + d`. -/
theorem spatialTranslationAverage_hasWeakDerivative (φ : SpatialTest ℝ) (e : Space)
    (u : HilbertSpatialL2 K) :
    let D := TestFunction.lineDerivCLM (k := ⊤) ℝ e φ
    IsSpatialWeakDerivative e
      (spatialTranslationAverage φ φ.contDiff.continuous φ.hasCompactSupport u)
      (spatialTranslationAverage (-D : SpatialTest ℝ) (-D).contDiff.continuous (-D).hasCompactSupport u) := by
  dsimp only
  let J := spatialTranslationAverage (K := K) φ φ.contDiff.continuous φ.hasCompactSupport
  let D := TestFunction.lineDerivCLM (k := ⊤) ℝ e φ
  let L := spatialTranslationAverage (K := K) (-D : SpatialTest ℝ)
    (-D).contDiff.continuous (-D).hasCompactSupport
  intro ψ
  have hStrong : Tendsto (fun h : ℝ => spatialDifference e h (J u)) (𝓝[≠] 0) (𝓝 (L u)) := by
    simp_rw [J,spatialDifference_spatialTranslationAverage]
    have h := tendsto_integral_spatialTest_translatedDifference φ e (fun d => translateSpatialL2 d u)
      (continuous_translateSpatialL2 u) (fun d => ((translateSpatialL2 d).norm_map u).le)
    have ha : L u = ∫ x, (-D x) • translateSpatialL2 x u := by
      rw [show L u = spatialTranslationAverage (-D : SpatialTest ℝ) (-D).contDiff.continuous
        (-D).hasCompactSupport u from rfl, spatialTranslationAverage_apply]
      rfl
    rw [ha]
    exact h
  have hWeak := spatialDifference_pairing_tendsto_zero e (J u) ψ
  exact tendsto_nhds_unique
    (((continuous_id.inner continuous_const).tendsto (L u)).comp hStrong) hWeak

/-- Smoothing commutes with an existing weak derivative. -/
theorem IsSpatialWeakDerivative.spatialTranslationAverage {e : Space} {u v : HilbertSpatialL2 K}
    (h : IsSpatialWeakDerivative e u v) (k : Space → ℝ) (hk : Continuous k) (hK : HasCompactSupport k) :
    IsSpatialWeakDerivative e (spatialTranslationAverage k hk hK u)
      (spatialTranslationAverage k hk hK v) := by
  intro ψ
  rw [spatialTranslationAverage_apply,spatialTranslationAverage_apply,real_inner_comm (spatialTestL2 ψ),
    real_inner_comm (spatialTestL2 (TestFunction.lineDerivCLM ℝ e ψ))]
  change (innerSL ℝ (spatialTestL2 ψ)) (∫ x, k x • translateSpatialL2 x v) =
    -(innerSL ℝ (spatialTestL2 (TestFunction.lineDerivCLM ℝ e ψ))) (∫ x, k x • translateSpatialL2 x u)
  have hI (w : HilbertSpatialL2 K) : Integrable (fun x => k x • translateSpatialL2 x w) volume :=
    (hk.smul (continuous_translateSpatialL2 w)).integrable_of_hasCompactSupport (hK.smul_right)
  rw [← ContinuousLinearMap.integral_comp_comm _ (hI v), ← ContinuousLinearMap.integral_comp_comm _ (hI u),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  change ⟪spatialTestL2 ψ,k x • translateSpatialL2 x v⟫ =
    -⟪spatialTestL2 (TestFunction.lineDerivCLM ℝ e ψ),k x • translateSpatialL2 x u⟫
  rw [real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (translateSpatialL2 x v) (spatialTestL2 ψ),
    real_inner_comm (translateSpatialL2 x u) (spatialTestL2 (TestFunction.lineDerivCLM ℝ e ψ)),
    h.translate x ψ,mul_neg]


/-- The unit-mass spatial kernel as a genuine compact smooth test. -/
def spatialSmoothingTest (n : ℕ) : SpatialTest ℝ :=
  ⟨spatialSmoothingKernel n,spatialSmoothingKernel_smooth n,
    spatialSmoothingKernel_compact n,fun _ _ => trivial⟩

def spatialMollifierDerivative (n : ℕ) (e : Space) : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K :=
  let k := -TestFunction.lineDerivCLM (k := ⊤) ℝ e (spatialSmoothingTest n)
  spatialTranslationAverage k k.contDiff.continuous k.hasCompactSupport

theorem spatialMollifier_hasWeakDerivative (n : ℕ) (e : Space) (u : HilbertSpatialL2 K) :
    IsSpatialWeakDerivative e (spatialMollifier n u) (spatialMollifierDerivative n e u) :=
  spatialTranslationAverage_hasWeakDerivative (spatialSmoothingTest n) e u

theorem spatialMollifierDerivative_eq_of_weakDerivative (n : ℕ) {e : Space}
    {u w : HilbertSpatialL2 K} (hu : IsSpatialWeakDerivative e u w) :
    spatialMollifierDerivative n e u = spatialMollifier n w := by
  apply (spatialMollifier_hasWeakDerivative n e u).unique
  exact hu.spatialTranslationAverage _ _ _

end ChaplyginBlowup

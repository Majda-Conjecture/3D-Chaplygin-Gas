import ChaplyginBlowup.PiolaSpatialTranslation
import ChaplyginBlowup.SpatialWeakDerivative

/-! Moving a genuine spatial difference quotient onto a smooth test. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Distributions RealInnerProductSpace ContDiff

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The difference quotient on the actual unweighted Hilbert space. -/
def spatialDifference (e : Space) (h : ℝ) (u : HilbertSpatialL2 K) : HilbertSpatialL2 K :=
  h⁻¹ • (translateSpatialL2 (h • e) u - u)

set_option maxHeartbeats 950000 in
omit [CompleteSpace K] in
/-- Translating the other entry of the real Hilbert pairing gives the
backward difference acting on the test, with the exact denominator. -/
theorem spatialDifference_pairing (e : Space) (h : ℝ) (u : HilbertSpatialL2 K)
    (φ : SpatialTest K) :
    ⟪spatialDifference e h u,spatialTestL2 φ⟫ =
      ∫ x, ⟪u x,h⁻¹ • (φ (-(h • e) + x) - φ x)⟫ := by
  let L := translateSpatialL2 (E := K) (h • e)
  let F := spatialTestL2 φ
  let V := translateSpatialL2 (-(h • e)) F
  have hIv : ⟪L u,F⟫ = ⟪u,V⟫ := by
    have he := L.inner_map_map u (L.symm F)
    rw [L.apply_symm_apply, translateSpatialL2_inverse] at he
    exact he
  have hB : ⟪spatialDifference e h u,F⟫ = ⟪u,h⁻¹ • (V - F)⟫ := by
    change ⟪h⁻¹ • (L u - u),F⟫ = _
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_right, inner_sub_right, hIv]
  have hV : (V : Space → K) =ᵐ[volume] fun x => φ (-(h • e) + x) :=
    (translateSpatialL2_ae (-(h • e)) F).trans
      ((measurePreserving_add_left volume (-(h • e))).quasiMeasurePreserving.ae
        (spatialTestL2_ae φ))
  rw [show spatialTestL2 φ = F from rfl, hB, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul h⁻¹ (V - F), Lp.coeFn_sub V F, hV, spatialTestL2_ae φ]
    with x hs hsub hv hf
  change (h⁻¹ • (V - F)) x = h⁻¹ • (V - F) x at hs
  change (V - F) x = V x - F x at hsub
  rw [hs,hsub,hv,show F x = φ x from hf]

end ChaplyginBlowup

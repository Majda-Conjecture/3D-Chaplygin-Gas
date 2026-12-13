import ChaplyginBlowup.ScaledSpatialJetGraph
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! Lowering the physical Sobolev order preserves the same weak jets and
has norm at most one in the exact scaled Fourier norm. -/

noncomputable section

open Finset ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Sobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {n m : ℕ}

def liftSpatialJetIndex (hnm : n ≤ m) (w : SpatialJetIndex n) : SpatialJetIndex m :=
  ⟨⟨w.1.val,w.1.isLt.trans_le (Nat.succ_le_succ hnm)⟩,w.2⟩

private theorem liftSpatialJetIndex_injective (hnm : n ≤ m) :
    Function.Injective (liftSpatialJetIndex hnm) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ h
  have he : a = b := Fin.ext (congrArg (fun w : SpatialJetIndex m => w.1.val) h)
  cases he
  exact congrArg (Sigma.mk a) (Sigma.mk.inj_iff.mp h).2.eq

private def lowerSpatialJetCoordinates (freq : ℝ) (hnm : n ≤ m) :
    SpatialJetCoordinates K m →L[ℝ] SpatialJetCoordinates K n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialJetIndex n => HilbertSpatialL2 K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun w => spatialJetNormFactor freq n w • spatialJetRead freq m (liftSpatialJetIndex hnm w)))

private theorem lowerSpatialJetCoordinates_read {freq : ℝ} (hf : 0 < freq)
    (hnm : n ≤ m) (w : SpatialJetIndex n) (U : SpatialJetCoordinates K m) :
    spatialJetRead freq n w (lowerSpatialJetCoordinates freq hnm U) =
      spatialJetRead freq m (liftSpatialJetIndex hnm w) U := by
  change (spatialJetNormFactor freq n w)⁻¹ •
    (spatialJetNormFactor freq n w • spatialJetRead freq m (liftSpatialJetIndex hnm w) U) = _
  rw [smul_smul,inv_mul_cancel₀ (spatialJetNormFactor_pos hf n w).ne',one_smul]

/-- The inclusion in any lower spatial order, on the same weighted physical
field. It restricts the exact coordinate norm to the smaller binomial weights. -/
def lowerScaledSpatialJetGraph {freq : ℝ} (hf : 0 < freq) (hnm : n ≤ m) :
    scaledSpatialJetGraph (K := K) freq m →L[ℝ] scaledSpatialJetGraph (K := K) freq n :=
  ((lowerSpatialJetCoordinates freq hnm).comp (scaledSpatialJetGraph freq m).subtypeL).codRestrict _ (by
    intro U w hw i
    rw [comp_apply,Submodule.subtypeL_apply,lowerSpatialJetCoordinates_read hf,lowerSpatialJetCoordinates_read hf]
    have hi := U.property (liftSpatialJetIndex hnm w) (hw.trans_le hnm) i
    exact hi)

theorem lowerScaledSpatialJetGraph_read {freq : ℝ} (hf : 0 < freq) (hnm : n ≤ m)
    (w : SpatialJetIndex n) (U : scaledSpatialJetGraph (K := K) freq m) :
    spatialJetRead freq n w (lowerScaledSpatialJetGraph hf hnm U).1 =
      spatialJetRead freq m (liftSpatialJetIndex hnm w) U.1 :=
  lowerSpatialJetCoordinates_read hf hnm w U.1

set_option maxHeartbeats 6000000 in
theorem norm_lowerScaledSpatialJetGraph_le {freq : ℝ} (hf : 0 < freq) (hnm : n ≤ m)
    (U : scaledSpatialJetGraph (K := K) freq m) :
    ‖lowerScaledSpatialJetGraph hf hnm U‖ ≤ ‖U‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖lowerSpatialJetCoordinates freq hnm U.1‖^2 ≤ ‖U.1‖^2
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  let emb : SpatialJetIndex n ↪ SpatialJetIndex m :=
    ⟨liftSpatialJetIndex hnm,liftSpatialJetIndex_injective hnm⟩
  have hFactor (w : SpatialJetIndex n) :
      spatialJetNormFactor freq n w ≤ spatialJetNormFactor freq m (emb w) := by
    have hChoose : (n.choose w.1.val:ℝ) ≤ m.choose w.1.val := by
      exact_mod_cast Nat.choose_le_choose w.1.val hnm
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hChoose) angularFourierFactor_pos.le)
      (pow_nonneg (inv_nonneg.mpr hf.le) _)
  have hEach (w : SpatialJetIndex n) :
      ‖lowerSpatialJetCoordinates freq hnm U.1 w‖^2 ≤ ‖U.1 (emb w)‖^2 := by
    let a := spatialJetNormFactor freq n w
    let b := spatialJetNormFactor freq m (emb w)
    have hb : 0 < b := spatialJetNormFactor_pos hf _ _
    have ha : 0 < a := spatialJetNormFactor_pos hf _ _
    change ‖a • (b⁻¹ • U.1 (emb w))‖^2 ≤ _
    rw [smul_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg ha.le (inv_nonneg.mpr hb.le))]
    have hRatio : a*b⁻¹ ≤ 1 := (div_le_one hb).mpr (hFactor w)
    exact pow_le_pow_left₀ (by positivity) (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hRatio (norm_nonneg (U.1 (emb w)))) _
  calc
    _ ≤ ∑ w : SpatialJetIndex n, ‖U.1 (emb w)‖^2 := Finset.sum_le_sum fun w _ => hEach w
    _ = ∑ w ∈ (Finset.univ.map emb), ‖U.1 w‖^2 := (Finset.sum_map Finset.univ emb (fun w : SpatialJetIndex m => ‖U.1 w‖^2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => sq_nonneg _)

end ChaplyginBlowup.Sobolev

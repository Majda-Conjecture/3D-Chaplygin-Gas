import ChaplyginBlowup.SpatialMollifierRepresentative

/-! The ordinary spatial smoothing map also takes L² to L∞, with the
same physical representative in the two normed spaces. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem memLp_top_spatialMollifier (n : ℕ) (u : HilbertSpatialL2 E) :
    MemLp (spatialMollifier n u : Space → E) ⊤ (volume : Measure Space) :=
  memLp_top_of_bound (Lp.aestronglyMeasurable (spatialMollifier n u)) _
    (spatialMollifier_ae_norm_le n u)

set_option maxHeartbeats 6300000 in
def spatialMollifierTop (n : ℕ) :
    HilbertSpatialL2 E →L[ℝ] Lp E ⊤ (volume : Measure Space) :=
  let M (u : HilbertSpatialL2 E) :=
    (memLp_top_spatialMollifier n u).toLp (spatialMollifier n u : Space → E)
  let hM (u : HilbertSpatialL2 E) :
      (M u : Space → E) =ᵐ[volume] (spatialMollifier n u : Space → E) :=
    (memLp_top_spatialMollifier n u).coeFn_toLp
  LinearMap.mkContinuous
    { toFun := M
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [hM (u+v),hM u,hM v,Lp.coeFn_add (M u) (M v),
          Lp.coeFn_add (spatialMollifier n u) (spatialMollifier n v)] with x h₁ h₂ h₃ h₄ h₅
        change M (u+v) x = _ at h₁
        change (M u+M v) x = _ at h₄
        rw [h₁,h₄,map_add,h₅,Pi.add_apply,Pi.add_apply,h₂,h₃]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [hM (a • u),hM u,Lp.coeFn_smul a (M u),
          Lp.coeFn_smul a (spatialMollifier n u)] with x h₁ h₂ h₃ h₄
        change M (a • u) x = _ at h₁
        change (a • M u) x = _ at h₃
        rw [RingHom.id_apply,h₁,h₃,map_smul,h₄,Pi.smul_apply,Pi.smul_apply,h₂] }
    (lpNorm (spatialSmoothingKernel n) 2 (volume : Measure Space))
    (fun u => by
      change ‖M u‖ ≤ _
      rw [Lp.norm_toLp,eLpNorm_exponent_top]
      have h := eLpNormEssSup_le_of_ae_bound (spatialMollifier_ae_norm_le n u)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg lpNorm_nonneg (norm_nonneg _))))

theorem spatialMollifierTop_ae (n : ℕ) (u : HilbertSpatialL2 E) :
    (spatialMollifierTop n u : Space → E) =ᵐ[volume] spatialMollifier n u :=
  (memLp_top_spatialMollifier n u).coeFn_toLp

end ChaplyginBlowup

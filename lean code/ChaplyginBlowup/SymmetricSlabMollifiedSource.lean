import ChaplyginBlowup.SymmetricSlabDerivativeAction
import ChaplyginBlowup.SpatialMollifierAdjoint

/-! All terms of the spatially regularised distributional equation are in true time L². -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 4600000 in
theorem SymmetricSlabCoefficients.exists_mollifiedSource {T : ℝ}
    (S : SymmetricSlabCoefficients T K) (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (u F : TimeL2 T L²) :
    let J := (spatialMollifier n).comp W.starProjection
    let D (i : Fin 3) := (spatialMollifierDerivative n (axis i)).comp W.starProjection
    ∃ R : TimeL2 T L², ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc 0 T,
      R t = (∑ i, (D i (S.principalOperator t i (u t)) - J (S.differentiatedPrincipal t ht i (u t)))) +
        J (S.lower t (u t)) + J (F t) := by
  intro J D
  let μ := timeMeasure T
  have hA (i : Fin 3) : MemLp (fun t => S.principalOperator t i) ∞ μ :=
    memLp_top_of_timeContinuousOn (T := T) (E := L² →L[ℝ] L²)
      (f := fun t => S.principalOperator t i) (S.principalContinuous i)
  let M (i : Fin 3) := boundedL2Multiplier (hA i) u
  have hM (i : Fin 3) : ∀ᵐ t ∂μ, M i t = S.principalOperator t i (u t) :=
    boundedL2Multiplier_ae (hA i) u
  choose C hC using fun i => S.exists_timeL2_differentiatedPrincipal i u
  let Y (i : Fin 3) := (D i).compLpL 2 μ (M i) - J.compLpL 2 μ (C i)
  have hY (i : Fin 3) : ∀ᵐ t ∂μ, ∀ ht : t ∈ Icc 0 T,
      Y i t = D i (S.principalOperator t i (u t)) - J (S.differentiatedPrincipal t ht i (u t)) := by
    filter_upwards [Lp.coeFn_sub ((D i).compLpL 2 μ (M i)) (J.compLpL 2 μ (C i)),
      (D i).coeFn_compLpL (M i),J.coeFn_compLpL (C i),hM i,hC i] with t hSub hD hJ hm hc
    intro ht
    change Y i t = ((D i).compLpL 2 μ (M i)) t - (J.compLpL 2 μ (C i)) t at hSub
    rw [hSub,hD,hJ,hm,hc ht]
  let B := boundedL2Multiplier (memLp_top_of_timeContinuousOn S.lowerContinuous) u
  let Z := J.compLpL 2 μ B
  let f := J.compLpL 2 μ F
  let Ysum := ∑ i, Y i
  refine ⟨Ysum + Z + f,?_⟩
  filter_upwards [Lp.coeFn_add (Ysum + Z) f,Lp.coeFn_add Ysum Z,Lp.coeFn_fun_finsetSum Finset.univ Y,
    ae_all_iff.mpr hY,J.coeFn_compLpL B,J.coeFn_compLpL F,
    boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn S.lowerContinuous) u] with t hSum hZsum hYsum hYall hZ hf hB
  intro ht
  change (Ysum + Z + f) t = (Ysum + Z) t + f t at hSum
  change (Ysum + Z) t = Ysum t + Z t at hZsum
  change Ysum t = ∑ i, Y i t at hYsum
  rw [hSum,hZsum,hYsum,hZ,hf,hB]
  have h (i : Fin 3) := hYall i ht
  simp only [h]

end ChaplyginBlowup

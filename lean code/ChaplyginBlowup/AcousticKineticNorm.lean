import ChaplyginBlowup.AcousticTail
import ChaplyginBlowup.AcousticSourceWork
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Use the Euclidean product norm for the two energy components so that the triangle inequality has constant one in both source norms. -/
noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

def energyPairMap : (ℝ × Space) →L[ℝ] WithLp 2 (ℝ × Space) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toContinuousLinearMap

def Variables.kineticPair (U : Variables ℝ) (z : SpaceTime) : WithLp 2 (ℝ × Space) :=
  energyPairMap (U.p z,U.q z)

theorem Variables.kineticPair_norm (U : Variables ℝ) (z : SpaceTime) :
    ‖U.kineticPair z‖ = U.kinetic z := by
  rw [WithLp.prod_norm_eq_of_L2]
  change √(‖U.p z‖^2+‖U.q z‖^2) = √((U.p z)^2+‖U.q z‖^2)
  rw [Real.norm_eq_abs,sq_abs]

theorem Variables.kineticPair_l2 (μ : Measure Space) (U : Variables ℝ) (t : ℝ) :
    eLpNorm (fun x => U.kineticPair (t,x)) 2 μ = eLpNorm (fun x => U.kinetic (t,x)) 2 μ := by
  apply eLpNorm_congr_norm_ae
  apply Eventually.of_forall
  intro x
  rw [U.kineticPair_norm, Real.norm_of_nonneg (show 0 ≤ U.kinetic (t,x) from Real.sqrt_nonneg _)]

theorem Variables.kineticPair_add (U V : Variables ℝ) (z : SpaceTime) :
    (U+V).kineticPair z = U.kineticPair z + V.kineticPair z := by
  change energyPairMap (U.p z+V.p z,U.q z+V.q z) =
    energyPairMap (U.p z,U.q z) + energyPairMap (V.p z,V.q z)
  simpa only [Prod.mk_add_mk] using energyPairMap.map_add (U.p z,U.q z) (V.p z,V.q z)

theorem Variables.kinetic_add_le (U V : Variables ℝ) (z : SpaceTime) :
    ‖(U+V).kinetic z‖ ≤ (U.kinetic + V.kinetic) z := by
  rw [← (U+V).kineticPair_norm z, Real.norm_of_nonneg (norm_nonneg _), Variables.kineticPair_add]
  simpa only [Variables.kineticPair_norm,Pi.add_apply] using norm_add_le (U.kineticPair z) (V.kineticPair z)

theorem Variables.ordinary_kinetic_add_le {τ : Measure ℝ} [SFinite τ] (U V : Variables ℝ)
    (hU : AEStronglyMeasurable U.kinetic (τ.prod volume))
    (hV : AEStronglyMeasurable V.kinetic (τ.prod volume)) :
    ordinaryNorm τ (U+V).kinetic ≤ ordinaryNorm τ U.kinetic + ordinaryNorm τ V.kinetic := by
  refine (show ordinaryNorm τ (U+V).kinetic ≤ ordinaryNorm τ (U.kinetic+V.kinetic) from
    lintegral_mono (fun t => eLpNorm_mono_real (fun x => U.kinetic_add_le V (t,x)))).trans
    (ordinaryNorm_add_le hU hV)

theorem Variables.weighted_kinetic_add_le {τ : Measure ℝ} (U V : Variables ℝ)
    (hU : AEStronglyMeasurable U.kinetic (τ.prod volume))
    (hV : AEStronglyMeasurable V.kinetic (τ.prod volume)) :
    sourceNorm τ (U+V).kinetic ≤ sourceNorm τ U.kinetic + sourceNorm τ V.kinetic := by
  unfold sourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← mul_add]
  apply mul_le_mul_right
  apply (eLpNorm_mono_real (U.kinetic_add_le V)).trans
  exact eLpNorm_add_le hU.restrict hV.restrict (by norm_num)

end ChaplyginBlowup.Acoustic

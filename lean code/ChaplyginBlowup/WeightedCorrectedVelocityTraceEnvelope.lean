import ChaplyginBlowup.WeightedPhysicalSobolevFlowInput
import ChaplyginBlowup.DerivativeWeightOrderEnvelope
import ChaplyginBlowup.FlowTraceCoordinateLoss
import ChaplyginBlowup.ManuscriptFourierNorm
import Mathlib.Analysis.Real.Pi.Bounds

/-! The velocity component and each of its two actual time layers are
read from the same total correction graph and the original physical weight. -/

noncomputable section

open Set MeasureTheory

namespace ChaplyginBlowup.Acoustic

open Sobolev (angularFourierFactor)
open TimeSobolev DerivativeWeight

set_option maxHeartbeats 10000000 in
theorem weightedCorrectedVelocityTrace_orderEnvelope
    {T a R H K A C G : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hH : 1 ≤ H)
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hG : 1 ≤ G) (hC : 1 ≤ C)
    (hCost : Real.log H+Real.log K+A ≤ C*G)
    (U : Fin 3 → List Space → Trace T EnergySpace) (hU : ∀ i m t, HasSpatialWeakDerivativesTo m (fun w => U i w t))
    (ζ : Fin 3 → Icc (0:ℝ) T → Space → AcousticFibre) (hζ : ∀ i t, Continuous (ζ i t)) :
    (∀ i t, (U i [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • ζ i t x) →
    (∀ i m, angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ H*weight m A K) →
    ∀ i m t, let F := iteratedFDeriv ℝ m (fun x => (ζ i t x).snd)
      let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
      MemLp F 2 μ ∧ lpNorm F 2 μ ≤ Real.exp ((C+10)*G*((m:ℝ)+1)^16) := by
  intro hRep hSize i m t F μ
  let L := WithLp.sndL 2 ℝ ℝ Space
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) x
  have hFourier : 1 ≤ angularFourierFactor := by
    unfold angularFourierFactor
    refine (Real.le_sqrt zero_le_one (by positivity)).mpr ?_
    have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
    simpa only [one_pow] using (one_le_pow₀ hπ : 1 ≤ (2*Real.pi)^3)
  have hWt : 0 ≤ H*weight m A K := by unfold weight; positivity
  have hTrace : ‖L‖*‖spatialSobolevTraceSize (U i) m‖ ≤ H*weight m A K :=
    (mul_le_of_le_one_left (norm_nonneg _) hL).trans
      ((le_mul_of_one_le_left (norm_nonneg _) hFourier).trans (hSize i m))
  obtain ⟨hMem,hBound⟩ := weightedPhysicalJetBounds_of_projectedSoundTrace ha ha' hR L (U i) (hU i)
    (ζ i) (hζ i) (hRep i) m t
  refine ⟨hMem,hBound.trans ?_⟩
  let x := (m:ℝ)+1
  let loss := (3:ℝ)^m*((2:ℝ)^(m+4*(m+1)^3)*(2:ℝ)^m)
  have hSize' := scaledWeight_le_orderEnvelope hH hK hA m
  have hExp : H*weight m A K ≤ Real.exp ((C+2)*G*x^16) := by
    refine hSize'.trans (Real.exp_le_exp.mpr ?_)
    have hCost' : Real.log H+Real.log K+A+2 ≤ (C+2)*G := by linarith only [hCost,hG]
    exact mul_le_mul_of_nonneg_right hCost' (show 0 ≤ x^16 by dsimp only [x]; positivity)
  calc
    _ = loss*(‖L‖*‖spatialSobolevTraceSize (U i) m‖) := by dsimp only [loss]; ring
    _ ≤ loss*(H*weight m A K) := mul_le_mul_of_nonneg_left hTrace (show 0 ≤ loss by dsimp only [loss]; positivity)
    _ ≤ Real.exp (8*x^16)*Real.exp ((C+2)*G*x^16) :=
      mul_le_mul (flow_traceCoordinateLoss_le_exp m) hExp hWt (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_nonneg (sub_nonneg.mpr hG) (show 0 ≤ x^16 by dsimp only [x]; positivity)
      change 8*x^16+(C+2)*G*x^16 ≤ (C+10)*G*x^16
      nlinarith only [h]

end ChaplyginBlowup.Acoustic

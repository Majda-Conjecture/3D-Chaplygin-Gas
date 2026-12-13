import ChaplyginBlowup.ManuscriptNewtonHistoryTrace
import ChaplyginBlowup.ManuscriptFourierNorm
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Read the unweighted initial velocity of the same Newton correction,
with a fixed-order constant independent of cutoff and frequency. -/

noncomputable section

open Set MeasureTheory

namespace ChaplyginBlowup.Acoustic

open TimeSobolev
open Sobolev (angularFourierFactor angularFourierFactor_pos)

set_option maxHeartbeats 11500000 in
theorem exists_preparedPacket_initialVelocityCorrectionTrace
    {T a R freq loss : ℝ} {N q : ℕ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (u u₀ : Icc (0:ℝ) T → Space → AcousticFibre)
    (ζ : ℝ → Space → AcousticFibre) (U : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hDiff : ∀ (t : Icc (0:ℝ) T) x, ζ t x = u t x-u₀ t x)
    (hRep : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • ζ t x)
    (hAccuracy : angularFourierFactor*‖spatialSobolevTraceSize U q‖ ≤ freq^(-(N:ℝ)+loss)) :
    let Wq := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    let Cq := (2:ℝ)^(q+1)*Wq/angularFourierFactor
    ∃ V : List Space → Trace T (HilbertSpatialL2 Space),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => (u t x).snd-(u₀ t x).snd) ∧
      ∀ m ≤ q, ‖spatialSobolevTraceSize V m‖ ≤ Cq*freq^(-(N:ℝ)+loss) ∧
        ‖spatialSobolevTraceSize V m (leftEndpoint hT)‖ ≤ Cq*freq^(-(N:ℝ)+loss) := by
  intro Wq Cq
  obtain ⟨W,hW,hWRep,hWNorm⟩ := exists_conjugatingWeight_reciprocal_sobolevTrace hT ha ha' hR U hU
  have hPrecise (t : Icc (0:ℝ) T) : (W [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => u t x-u₀ t x := by
    filter_upwards [hWRep t,hRep t] with x hUnweighted hWeighted
    rw [hUnweighted,hWeighted,smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul,hDiff]
  obtain ⟨C,V,_,hV,_,hVRep,hVNorm⟩ := exists_soundHistory_componentTraces W hW
    (fun t x => u t x-u₀ t x) hPrecise
  have hULe : ‖spatialSobolevTraceSize U q‖ ≤ freq^(-(N:ℝ)+loss)/angularFourierFactor :=
    (le_div_iff₀ angularFourierFactor_pos).mpr ((mul_comm _ _).le.trans hAccuracy)
  have hWq : 0 ≤ Wq := by dsimp only [Wq]; positivity
  have hVq : ‖spatialSobolevTraceSize V q‖ ≤ Cq*freq^(-(N:ℝ)+loss) := calc
    _ ≤ ‖spatialSobolevTraceSize C q‖+‖spatialSobolevTraceSize V q‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    _ ≤ (2:ℝ)^(q+1)*‖spatialSobolevTraceSize W q‖ := hVNorm q
    _ ≤ (2:ℝ)^(q+1)*(Wq*(freq^(-(N:ℝ)+loss)/angularFourierFactor)) :=
      mul_le_mul_of_nonneg_left ((hWNorm q).trans (mul_le_mul_of_nonneg_left hULe hWq))
        (by positivity)
    _ = _ := by dsimp only [Cq]; ring
  refine ⟨V,hV,hVRep,?_⟩
  intro m hm
  have hvm := (norm_spatialSobolevTraceSize_monotone V hm).trans hVq
  exact ⟨hvm,((spatialSobolevTraceSize V m).norm_coe_le_norm (leftEndpoint hT)).trans hvm⟩

end ChaplyginBlowup.Acoustic

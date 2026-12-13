import ChaplyginBlowup.ScaledSoundCorrectionPointwiseBounds
import ChaplyginBlowup.WeightedPhysicalDerivativeWords

/-! The q+4 loss controls the actual weighted derivatives of the physical
correction, rather than derivatives of its spatially weighted product. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 11500000 in
theorem exists_scaledSoundCorrection_physicalDerivativeBounds (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T freq a R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq), 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ {b : ℕ}, q+4 ≤ b →
      ∀ (U : Fin 3 → List Space → Trace T EnergySpace)
        (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
        (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
        (z : Fin 3 → Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ i t, Continuous (z i t)) →
      (∀ i t, (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • z i t x) →
      ∀ i (w : List (Fin 3)), w.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
        conjugatingWeight a R x*‖orderedDerivative (w.map axis) (z i t) x‖ ≤
          C*(freq^(q+4)*‖scaledSoundCorrectionOfTimeLayers hT.le (zero_lt_one.trans_le hf) b U hU hUt‖) := by
  obtain ⟨D,hD,hBound⟩ := exists_scaledSoundCorrection_pointwiseWeightedBounds
  let K := (2:ℝ)^(q+4*(q+1)^3)
  refine ⟨K*D,mul_pos (by positivity) hD,?_⟩
  intro T freq a R hT hf ha ha' hR b hqb U hU hUt z hz hZ₀ i w hw t x
  let u (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) := conjugatingWeight a R x • z i t x
  have hu (i : Fin 3) (t : Icc (0:ℝ) T) : Continuous (u i t) :=
    (conjugatingWeight_contDiff a R).continuous.smul (hz i t)
  obtain ⟨B,hB,hBs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (U i) (hU i)
  have hSame : u i t = (B [] t : Space → AcousticFibre) :=
    Measure.eq_of_ae_eq ((hZ₀ i t).symm.trans (hB [] t)) (hu i t) (B [] t).continuous
  have huS : ContDiff ℝ ∞ (u i t) := hSame ▸ hBs [] t
  let A := freq^(q+4)*‖scaledSoundCorrectionOfTimeLayers hT.le (zero_lt_one.trans_le hf) b U hU hUt‖
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (zero_le_one.trans hf) _) (norm_nonneg _)
  have h0 (v : List (Fin 3)) (hv : v.length ≤ q) : ‖orderedDerivative (v.map axis) (u i t) x‖ ≤ D*A :=
    hBound hT hf hqb U hU hUt u hu hZ₀ i v hv t x
  have hRead := weighted_orderedDerivative_le_of_weightedRepresentative ha ha' hR (z i t) (u i t)
    huS (fun _ => rfl) q w hw x (mul_nonneg hD.le hA) h0
  exact hRead.trans_eq (mul_assoc K D A).symm

end ChaplyginBlowup.Acoustic

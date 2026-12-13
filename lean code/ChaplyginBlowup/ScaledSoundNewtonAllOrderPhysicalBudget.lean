import ChaplyginBlowup.NewtonCarlemanOrderReadoutBounds
import ChaplyginBlowup.ScaledSoundTrialTimeLayers
import ChaplyginBlowup.ScaledSoundCorrectionPointwiseBounds
import ChaplyginBlowup.WeightedPhysicalDerivativeWords
import ChaplyginBlowup.ScaledSlabSobolevRestrictionInjectivity

/-! The common Carleman bound controls every order of the same physical
sound field and of its first two time jets. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 21000000 in
theorem exists_weightedSoundTimeJetBounds_of_carlemanOrderNorm :
    ∃ D : ℝ, 0 < D ∧ ∀ {T freq a R radius M : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 0 ≤ M → ∀ {b : ℕ}, 4 ≤ b →
      let p := zero_lt_one.trans_le hf
      let E : Type := ScaledSoundCorrectionSpace hT.le p b
      let X (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le p (b+m)
      let P (m : ℕ) : X m →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      ∀ (v : E), carlemanOrderNorm radius freq P v ≤ ENNReal.ofReal M →
      ∀ (U : Fin 3 → List Space → Trace T EnergySpace),
      (∀ i n t, HasSpatialWeakDerivativesTo n (fun l => U i l t)) →
      (∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U i.castSucc l)) (U i.succ l t) (Icc 0 T) t) →
      U 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b v →
      ∀ (z : Fin 3 → Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ i t, Continuous (z i t)) →
      (∀ i t, (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • z i t x) →
      ∀ m, let A := freq^(m+4)*(M*DerivativeWeight.weight m radius freq)
        (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ A) ∧
        ∀ i (w : List (Fin 3)), w.length ≤ m → ∀ (t : Icc (0:ℝ) T) x,
          conjugatingWeight a R x*‖orderedDerivative (w.map axis) (z i t) x‖ ≤
            (2:ℝ)^(m+4*(m+1)^3)*(D*A) := by
  obtain ⟨D,hD,hPoint⟩ := exists_scaledSoundCorrection_pointwiseWeightedBounds
  refine ⟨D,hD,?_⟩
  intro T freq a R radius M hT hf ha hUpper hR hM b hb p E X P v hv U hU hUt hBase z hz hRep
  have hP (m : ℕ) : Function.Injective (P m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT p 2 (Nat.le_add_right b m)
  obtain ⟨W,hW,hBound⟩ := @exists_orderReadouts_with_carleman_weight_bound E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) X
    (fun m => inferInstanceAs (NormedAddCommGroup (X m))) (fun m => inferInstanceAs (NormedSpace ℝ (X m)))
    radius freq M p hM P hP v hv
  let u (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) := conjugatingWeight a R x • z i t x
  have hu (i : Fin 3) (t : Icc (0:ℝ) T) : Continuous (u i t) :=
    (conjugatingWeight_contDiff a R).continuous.smul (hz i t)
  intro m A
  let Wm := scaledSoundCorrectionOfTimeLayers hT.le p (b+m) U hU hUt
  have hWm : Wm = W m := hP m
    ((lowerScaledSoundCorrectionOfTimeLayers_eq_of_baseTrace hT p b m v U hU hUt hBase).trans (hW m).symm)
  have hOrder : freq^(m+4)*‖Wm‖ ≤ A :=
    mul_le_mul_of_nonneg_left ((congrArg (fun x : X m => ‖x‖) hWm).le.trans (hBound m)) (pow_nonneg p.le _)
  have hbm : m+4 ≤ b+m := by omega
  refine ⟨?_,?_⟩
  · intro i
    have hMono := norm_spatialSobolevTraceSize_monotone (U i) (Nat.le_add_right m 2)
    exact (mul_le_mul_of_nonneg_left hMono angularFourierFactor_pos.le).trans
      ((norm_scaledSoundCorrectionOfTimeLayers_lowPhysical hT hf hbm U hU hUt i).trans hOrder)
  · intro i w hw t x
    obtain ⟨V,hV,hSmooth⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (U i) (hU i)
    have hSame : u i t = (V [] t : Space → AcousticFibre) :=
      Measure.eq_of_ae_eq ((hRep i t).symm.trans (hV [] t)) (hu i t) (V [] t).continuous
    have huS : ContDiff ℝ ∞ (u i t) := hSame ▸ hSmooth [] t
    have hPoint' (l : List (Fin 3)) (hl : l.length ≤ m) :
        ‖orderedDerivative (l.map axis) (u i t) x‖ ≤ D*A :=
      (hPoint hT hf hbm U hU hUt u hu hRep i l hl t x).trans (mul_le_mul_of_nonneg_left hOrder hD.le)
    have hA : 0 ≤ A := (mul_nonneg (pow_nonneg p.le _) (norm_nonneg Wm)).trans hOrder
    exact weighted_orderedDerivative_le_of_weightedRepresentative ha hUpper hR (z i t) (u i t)
      huS (fun _ => rfl) m w hw x (mul_nonneg hD.le hA) hPoint'

end ChaplyginBlowup.Acoustic

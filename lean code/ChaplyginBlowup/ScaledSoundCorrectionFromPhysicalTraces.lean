import ChaplyginBlowup.ScaledSlabSobolevTraceNorm

/-! The same physical solution and its first two rates are an element of
the correction space and retain the original initial acoustic value. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 11500000 in
theorem exists_scaledSoundCorrection_of_physicalTraces {T freq : ℝ}
    (hT : 0 ≤ T) (hf : 0 < freq) (j : ℕ)
    (U V W : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (hW : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t))
    (hUV : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (U w)) (V w t) (Icc 0 T) t)
    (hVW : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (V w)) (W w t) (Icc 0 T) t) :
    ∃ H : ScaledSoundCorrectionSpace hT hf j,
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT hf 2 j t H = U [] t) ∧
      scaledSlabSoundInitial hT hf j H = acousticScalarL2 (U [] (leftEndpoint hT)) ∧
      ∀ C : ℝ, 0 ≤ C → (‖H‖ ≤ C ↔
        ‖scaledSpatialJetTraceOfWeakWords hf U (hU j)‖ ≤ C ∧
        ‖scaledSpatialJetTraceOfWeakWords hf V (hV (j-1))‖ ≤ freq*C ∧
        ‖scaledSpatialJetTraceOfWeakWords hf W (hW (j-2))‖ ≤ freq^2*C) := by
  let X : Fin 3 → List Space → Trace T EnergySpace :=
    Fin.cases U (Fin.cases V (fun _ => W))
  have hX (i : Fin 3) (m : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo m (fun w => X i w t) := by
    fin_cases i
    · exact hU m t
    · exact hV m t
    · exact hW m t
  have hD (i : Fin 2) (w : List Space) (t : Icc (0:ℝ) T) (_ : w.length ≤ j-i.succ.val) :
      HasDerivWithinAt (traceExtension hT (X i.castSucc w)) (X i.succ w t) (Icc 0 T) t := by
    fin_cases i
    · exact hUV w t
    · exact hVW w t
  let H := scaledSlabSobolevOfPhysicalTraces hT hf 2 j X hX hD
  have hValue (t : Icc (0:ℝ) T) : scaledSlabSobolevValue (K := AcousticFibre) hT hf 2 j t H = U [] t :=
    scaledSlabSobolevValue_ofPhysicalTraces hT hf 2 j X hX hD t
  refine ⟨H,hValue,?_,?_⟩
  · change acousticScalarL2 (scaledSlabSobolevValue (K := AcousticFibre) hT hf 2 j (leftEndpoint hT) H) = _
    rw [hValue]
  · intro C hC
    rw [norm_scaledSlabSobolevOfPhysicalTraces_le_iff hT hf hC 2 j X hX hD]
    constructor
    · intro h
      refine ⟨?_,?_,?_⟩
      · simpa only [X,Fin.cases_zero,Fin.val_zero,Nat.sub_zero,pow_zero,one_mul] using h 0
      · have hAt := h 1
        change ‖scaledSpatialJetTraceOfWeakWords hf V (hV (j-1))‖ ≤ freq^1*C at hAt
        simpa only [pow_one] using hAt
      · exact h 2
    · rintro ⟨h₀,h₁,h₂⟩ i
      fin_cases i
      · change ‖scaledSpatialJetTraceOfWeakWords hf U (hU j)‖ ≤ freq^0*C
        simpa only [pow_zero,one_mul] using h₀
      · change ‖scaledSpatialJetTraceOfWeakWords hf V (hV (j-1))‖ ≤ freq^1*C
        simpa only [pow_one] using h₁
      · exact h₂

end ChaplyginBlowup.Acoustic

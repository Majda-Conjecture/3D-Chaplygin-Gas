import ChaplyginBlowup.ScaledSoundLinearReadout
import ChaplyginBlowup.ScaledSoundSourceNewtonReadout

/-! The finite-order physical estimates for one inverse use a single
family of lifts of its original force and of its current background. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 16000000 in
theorem exists_coherentScaledSoundLinearCost_of_physicalBounds
    {T freq G C : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) {b₀ b : ℕ}
    (hb : 1 ≤ b) (hLow : b₀ ≤ b)
    (U F F₁ : List Space → Trace T EnergySpace)
    (hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (hF₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t))
    (hFt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) (Icc 0 T) t)
    (Z : Fin 3 → List Space → Trace T EnergySpace)
    (hZ : ∀ i m t, HasSpatialWeakDerivativesTo m (fun w => Z i w t))
    (hZt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (Z i.castSucc w)) (Z i.succ w t) (Icc 0 T) t) :
    let hp := zero_lt_one.trans_le hf
    let B (m : ℕ) := scaledSoundCorrectionOfTimeLayers hT.le hp (b+m) Z hZ hZt
    let cost (m : ℕ) := Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)
    ∀ (W : ∀ m, ScaledSoundCorrectionSpace hT.le hp (b+m)),
    (∀ m t, scaledSlabSobolevValue (K := AcousticFibre) hT.le hp 2 (b+m) t (W m) = U [] t) →
    (∀ m : ℕ, let j := b+m
      ∃ K D A : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ 0 ≤ A ∧
        A ≤ D*(1+‖spatialSobolevTraceSize (Z 0) (j+2)‖+‖spatialSobolevTraceSize (Z 1) (j+1)‖) ∧
        ‖W m‖ ≤ angularFourierFactor*K*(‖spatialSobolevTraceSize F j‖+
          ‖spatialSobolevTraceSize F₁ (j-1)‖+A*‖spatialSobolevTraceSize F b₀‖) ∧
        K*max 2 (D*(1+2/angularFourierFactor))*freq^(j+b+2) ≤ cost m) →
    ∃ S : ∀ m, ScaledSoundSourceSpace hT.le hp (b+m),
      (∀ m, scaledSoundSourceNewtonReadout hT.le hp (b+m) (S m) = angularFourierFactor • F []) ∧
      ∀ m, ‖W m‖ ≤ cost m*(‖S m‖+(1+‖B (m+2)‖)*‖S 0‖) := by
  intro hp B cost W hW hPhysical
  have hOrder (m : ℕ) : ∃ (S : ScaledSoundSourceSpace hT.le hp (b+m))
      (S₀ : ScaledSoundSourceSpace hT.le hp b),
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT.le hp 1 (b+m) t S = F [] t) ∧
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT.le hp 1 b t S₀ = F [] t) ∧
      ‖W m‖ ≤ cost m*(‖S‖+(1+‖B (m+2)‖)*‖S₀‖) := by
    obtain ⟨K,D,A,hK,hD,hA,hBg,hNorm,hCost⟩ := hPhysical m
    let hAt := exists_scaledSoundLinearReadout_of_physicalBound hT.le hf hb hLow (Nat.le_add_right b m)
      U F F₁ hF hF₁ hFt Z hZ hZt (W m) (hW m) hK hD hA hBg hNorm
    obtain ⟨S,S₀,hS,hS₀,_,hBound⟩ := hAt
    have hCast : b+(m+2) = (b+m)+2 := (Nat.add_assoc b m 2).symm
    have hB : ‖B (m+2)‖ = ‖scaledSoundCorrectionOfTimeLayers hT.le hp ((b+m)+2) Z hZ hZt‖ :=
      congrArg (fun n : ℕ => ‖scaledSoundCorrectionOfTimeLayers hT.le hp n Z hZ hZt‖) hCast
    refine ⟨S,S₀,hS,hS₀,hBound.trans ?_⟩
    exact (mul_le_mul_of_nonneg_right hCost (by positivity)).trans_eq
      (congrArg (fun r : ℝ => cost m*(‖S‖+(1+r)*‖S₀‖)) hB.symm)
  choose S S₀ hS hS₀ hNorm using hOrder
  have hLowReadout (m : ℕ) : S₀ m = S 0 := by
    apply scaledSlabSobolevValue_injective hT hp 1 b
    intro t
    exact (hS₀ m t).trans (hS 0 t).symm
  refine ⟨S,?_,?_⟩
  · intro m
    have hBase : scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 1 (b+m) (S m) = F [] := by
      apply ContinuousMap.ext
      intro t
      exact (scaledSlabSobolevBaseTrace_apply (E := AcousticFibre) hT.le hp 1 (b+m) (S m) t).trans (hS m t)
    exact congrArg (fun f : Trace T EnergySpace => angularFourierFactor • f) hBase
  · intro m
    exact (hNorm m).trans_eq (congrArg (fun r : ℝ => cost m*(‖S m‖+(1+‖B (m+2)‖)*r))
      (congrArg norm (hLowReadout m)))

end ChaplyginBlowup.Acoustic

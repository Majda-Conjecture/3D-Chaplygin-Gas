import ChaplyginBlowup.ScaledSlabSobolevTraceNorm
import ChaplyginBlowup.ScaledSpatialJetUnitFrequencyNorm
import ChaplyginBlowup.ScaledSpatialJetFrequencyComparison

/-! Read the same exterior force and its true first time derivative
in either norm of the manuscript. The combined scaling cost is λ to
the spatial order. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 19000000 in
theorem exists_scaledSoundSource_physicalBudgets {T freq : ℝ}
    (hT : 0 ≤ T) (hf : 1 ≤ freq) {j : ℕ} (hj : 1 ≤ j)
    (F G : List Space → Trace T EnergySpace)
    (hF : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t))
    (hG : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => G w t))
    (hFG : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (F w)) (G w t) (Icc 0 T) t) :
    ∃ H : ScaledSoundSourceSpace hT (zero_lt_one.trans_le hf) j,
      (∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT (zero_lt_one.trans_le hf) 1 j t H = F [] t) ∧
      angularFourierFactor*‖spatialSobolevTraceSize F j‖ ≤ freq^j*‖H‖ ∧
      angularFourierFactor*‖spatialSobolevTraceSize G (j-1)‖ ≤ freq^j*‖H‖ := by
  let hp := zero_lt_one.trans_le hf
  let U : Fin 2 → List Space → Trace T EnergySpace := Fin.cases F (fun _ => G)
  have hU (i : Fin 2) (m : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo m (fun w => U i w t) := by
    fin_cases i
    · exact hF m t
    · exact hG m t
  have hUV (i : Fin 1) (w : List Space) (t : Icc (0:ℝ) T) (_ : w.length ≤ j-i.succ.val) :
      HasDerivWithinAt (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t := by
    fin_cases i
    exact hFG w t
  let H := scaledSlabSobolevOfPhysicalTraces hT hp 1 j U hU hUV
  have hH := (norm_scaledSlabSobolevOfPhysicalTraces_le_iff hT hp (norm_nonneg H) 1 j U hU hUV).mp le_rfl
  have h₀ := hH 0
  change ‖scaledSpatialJetTraceOfWeakWords hp F (hF j)‖ ≤ freq^0*‖H‖ at h₀
  rw [pow_zero,one_mul] at h₀
  have h₁ := hH 1
  change ‖scaledSpatialJetTraceOfWeakWords hp G (hG (j-1))‖ ≤ freq^1*‖H‖ at h₁
  rw [pow_one] at h₁
  refine ⟨H,fun t => scaledSlabSobolevValue_ofPhysicalTraces hT hp 1 j U hU hUV t,?_,?_⟩
  · rw [← norm_scaledSpatialJetTraceOfWeakWords_one F (hF j)]
    exact (scaledSpatialJetTraceOfWeakWords_compare_one hf F (hF j)).2.trans
      (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hp.le _))
  · rw [← norm_scaledSpatialJetTraceOfWeakWords_one G (hG (j-1))]
    refine (scaledSpatialJetTraceOfWeakWords_compare_one hf G (hG (j-1))).2.trans
      ((mul_le_mul_of_nonneg_left h₁ (pow_nonneg hp.le _)).trans_eq ?_)
    rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hj]

end ChaplyginBlowup.Acoustic

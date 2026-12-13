import ChaplyginBlowup.ScaledSlabSobolevBaseTrace

/-! Normalize the ambient physical source by the manuscript's Fourier
factor. Its value norm is then dominated by the original source norm. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 9500000 in
theorem norm_angularScaledSlabSobolevBaseTrace_le
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (q m : ℕ)
    (U : scaledSlabSobolevGraph E hT hf q m) :
    ‖angularFourierFactor • scaledSlabSobolevBaseTrace (E := E) hT hf q m U‖ ≤ ‖U‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg U)).mpr
  intro t
  let j : SpatialJetIndex m := ⟨0,Fin.elim0⟩
  let u : scaledSpatialJetGraph (K := E) freq m := U.1 0 t
  rw [ContinuousMap.smul_apply,scaledSlabSobolevBaseTrace_apply]
  change ‖angularFourierFactor • spatialJetRead freq m j u.1‖ ≤ ‖U‖
  have hj : spatialJetNormFactor freq m j = angularFourierFactor := by
    have hzero : j.1.val = 0 := rfl
    simp only [spatialJetNormFactor,hzero,Nat.choose_zero_right,Nat.cast_one,Real.sqrt_one,
      pow_zero,mul_one]
  change ‖angularFourierFactor • ((spatialJetNormFactor freq m j)⁻¹ • u.1.ofLp j)‖ ≤ ‖U‖
  rw [hj,smul_smul,mul_inv_cancel₀ angularFourierFactor_pos.ne',one_smul]
  exact (PiLp.norm_apply_le u.1 j).trans
    (((U.1 0).norm_coe_le_norm t).trans (norm_le_pi_norm U.1 0))

end ChaplyginBlowup.Acoustic

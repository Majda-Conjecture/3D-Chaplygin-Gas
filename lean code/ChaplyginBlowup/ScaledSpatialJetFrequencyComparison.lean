import ChaplyginBlowup.ScaledSpatialJetTrace

/-! The two norms compare on the same physical weak derivatives. The
scaling cost is the manuscript's frequency to the spatial order. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Sobolev

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

set_option maxHeartbeats 11000000 in
theorem scaledSpatialJetTraceOfWeakWords_compare_one {T freq : ℝ} (hf : 1 ≤ freq) {m : ℕ}
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun w => U w t)) :
    let hPos := zero_lt_one.trans_le hf
    let A := scaledSpatialJetTraceOfWeakWords hPos U hU
    let B := scaledSpatialJetTraceOfWeakWords zero_lt_one U hU
    ‖A‖ ≤ ‖B‖ ∧ ‖B‖ ≤ freq^m*‖A‖ := by
  intro hp A B
  have hInv : freq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf
  have hInvN : 0 ≤ freq⁻¹ := inv_nonneg.mpr hp.le
  have hFreqN : 0 ≤ freq^m := pow_nonneg hp.le _
  let W (w : SpatialJetIndex m) (t : Icc (0:ℝ) T) :=
    angularFourierFactor^2*(m.choose w.1.val:ℝ)*‖U ((List.ofFn w.2).map axis) t‖^2
  have hN (w : SpatialJetIndex m) (t : Icc (0:ℝ) T) : 0 ≤ W w t := by
    dsimp only [W]
    positivity
  have hA (t : Icc (0:ℝ) T) :
      ‖A t‖^2 = ∑ w : SpatialJetIndex m, W w t*(freq⁻¹^w.1.val)^2 := by
    rw [norm_sq_scaledSpatialJetTraceOfWeakWords]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [W]
    ring
  have hB (t : Icc (0:ℝ) T) : ‖B t‖^2 = ∑ w : SpatialJetIndex m, W w t := by
    rw [norm_sq_scaledSpatialJetTraceOfWeakWords]
    simp only [inv_one,one_pow,mul_one,W]
  constructor
  · apply (ContinuousMap.norm_le A (norm_nonneg B)).mpr
    intro t
    refine (le_of_sq_le_sq ?_ (norm_nonneg (B t))).trans (B.norm_coe_le_norm t)
    rw [hA,hB]
    apply Finset.sum_le_sum
    intro w _
    have hk : (freq⁻¹^w.1.val)^2 ≤ 1 :=
      pow_le_one₀ (pow_nonneg hInvN _) (pow_le_one₀ hInvN hInv)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk (hN w t)
  · apply (ContinuousMap.norm_le B (mul_nonneg hFreqN (norm_nonneg A))).mpr
    intro t
    have hPoint : ‖B t‖ ≤ freq^m*‖A t‖ := by
      apply le_of_sq_le_sq _ (mul_nonneg hFreqN (norm_nonneg (A t)))
      rw [mul_pow,hB,hA,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      have hPower : freq^w.1.val ≤ freq^m :=
        pow_le_pow_right₀ hf (Nat.le_of_lt_succ w.1.isLt)
      have hRatio : 1 ≤ freq^m*freq⁻¹^w.1.val := by
        rw [inv_pow,← div_eq_mul_inv]
        exact (one_le_div (pow_pos hp _)).mpr hPower
      calc
        W w t = W w t*(1:ℝ)^2 := by ring
        _ ≤ W w t*(freq^m*freq⁻¹^w.1.val)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hRatio _) (hN w t)
        _ = _ := by rw [mul_pow]; ring
    exact hPoint.trans (mul_le_mul_of_nonneg_left (A.norm_coe_le_norm t) hFreqN)

end ChaplyginBlowup.Sobolev

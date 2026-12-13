import ChaplyginBlowup.ClosedSlabPhysicalL2Jets
import ChaplyginBlowup.ScaledSlabSobolevTraceNorm
import Mathlib.Data.Nat.Choose.Sum

/-! Read the actual fields in the scaled Sobolev graph. The spatial
Fourier polynomial contributes at most `2^j` and the time and spatial
powers of the frequency cancel separately. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray Sobolev TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem spatialJetIndex_sum_choose (j : ℕ) :
    ∑ w : SpatialJetIndex j, (j.choose w.1.val:ℝ) = (4:ℝ)^j := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Fintype.card_fun,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun k => (3:ℝ)^k*(j.choose k:ℝ))]
  simpa only [one_pow,mul_one,one_mul,mul_comm,show (3:ℝ)+1 = 4 by norm_num] using (add_pow (3:ℝ) 1 j).symm

omit [CompleteSpace E] in
set_option maxHeartbeats 9000000 in
theorem norm_scaledSpatialJetTrace_le_of_scaled_words {T freq M : ℝ} (hf : 0 < freq)
    (hM : 0 ≤ M) (j : ℕ) (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo j (fun w => U w t))
    (hNorm : ∀ (m : ℕ), m ≤ j → ∀ (w : Fin m → Fin 3) (t : Icc (0:ℝ) T),
      ‖U ((List.ofFn w).map axis) t‖ ≤ freq^m*M) :
    ‖scaledSpatialJetTraceOfWeakWords hf U hU‖ ≤ angularFourierFactor*(2:ℝ)^j*M := by
  have hC : 0 ≤ angularFourierFactor*(2:ℝ)^j*M := by
    have := angularFourierFactor_pos
    positivity
  apply (ContinuousMap.norm_le _ hC).mpr
  intro t
  apply le_of_sq_le_sq _ hC
  rw [norm_sq_scaledSpatialJetTraceOfWeakWords hf U hU t]
  calc
    _ ≤ ∑ w : SpatialJetIndex j, angularFourierFactor^2*(j.choose w.1.val:ℝ)*M^2 := by
      apply sum_le_sum
      intro w _
      let m := w.1.val
      have h := hNorm m (Nat.le_of_lt_succ w.1.isLt) w.2 t
      have h0 : (freq⁻¹)^m*‖U ((List.ofFn w.2).map axis) t‖ ≤ M := by
        calc
          _ ≤ (freq⁻¹)^m*(freq^m*M) :=
            mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.mpr hf.le) _)
          _ = _ := by rw [← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hf.ne'),one_mul]
      have hSq := pow_le_pow_left₀ (show
        0 ≤ (freq⁻¹)^m*‖U ((List.ofFn w.2).map axis) t‖ by positivity) h0 2
      rw [mul_pow] at hSq
      exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hSq (by positivity))
    _ = (angularFourierFactor^2*M^2)*(4:ℝ)^j := by
      rw [← spatialJetIndex_sum_choose j,Finset.mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = (angularFourierFactor*(2:ℝ)^j*M)^2 := by
      have hPow : (4:ℝ)^j = ((2:ℝ)^j)^2 := by
        rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul, Nat.mul_comm 2 j, pow_mul]
      rw [hPow]
      ring

set_option maxHeartbeats 12500000 in
/-- The order-`j` graph of a jointly smooth physical field on the
whole slab. The extra membership grade has no role in the norm bound. -/
theorem exists_scaledSlabSobolevGraph_of_actualSlices
    {T freq M : ℝ} (hT : 0 < T) (hf : 0 < freq) (hM : 0 ≤ M) (q j : ℕ)
    (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (B : ℕ → ℕ → ℝ) (hB : ∀ i ≤ q+1, ∀ m, 0 ≤ B i m)
    (hJets : ∀ i ≤ q+1, ∀ (t : Icc (0:ℝ) T) m,
      let J := iteratedFDeriv ℝ m (profileSlabTimeSlice T F i t)
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ B i m)
    (hBudget : ∀ i ≤ q, ∀ m ≤ j-i, B i m ≤ freq^(i+m)*M) :
    ∃ H : scaledSlabSobolevGraph E hT.le hf q j,
      (∀ t : Icc (0:ℝ) T, (scaledSlabSobolevValue (K := E) hT.le hf q j t H : Space → E)
        =ᵐ[volume] fun x => F (t,x)) ∧
      ‖H‖ ≤ angularFourierFactor*(2:ℝ)^j*M := by
  obtain ⟨U,hRead,hWeak,hRate,hNorm⟩ := exists_closedSlab_physicalL2Jets_to hT q F hF B hB hJets
  let hD (i : Fin q) (l : List Space) (t : Icc (0:ℝ) T) (_ : l.length ≤ j-i.succ.val) :=
    hRate i l t
  let H := scaledSlabSobolevOfPhysicalTraces hT.le hf q j U hWeak hD
  have hC : 0 ≤ angularFourierFactor*(2:ℝ)^j*M := by
    have := angularFourierFactor_pos
    positivity
  refine ⟨H,?_,?_⟩
  · intro t
    rw [scaledSlabSobolevValue_ofPhysicalTraces hT.le hf q j U hWeak hD]
    have hz : profileSlabTimeSlice T F 0 t = fun x => F (t,x) := by
      funext x
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
    simpa only [Fin.val_zero,orderedDerivative,hz] using hRead 0 [] t
  · apply (norm_scaledSlabSobolevOfPhysicalTraces_le_iff hT.le hf hC q j U hWeak hD).mpr
    intro i
    let m := j-i.val
    have h := norm_scaledSpatialJetTrace_le_of_scaled_words hf
      (mul_nonneg (pow_nonneg hf.le _) hM) m (U i) (hWeak i m) (fun n hn w t => by
        refine (hNorm i n w t).trans ((hBudget i.val (by omega) n hn).trans_eq ?_)
        rw [pow_add]
        ring)
    refine h.trans ?_
    calc
      _ = freq^i.val*(angularFourierFactor*(2:ℝ)^m*M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le j i.val))
            angularFourierFactor_pos.le) hM)
        (pow_nonneg hf.le _)

end ChaplyginBlowup.Acoustic

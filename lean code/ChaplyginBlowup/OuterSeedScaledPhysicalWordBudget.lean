import ChaplyginBlowup.ScaledSlabSobolevTraceNorm
import ChaplyginBlowup.SeedPolynomialScaleArithmetic
import ChaplyginBlowup.SeedGevreyFromCoordinateJets

/-! The physical time and space frequency factors cancel inside the
manuscript Sobolev graph. Summing its three-dimensional coordinate words
and binomial weights costs exactly 2 to the spatial order. -/
noncomputable section
open Set Finset MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev

private theorem seed_weighted_word_count (d : ℕ) :
    ∑ w : SpatialJetIndex d, (d.choose w.1.val:ℝ) = (4:ℝ)^d := by
  simp only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (3:ℝ)^k*(d.choose k:ℝ))]
  simpa only [one_pow,mul_one,show (3:ℝ)+1=4 by norm_num] using (add_pow (3:ℝ) 1 d).symm

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 5000000 in
theorem scaled_seed_graph_le_of_physical_words {T freq H : ℝ} (ht : 0 ≤ T) (hf : 0 < freq) (hH : 0 ≤ H)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (q j : ℕ)
    (U : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 E))
    (weak : ∀ i m t, HasSpatialWeakDerivativesTo m (fun l => U i l t))
    (rate : ∀ (i : Fin q) l (t : Set.Icc (0:ℝ) T), l.length ≤ j-i.succ.val →
      HasDerivWithinAt (traceExtension ht (U i.castSucc l)) (U i.succ l t) (Set.Icc 0 T) t)
    (h : ∀ (i : Fin (q+1)) (l : List (Fin 3)), l.length ≤ j-i.val → ∀ (t : Set.Icc (0:ℝ) T),
      ‖U i (l.map axis) t‖ ≤ freq^(i.val+l.length)*H) :
    ‖scaledSlabSobolevOfPhysicalTraces ht hf q j U weak rate‖ ≤ angularFourierFactor*2^j*H := by
  have hAng := angularFourierFactor_pos
  apply (norm_scaledSlabSobolevOfPhysicalTraces_le_iff ht hf (by positivity) q j U weak rate).mpr
  intro i
  let d := j-i.val
  let K := angularFourierFactor*(freq^i.val*H)
  have k0 : 0 ≤ K := mul_nonneg angularFourierFactor_pos.le (mul_nonneg (pow_nonneg hf.le _) hH)
  have each (t : Set.Icc (0:ℝ) T) (w : SpatialJetIndex d) :
      (angularFourierFactor^2*(d.choose w.1.val:ℝ)*(freq⁻¹^w.1.val)^2*‖U i ((List.ofFn w.2).map axis) t‖^2) ≤
        (d.choose w.1.val:ℝ)*K^2 := by
    have b : ‖U i ((List.ofFn w.2).map axis) t‖ ≤ freq^(i.val+w.1.val)*H := by
      simpa only [List.length_ofFn] using h i (List.ofFn w.2)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt) t
    have cancel : (freq⁻¹)^w.1.val*(freq^(i.val+w.1.val)*H) = freq^i.val*H := by
      rw [inv_pow,pow_add]
      field_simp
    have u := (mul_le_mul_of_nonneg_left b (pow_nonneg (inv_nonneg.mpr hf.le) _)).trans_eq cancel
    have sq := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (inv_nonneg.mpr hf.le) _) (norm_nonneg _)) u 2
    calc
      _ = ((d.choose w.1.val:ℝ)*angularFourierFactor^2)*((freq⁻¹)^w.1.val*‖U i ((List.ofFn w.2).map axis) t‖)^2 := by ring
      _ ≤ ((d.choose w.1.val:ℝ)*angularFourierFactor^2)*(freq^i.val*H)^2 := mul_le_mul_of_nonneg_left sq (by positivity)
      _ = _ := by dsimp only [K]; ring
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have sum := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (SpatialJetIndex d))) => each t w)
  rw [← Finset.sum_mul,seed_weighted_word_count] at sum
  have squared : ‖scaledSpatialJetTraceOfWeakWords hf (U i) (weak i d) t‖^2 ≤ ((2:ℝ)^d*K)^2 := by
    rw [norm_sq_scaledSpatialJetTraceOfWeakWords]
    apply sum.trans_eq
    have four : ((2:ℝ)^d)^2 = 4^d := by
      rw [← pow_mul,Nat.mul_comm d 2,pow_mul]
      norm_num
    exact (congrArg (fun x : ℝ => x*K^2) four.symm).trans (mul_pow ((2:ℝ)^d) K 2).symm
  have bound := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) k0)).mp squared
  have exp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le j i.val)
  calc
    _ ≤ (2:ℝ)^d*K := bound
    _ ≤ (2:ℝ)^j*K := mul_le_mul_of_nonneg_right exp k0
    _ = _ := by dsimp only [K]; ring

end ChaplyginBlowup.Seed

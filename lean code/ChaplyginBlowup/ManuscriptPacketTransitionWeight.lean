import ChaplyginBlowup.ManuscriptPacketCutoffs
import ChaplyginBlowup.GevreyTwo
import ChaplyginBlowup.DerivativeWeightRingInverseRecurrence

/-! The scalar transition of the pinned cutoff has the original Gevrey-2
order. The denominator bound controls its reciprocal on the whole line. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.ManuscriptPacketCutoff

open DerivativeWeight

theorem flat_gevrey : GevreyTwo expNegInvGlue := by
  refine ⟨expNegInvGlue.contDiff,1,16,zero_le_one,by norm_num,?_⟩
  intro m x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,one_mul]
  exact GevreyCutoff.expNegInvGlue_gevrey_bound m x

set_option maxHeartbeats 17000000 in
theorem radialTransition_gevrey : GevreyTwo radialTransition := by
  let f (s : ℝ) := expNegInvGlue (1-s)
  let L := -(ContinuousLinearMap.id ℝ ℝ)
  have hf : GevreyTwo f := by
    have h := flat_gevrey.affine L 1
    have he : (fun s : ℝ => expNegInvGlue (L s+1)) = f := by
      funext s
      simp only [L,neg_apply,id_apply,f,sub_eq_add_neg,add_comm]
    exact he ▸ h
  obtain ⟨B,R,hB,hR,hfB⟩ := hf.estimates
  let r := max R 16
  have hr : 0 < r := (by norm_num : (0:ℝ) < 16).trans_le (le_max_right _ _)
  have hDen : ContDiff ℝ ∞ flatDenominator := hf.smooth.add expNegInvGlue.contDiff
  have hD (s : ℝ) : 0 < flatDenominator s := (Real.exp_pos _).trans_le (flatDenominator_lower s)
  have hJet (j : ℕ) (s : ℝ) : ‖iteratedFDeriv ℝ j flatDenominator s‖ ≤ (B+1)*weight j 0 r := by
    change ‖iteratedFDeriv ℝ j (f+expNegInvGlue) s‖ ≤ _
    have hj : (j:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl j
    rw [iteratedFDeriv_add_apply (hf.smooth.contDiffAt.of_le hj) (expNegInvGlue.contDiff.contDiffAt.of_le hj)]
    have hfR : ‖iteratedFDeriv ℝ j f s‖ ≤ B*weight j 0 r := (hfB j s).trans (by
      simp only [weight,zero_mul,Real.exp_zero,mul_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR (le_max_left R (16:ℝ)) j) hB) (sq_nonneg _))
    have hgR : ‖iteratedFDeriv ℝ j expNegInvGlue s‖ ≤ weight j 0 r := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
      refine (GevreyCutoff.expNegInvGlue_gevrey_bound j s).trans ?_
      simp only [weight,zero_mul,Real.exp_zero,mul_one]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (le_max_right R (16:ℝ)) j)
        (sq_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add hfR hgR).trans_eq (by ring))
  let N (s : ℝ) := (flatDenominator s)⁻¹
  have hNs : ContDiff ℝ ∞ N := hDen.inv fun s => (hD s).ne'
  have hN : GevreyTwo N := by
    refine ⟨hNs,2*Real.exp 2,2*r*(1+Real.exp 2*(B+1)),by positivity,by positivity,?_⟩
    intro m s
    have hInv : ‖Ring.inverse (flatDenominator s)‖ ≤ Real.exp 2 := by
      rw [Ring.inverse_eq_inv,Real.norm_of_nonneg (inv_nonneg.mpr (hD s).le)]
      have hExp : (Real.exp (-2))⁻¹ = Real.exp 2 := by rw [← Real.exp_neg]; norm_num
      exact ((inv_le_inv₀ (hD s) (Real.exp_pos _)).mpr (flatDenominator_lower s)).trans_eq hExp
    have h := norm_iteratedFDerivWithin_ringInverse_le_weight_recurrence uniqueDiffOn_univ (mem_univ s)
      flatDenominator hDen.contDiffOn (fun y _ => isUnit_iff_ne_zero.mpr (hD y).ne')
      (A := 0) (B := B+1) (r := r) le_rfl (by positivity) (Real.exp_pos _).le hr hInv
      (fun j _ => by simpa only [iteratedFDerivWithin_univ] using hJet j s) m
    simpa only [Ring.inverse_eq_inv,iteratedFDerivWithin_univ,weight,zero_mul,Real.exp_zero,mul_one,
      norm_one,N,← mul_assoc] using h
  have he : radialTransition = (fun s => f s*N s) := funext fun _ => div_eq_mul_inv _ _
  rw [he]
  exact hf.mul hN

end ChaplyginBlowup.ManuscriptPacketCutoff

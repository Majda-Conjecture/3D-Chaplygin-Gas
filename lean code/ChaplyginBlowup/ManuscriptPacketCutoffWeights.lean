import ChaplyginBlowup.ManuscriptPacketTransitionWeight
import ChaplyginBlowup.DerivativeWeightComposition
import ChaplyginBlowup.DerivativeWeightProduct

/-! The two literal cutoff functions have second-order Gevrey bounds.
The squared-radius composition is estimated on a fixed ball and the
original functions vanish on a neighborhood of the complement. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.ManuscriptPacketCutoff

open DerivativeWeight

set_option maxHeartbeats 22000000 in
private theorem gevreyTwo_of_supported_normSq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ℝ → ℝ) (hg : GevreyTwo g) {r : ℝ} (hr : r < 1)
    (hSupp : tsupport (fun x : E => g (‖x‖^2)) ⊆ Metric.closedBall (0:E) r) :
    GevreyTwo (fun x : E => g (‖x‖^2)) := by
  obtain ⟨C,R,hC,hR,hG⟩ := hg.estimates
  let S : Set E := Metric.ball 0 1
  let q (x : E) := ‖x‖^2
  let I := (id : E → E)
  have hO : IsOpen S := Metric.isOpen_ball
  have hq : ContDiff ℝ ∞ q := contDiff_norm_sq ℝ
  refine ⟨hg.smooth.comp hq,C,3*R+2,hC,by positivity,?_⟩
  intro m x
  by_cases hx : x ∈ S
  · have hId (n : ℕ) : ‖iteratedFDerivWithin ℝ n I S x‖ ≤ 1*weight n 0 1 := by
      rw [(iteratedFDerivWithin_of_isOpen n hO) hx]
      rcases n with _ | n
      · have hNorm : ‖x‖ < 1 := by
          simpa only [S,Metric.mem_ball,dist_zero_right] using hx
        simpa [I,norm_iteratedFDeriv_zero,weight] using hNorm.le
      rcases n with _ | n
      · rw [norm_iteratedFDeriv_one]
        simpa only [I,fderiv_id,weight,one_pow,zero_mul,Real.exp_zero,mul_one,Nat.zero_add,
          Nat.factorial_one,Nat.cast_one,one_mul]
          using (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1)
      · have hF : fderiv ℝ I = fun _ => ContinuousLinearMap.id ℝ E := funext fun _ => fderiv_id
        rw [← norm_iteratedFDeriv_fderiv,hF,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
        unfold weight
        positivity
    have hqBound (n : ℕ) : ‖iteratedFDerivWithin ℝ n q S x‖ ≤ 3*weight n 0 1 := by
      have he : q = (fun x : E => innerSL ℝ (I x) (I x)) := by
        funext y
        exact (real_inner_self_eq_norm_sq y).symm
      rw [he]
      have h := norm_iteratedFDerivWithin_bilinear_le_weight (innerSL ℝ (E := E))
        (norm_innerSL_le ℝ) hx hO.uniqueDiffOn contDiff_id.contDiffOn contDiff_id.contDiffOn
        (A := 0) (R := 1) (S := 1) (C := 1) (D := 1) le_rfl zero_le_one zero_le_one
        zero_le_one zero_le_one hId hId n
      simpa only [mul_one,max_self] using h
    have h := norm_iteratedFDerivWithin_comp_le_weight (f := q) (g := g) hx hO.uniqueDiffOn
      uniqueDiffOn_univ (mapsTo_univ _ _) hq.contDiffOn hg.smooth.contDiffOn (A := 0) (C := C) (D := 3)
      (R := 1) (S := R) le_rfl hC (by norm_num) zero_le_one hR
      (fun n => by simpa only [iteratedFDerivWithin_univ,weight,zero_mul,Real.exp_zero,mul_one,← mul_assoc] using hG n (q x))
      (fun n _ => hqBound n) m
    rw [(iteratedFDerivWithin_of_isOpen m hO) hx] at h
    simpa only [Function.comp_def,weight,zero_mul,Real.exp_zero,mul_one,one_mul,← mul_assoc] using h
  · have hNorm : 1 ≤ ‖x‖ := by simpa only [S,Metric.mem_ball,dist_zero_right,not_lt] using hx
    have hOutside : x ∈ (Metric.closedBall (0:E) r)ᶜ := by
      simpa only [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le] using hr.trans_le hNorm
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ (Metric.closedBall (0:E) r)ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds hOutside
    have hEq : (fun y : E => g (‖y‖^2)) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
      hNear.mono fun y hy => Function.notMem_support.mp (fun hc => hy (hSupp (subset_tsupport _ hc)))
    rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds]
    cases m with
    | zero => simpa [norm_iteratedFDeriv_zero] using hC
    | succ m =>
      simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      positivity

set_option maxHeartbeats 9500000 in
theorem spatialCutoff_gevrey : GevreyTwo spatialCutoff := by
  let b : ℝ := (1/4)^2
  let d : ℝ := (3/8)^2-b
  let g (s : ℝ) := radialTransition ((s-b)/d)
  let L := (d⁻¹) • ContinuousLinearMap.id ℝ ℝ
  have hg : GevreyTwo g := by
    have he : (fun s => radialTransition (L s+(-b)/d)) = g := by
      funext s
      congr 1
      simp only [L,smul_apply,id_apply,smul_eq_mul,div_eq_inv_mul]
      ring
    exact he ▸ radialTransition_gevrey.affine L ((-b)/d)
  exact gevreyTwo_of_supported_normSq g hg (by norm_num : (3:ℝ)/8 < 1) spatialCutoff_properties.2.2.2.2

set_option maxHeartbeats 9300000 in
theorem angularBump_gevrey : GevreyTwo angularBump := by
  let g (s : ℝ) := Real.exp 1*expNegInvGlue (1-4*s)
  let L := (-4:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hConst : GevreyTwo (fun _ : ℝ => Real.exp 1) := by
    refine ⟨contDiff_const,Real.exp 1,1,(Real.exp_pos _).le,zero_le_one,?_⟩
    intro m s
    cases m with
    | zero => simp [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    | succ m => simp [iteratedFDeriv_succ_const]; positivity
  have hAff : GevreyTwo (fun s : ℝ => expNegInvGlue (1-4*s)) := by
    have he : (fun s => expNegInvGlue (L s+1)) = (fun s => expNegInvGlue (1-4*s)) := by
      funext s
      congr 1
      simp only [L,smul_apply,id_apply,smul_eq_mul]
      ring
    exact he ▸ flat_gevrey.affine L 1
  have hg : GevreyTwo g := hConst.mul hAff
  have he : (fun x : ℝ => g (‖x‖^2)) = angularBump := by
    funext x
    simp only [g,angularBump,Real.norm_eq_abs,sq_abs]
  have hSupp : tsupport (fun x : ℝ => g (‖x‖^2)) ⊆ Metric.closedBall 0 (1/2) := by
    rw [he]
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le]
    have h := angularBump_properties.2.2.2.2 hx
    exact ⟨by linarith only [h.1],h.2⟩
  exact he ▸ gevreyTwo_of_supported_normSq g hg (by norm_num) hSupp

end ChaplyginBlowup.ManuscriptPacketCutoff

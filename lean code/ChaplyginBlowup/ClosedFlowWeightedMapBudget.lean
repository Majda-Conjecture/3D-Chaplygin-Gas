import ChaplyginBlowup.WeightedFlowMeasure
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema
import ChaplyginBlowup.ClosedFlowZeroOrderEnvelope

/-! Weighted changes of variables along the exact closed flow use only
the same flow norm, displacement, and physical weight radius. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 11000000 in
theorem ClosedSlabFlowRegularity.weighted_map_between_times_le_exp
    {T : ℝ} (hT : 0 < T) (Φ : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space}
    {K a R M C G : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 0 < R) (hM : 0 ≤ M) (hC : 1 ≤ C) (hG : 1 ≤ G)
    (hKcap : K ≤ Real.exp (C*G)) (hDcap : 1+M*T/R ≤ Real.exp (C*G)) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    ClosedSlabFlowRegularity T X v →
    (∀ t : I, ContDiff ℝ 1 (Φ t : Space → Space) ∧ ContDiff ℝ 1 ((Φ t).symm : Space → Space)) →
    (∀ z ∈ S, ‖velocityJacobian X z‖ ≤ K ∧ ‖inverseFlowJacobian X z‖ ≤ K) →
    (∀ (t : I) x, ‖v (t,x)‖ ≤ M) →
    ∀ (s t : I), μ.map ((Φ t : Space → Space) ∘ ((Φ s).symm : Space → Space)) ≤
      ENNReal.ofReal (Real.exp (32*C*G)) • μ := by
  intro I S X μ hFlow hFaces hJac hV s t
  have hRaw (r τ : I) (x : Space) (h : (r:ℝ) ≤ τ) : ‖X (τ,x)-X (r,x)‖ ≤ M*((τ:ℝ)-(r:ℝ)) := by
    let J := Icc (r:ℝ) (τ:ℝ)
    have hSub : J ⊆ I := fun _ hw => ⟨r.property.1.trans hw.1,hw.2.trans τ.property.2⟩
    have hRate (u : ℝ) (hu : u ∈ J) : HasDerivWithinAt (fun k => X (k,x)) (v (u,X (u,x))) J u :=
      (hFlow.path_rate ⟨u,hSub hu⟩ x).mono hSub
    exact norm_image_sub_le_of_norm_deriv_le_segment' hRate
      (fun u hu => hV ⟨u,hSub ⟨hu.1,hu.2.le⟩⟩ _) τ (right_mem_Icc.mpr h)
  have hDisp (x : Space) : ‖Φ s ((Φ t).symm x)-x‖ ≤ M*T := by
    let y := (Φ t).symm x
    have hy : X (t,y) = x := (Φ t).apply_symm_apply x
    change ‖X (s,y)-x‖ ≤ _
    rw [← hy]
    by_cases h : (t:ℝ) ≤ s
    · exact (hRaw t s y h).trans (mul_le_mul_of_nonneg_left (by linarith only [s.property.2,t.property.1]) hM)
    · rw [norm_sub_rev]
      exact (hRaw s t y (le_of_not_ge h)).trans
        (mul_le_mul_of_nonneg_left (by linarith only [s.property.1,t.property.2]) hM)
  have hInv (u : I) (x : Space) : ‖fderiv ℝ ((Φ u).symm : Space → Space) x‖ ≤ K := by
    have hEq := inverseFlowJacobian_eq_fderiv_symm Φ u ((Φ u).symm x)
      ((hFaces u).1.differentiable (by norm_num)) ((hFaces u).2.differentiable (by norm_num))
    rw [(Φ u).apply_symm_apply] at hEq
    rw [← hEq]
    exact (hJac ((u:ℝ),(Φ u).symm x) ⟨u.property,mem_univ _⟩).2
  have hMap := map_conjugatingWeight_le_completeFlow (fun u : I => (Φ u : Space → Space))
    (fun u : I => ((Φ u).symm : Space → Space)) (fun u => (hFaces u).1) (fun u => (hFaces u).2)
    (fun u => (Φ u).apply_symm_apply) (fun u => (Φ u).symm_apply_apply) hK
    (fun u x => (hJac ((u:ℝ),x) ⟨u.property,mem_univ x⟩).1) hInv s t ha hR hDisp
  let B := (1+M*T/R)^(2*a)*(6*K^6)
  have hD : 1 ≤ 1+M*T/R := le_add_of_nonneg_right (div_nonneg (mul_nonneg hM hT.le) hR.le)
  have hE : 1 ≤ Real.exp (C*G) := Real.one_le_exp (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hG))
  have hS : B^(1/2:ℝ) ≤ Real.exp (16*C*G) := by
    simpa only [one_mul,mul_one] using closedFlow_zeroDisplacementCost_le_exp zero_le_one ha ha'
      hC hG hD hK zero_le_one hE hDcap hKcap hE
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hSquare : (B^(1/2:ℝ))^2 = B := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hB,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,Real.rpow_one]
  have hCost : B ≤ Real.exp (32*C*G) := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hB _) hS 2
    rw [hSquare,← Real.exp_nat_mul] at h
    exact h.trans_eq (by congr 1; push_cast; ring)
  refine hMap.trans (Measure.le_iff'.mpr fun s => ?_)
  rw [Measure.smul_apply,Measure.smul_apply]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCost) le_rfl

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.WeightedFlowJacobianTimeJets
import ChaplyginBlowup.ManuscriptFlowOrderEnvelope
import ChaplyginBlowup.DerivativeWeightOrderEnvelope

/-! The time rates of both actual particle Jacobians have one common
logarithmic derivative bound, with the original matrix multiplication order. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 13500000 in
theorem closedSlabFlow_jacobianTimeRates_orderEnvelope
    {T : ℝ} {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v) (hv : ContDiff ℝ 2 v)
    {a R C G : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G) :
    let I := Icc (0:ℝ) T
    let χ := conjugatingWeight a R
    let M := velocityJacobian v ∘ flowLift X
    let N := materialDerivative v (velocityJacobian v) ∘ flowLift X
    let F := velocityJacobian X
    let Q := inverseFlowJacobian X
    let F₁ (z : SpaceTime) := M z*F z
    let F₂ (z : SpaceTime) := (N z+M z*M z)*F z
    let Q₁ (z : SpaceTime) := -(Q z*M z)
    let Q₂ (z : SpaceTime) := Q z*(M z*M z-N z)
    (∀ t : I, ContDiff ℝ ∞ (fun x => M (t,x)) ∧ ContDiff ℝ ∞ (fun x => N (t,x)) ∧
      ContDiff ℝ ∞ (fun x => F (t,x)) ∧ ContDiff ℝ ∞ (fun x => Q (t,x))) →
    (∀ (t : I) (m : ℕ) x, let B := Real.exp (C*G*((m:ℝ)+1)^16)
      ‖iteratedFDeriv ℝ m (fun y => M (t,y)) x‖ ≤ B ∧
      ‖iteratedFDeriv ℝ m (fun y => F (t,y)) x‖ ≤ B ∧
      ‖iteratedFDeriv ℝ m (fun y => Q (t,y)) x‖ ≤ B) →
    (∀ (t : I) (m : ℕ), let B := ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^16))
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => M (t,y)) x) 2 volume ≤ B ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => N (t,y)) x) 2 volume ≤ B) →
    (∀ (t : I) x,
      HasDerivWithinAt (fun s => F (s,x)-1) (F₁ (t,x)) I t ∧ HasDerivWithinAt (fun s => F₁ (s,x)) (F₂ (t,x)) I t ∧
      HasDerivWithinAt (fun s => Q (s,x)-1) (Q₁ (t,x)) I t ∧ HasDerivWithinAt (fun s => Q₁ (s,x)) (Q₂ (t,x)) I t) ∧
    ∀ (t : I) (m : ℕ),
      let B := ENNReal.ofReal (Real.exp (((2:ℝ)^16+16)*C*G*((m:ℝ)+1)^16))
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => F₁ (t,y)) x) 2 volume ≤ B ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => F₂ (t,y)) x) 2 volume ≤ B ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => Q₁ (t,y)) x) 2 volume ≤ B ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => Q₂ (t,y)) x) 2 volume ≤ B := by
  intro I χ M N F Q F₁ F₂ Q₁ Q₂ hSmooth hPoint hWeight
  let g := C*G
  let A := (2:ℝ)^16*g
  let H := Real.exp g
  let L := 12*H^3
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le hC hG
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (zero_le_one.trans hg)
  have hH : 1 ≤ H := Real.one_le_exp (zero_le_one.trans hg)
  have hH₀ := zero_le_one.trans hH
  have hL : 1 ≤ L := by
    dsimp only [L]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hH)
  have hχ := (conjugatingWeight_contDiff a R).continuous
  have hBound (m : ℕ) : Real.exp (C*G*((m:ℝ)+1)^16) ≤ H*weight m A 1 :=
    manuscriptFlow_orderEnvelope_le_weight (zero_le_one.trans hC) hG m
  obtain ⟨hRates,hJet⟩ := closedSlabFlow_jacobianTimeJets_of_weighted_data hFlow hv volume
    (by norm_num : (1:ℝ≥0∞)≤2) χ hχ hA zero_le_one hH₀ hH₀ hH₀ hH₀ hH₀ hSmooth
    (fun t m x => (hPoint t m x).1.trans (hBound m))
    (fun t m x => (hPoint t m x).2.1.trans (hBound m))
    (fun t m x => (hPoint t m x).2.2.trans (hBound m))
    (fun t m => (hWeight t m).1.trans (ENNReal.ofReal_le_ofReal (hBound m)))
    (fun t m => (hWeight t m).2.trans (ENNReal.ofReal_le_ofReal (hBound m)))
  refine ⟨hRates,?_⟩
  intro t m B
  have hW : 0 ≤ weight m A 1 := by unfold weight; positivity
  have hH₂ : H*H ≤ H^3 := by rw [show H^3=H*H*H by ring]; exact le_mul_of_one_le_right (by positivity) hH
  have hL₁ : 3*H*H ≤ L := by dsimp only [L]; linarith only [hH₂,pow_nonneg hH₀ 3]
  have hL₂ : 3*H*(H+3*H*H) ≤ L := by dsimp only [L]; nlinarith only [hH₂]
  have hL₃ : 3*H*(3*H*H+H) ≤ L := by rw [add_comm (3*H*H) H]; exact hL₂
  have hlog : Real.log L+Real.log 1+A+2 ≤ ((2:ℝ)^16+16)*g := by
    have hLog : Real.log 12 ≤ 11 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
    dsimp only [L,H,A]
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (Real.exp_ne_zero _)),Real.log_pow,Real.log_exp,Real.log_one]
    norm_num
    linarith only [hLog,hg]
  have hCost : ENNReal.ofReal (L*weight m A 1) ≤ B := by
    apply ENNReal.ofReal_le_ofReal
    refine (scaledWeight_le_orderEnvelope hL le_rfl hA m).trans (Real.exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_right hlog (by positivity)).trans_eq (by dsimp only [g,B]; ring)
  have pay {c : ℝ} (h : c ≤ L) : ENNReal.ofReal (c*weight m A 1) ≤ B :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hW)).trans hCost
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hJet t m
  exact ⟨h₁.trans (pay hL₁),h₂.trans (pay hL₂),h₃.trans (pay hL₁),h₄.trans (pay hL₃)⟩

end ChaplyginBlowup.Acoustic

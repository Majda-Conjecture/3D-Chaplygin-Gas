import ChaplyginBlowup.WeightedFlowJacobianRateEnvelope
import ChaplyginBlowup.ClosedFlowTimeRateSpatialRegularity
import ChaplyginBlowup.WeightedFlowRateDensity
import ChaplyginBlowup.WeightedFlowMatrixPointwise

/-! The two time derivatives of each actual particle Jacobian carry the
same real Sobolev and pointwise bounds, on the original weight. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 15000000 in
theorem exists_closedFlow_jacobianRate_class :
    ∃ Ctime : ℝ, 1 ≤ Ctime ∧ ∀ {T a R C G : ℝ} {X v : SpaceTime → Space}
      (hFlow : ClosedSlabFlowRegularity T X v) (hv : ContDiff ℝ 2 v) (ha : |a| ≤ (3:ℝ)/2)
      (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G),
      let I := Icc (0:ℝ) T
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let M := velocityJacobian v ∘ flowLift X
      let N := materialDerivative v (velocityJacobian v) ∘ flowLift X
      let F := velocityJacobian X
      let Q := inverseFlowJacobian X
      let F₁ (z : SpaceTime) := M z*F z
      let F₂ (z : SpaceTime) := (N z+M z*M z)*F z
      let Q₁ (z : SpaceTime) := -(Q z*M z)
      let Q₂ (z : SpaceTime) := Q z*(M z*M z-N z)
      let Z : Fin 4 → SpaceTime → (Space →L[ℝ] Space) := ![F₁,F₂,Q₁,Q₂]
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
      ∀ (i : Fin 4) (t : I), ContDiff ℝ ∞ (fun x => Z i (t,x)) ∧ ∀ m : ℕ,
        let J := iteratedFDeriv ℝ m (fun y => Z i (t,y))
        let B := Real.exp (Ctime*C*G*((m:ℝ)+1)^16)
        MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B := by
  obtain ⟨Cemb,hEmb,embed⟩ := exists_weightedFlowMatrixPointwise_of_orderEnvelope
  let D := (2:ℝ)^16+16
  let Ctime := Cemb*D
  have hD : 1 ≤ D := by dsimp only [D]; norm_num
  refine ⟨Ctime,one_le_mul_of_one_le_of_one_le hEmb hD,?_⟩
  intro T a R C G X v hFlow hv ha hR hC hG I χ μ M N F Q F₁ F₂ Q₁ Q₂ Z hS hPoint hWeight
  obtain ⟨hRates,hLp⟩ := closedSlabFlow_jacobianTimeRates_orderEnvelope hFlow hv (a := a) (R := R)
    hC hG hS hPoint hWeight
  refine ⟨hRates,?_⟩
  intro i t
  obtain ⟨hM,hN,hF,hQ⟩ := hS t
  obtain ⟨hF₁,hF₂,hQ₁,hQ₂⟩ := closedFlow_jacobianRates_spatial_contDiff hM hN hF hQ
  let C₀ := D*C
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le hD hC
  have hZ : ContDiff ℝ ∞ (fun x => Z i (t,x)) := by
    fin_cases i
    · exact hF₁
    · exact hF₂
    · exact hQ₁
    · exact hQ₂
  have hL (m : ℕ) : eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => Z i (t,y)) x) 2 volume ≤
      ENNReal.ofReal (Real.exp (C₀*G*((m:ℝ)+1)^16)) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hLp t m
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  have hM (m : ℕ) := weightedFlowRate_norm_of_volume hZ m (Real.exp_nonneg _) (hL m)
  have hP := embed ha hR hC₀ hG hZ hM
  refine ⟨hZ,?_⟩
  intro m J B
  have hCC : C₀ ≤ Ctime*C := by
    simpa only [C₀,Ctime,mul_assoc] using le_mul_of_one_le_left (zero_le_one.trans hC₀) hEmb
  have hPay : Real.exp (C₀*G*((m:ℝ)+1)^16) ≤ B := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (zero_le_one.trans hG)) (by positivity))
  refine ⟨(hM m).1,(hM m).2.trans hPay,?_⟩
  simpa only [B, χ, J, Ctime, C₀, mul_assoc] using hP m

end ChaplyginBlowup.Acoustic

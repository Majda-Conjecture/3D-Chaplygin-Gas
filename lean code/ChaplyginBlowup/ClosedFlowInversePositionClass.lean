import ChaplyginBlowup.WeightedFlowInversePositionRateEnvelope
import ChaplyginBlowup.ClosedFlowTimeRateSpatialRegularity
import ChaplyginBlowup.WeightedFlowRateDensity
import ChaplyginBlowup.WeightedFlowSpatialEnvelopePointwise

/-! Both time derivatives of the actual Eulerian inverse have the same
weighted class as required for the complete displacement. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 14500000 in
theorem exists_closedFlow_inversePositionRate_class :
    ∃ Ctime : ℝ, 1 ≤ Ctime ∧ ∀ {T a R C G : ℝ} (hT : 0 < T) (hC : 1 ≤ C) (hG : 1 ≤ G)
      (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) (hv : ContDiff ℝ 2 v),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      let Q := velocityJacobian Y
      let vt := directional (1,0) v
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let Y₁ (z : SpaceTime) := -(Q z (v z))
      let Y₂ (z : SpaceTime) := -(velocityJacobian Y₁ z (v z))-Q z (vt z)
      ClosedSlabFlowRegularity T X v → ContDiffOn ℝ 1 Y S → ContDiffOn ℝ 1 Q S →
      (∀ t : I, Differentiable ℝ (Φ t : Space → Space)) →
      (∀ t : I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
      (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x)) ∧ ContDiff ℝ ∞ (fun x => vt (t,x))) →
      (∀ (t : I) (m : ℕ) x, let B := Real.exp (C*G*((m:ℝ)+1)^16)
        ‖iteratedFDeriv ℝ m (fun y => Q (t,y)) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ m (fun y => v (t,y)) x‖ ≤ B) →
      (∀ (t : I) (m : ℕ), let B := ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^16))
        eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => v (t,y)) x) 2 volume ≤ B ∧
        eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => vt (t,y)) x) 2 volume ≤ B) →
      (∀ (t : I) x, HasDerivWithinAt (fun s => Y (s,x)-x) (Y₁ (t,x)) I t ∧
        HasDerivWithinAt (fun s => Y₁ (s,x)) (Y₂ (t,x)) I t) ∧
      ∀ (t : I), ContDiff ℝ ∞ (fun y => Y₁ (t,y)) ∧ ContDiff ℝ ∞ (fun y => Y₂ (t,y)) ∧ ∀ m : ℕ,
        let J₁ := iteratedFDeriv ℝ m (fun y => Y₁ (t,y))
        let J₂ := iteratedFDeriv ℝ m (fun y => Y₂ (t,y))
        let B := Real.exp (Ctime*C*G*((m:ℝ)+1)^16)
        (MemLp J₁ 2 μ ∧ lpNorm J₁ 2 μ ≤ B ∧ ∀ x, χ x*‖J₁ x‖ ≤ B) ∧
        (MemLp J₂ 2 μ ∧ lpNorm J₂ 2 μ ≤ B ∧ ∀ x, χ x*‖J₂ x‖ ≤ B) := by
  obtain ⟨D,hD,read⟩ := exists_closedSlabFlow_inversePositionRateEnvelope
  obtain ⟨Cemb,hEmb,embed⟩ := exists_weightedSpatialPointwise_of_orderEnvelope (E := Space)
  let Ctime := Cemb*D
  refine ⟨Ctime,one_le_mul_of_one_le_of_one_le hEmb hD,?_⟩
  intro T a R C G hT hC hG ha hR Φ v hv I S X Y Q vt χ μ Y₁ Y₂ hFlow hY hQ hXs hYs hVs hPoint hL
  obtain ⟨hRates,hLp⟩ := @read T a R C G hT hC hG Φ v hv hFlow hY hQ hXs hYs hVs hPoint hL
  refine ⟨hRates,?_⟩
  intro t
  obtain ⟨hY₁,hY₂⟩ := closedFlow_inversePositionRates_spatial_contDiff (Y := Y) (v := v)
    (hYs t) (hVs t).1 (hVs t).2
  let C₀ := D*C
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le hD hC
  have hRead {F : Space → Space} (hF : ContDiff ℝ ∞ F)
      (h : ∀ m : ℕ, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m F x) 2 volume ≤
        ENNReal.ofReal (Real.exp (C₀*G*((m:ℝ)+1)^16))) :=
    fun m => weightedFlowRate_norm_of_volume hF m (Real.exp_nonneg _) (h m)
  have hM₁ := hRead hY₁ (fun m => (hLp t m).1)
  have hM₂ := hRead hY₂ (fun m => (hLp t m).2)
  have hP₁ := embed ha hR hC₀ hG hY₁ hM₁
  have hP₂ := embed ha hR hC₀ hG hY₂ hM₂
  refine ⟨hY₁,hY₂,?_⟩
  intro m J₁ J₂ B
  have hCC : C₀ ≤ Ctime*C := by
    simpa only [C₀,Ctime,mul_assoc] using le_mul_of_one_le_left (zero_le_one.trans hC₀) hEmb
  have hPay : Real.exp (C₀*G*((m:ℝ)+1)^16) ≤ B := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (zero_le_one.trans hG)) (by positivity))
  refine ⟨⟨(hM₁ m).1,(hM₁ m).2.trans hPay,?_⟩,⟨(hM₂ m).1,(hM₂ m).2.trans hPay,?_⟩⟩
  · simpa only [B, χ, J₁, Ctime, C₀, mul_assoc] using hP₁ m
  · simpa only [B, χ, J₂, Ctime, C₀, mul_assoc] using hP₂ m

end ChaplyginBlowup.Acoustic

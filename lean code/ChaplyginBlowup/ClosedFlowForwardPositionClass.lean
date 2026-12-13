import ChaplyginBlowup.WeightedFlowForwardPositionRateEnvelope
import ChaplyginBlowup.WeightedFlowRateDensity
import ChaplyginBlowup.WeightedFlowSpatialEnvelopePointwise

/-! The actual first and second time derivatives of forward displacement
have the weighted spatial Sobolev and pointwise input bounds together. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12500000 in
theorem exists_closedFlow_forwardPositionRate_class :
    ∃ Ctime : ℝ, 1 ≤ Ctime ∧ ∀ {T a R C G : ℝ} {X v : SpaceTime → Space}
      (hFlow : ClosedSlabFlowRegularity T X v) (hv : ContDiff ℝ 2 v)
      (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G),
      let I := Icc (0:ℝ) T
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let Y (t : ℝ) (x : Space) := X (t,x)
      let w (t : ℝ) (x : Space) := v (t,x)
      let f (t : ℝ) (x : Space) := materialDerivative v v (t,x)
      let X₁ (t : ℝ) := w t ∘ Y t
      let X₂ (t : ℝ) := f t ∘ Y t
      (∀ t : I, ContDiff ℝ ∞ (Y t) ∧ ContDiff ℝ ∞ (w t) ∧ ContDiff ℝ ∞ (f t)) →
      (∀ t : I, μ.map (Y t) ≤ ENNReal.ofReal (Real.exp (C*G)) • μ) →
      (∀ (t : I) (m : ℕ), 0 < m → ∀ x, ‖iteratedFDeriv ℝ m (Y t) x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
      (∀ (t : I) (m : ℕ), let B := ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^16))
        eLpNorm (iteratedFDeriv ℝ m (w t)) 2 μ ≤ B ∧ eLpNorm (iteratedFDeriv ℝ m (f t)) 2 μ ≤ B) →
      (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)-x) (X₁ t x) I t ∧
        HasDerivWithinAt (fun s => X₁ s x) (X₂ t x) I t) ∧
      ∀ t : I, ContDiff ℝ ∞ (X₁ t) ∧ ContDiff ℝ ∞ (X₂ t) ∧ ∀ m : ℕ,
        let J₁ := iteratedFDeriv ℝ m (X₁ t)
        let J₂ := iteratedFDeriv ℝ m (X₂ t)
        let B := Real.exp (Ctime*C*G*((m:ℝ)+1)^16)
        (MemLp J₁ 2 μ ∧ lpNorm J₁ 2 μ ≤ B ∧ ∀ x, χ x*‖J₁ x‖ ≤ B) ∧
        (MemLp J₂ 2 μ ∧ lpNorm J₂ 2 μ ≤ B ∧ ∀ x, χ x*‖J₂ x‖ ≤ B) := by
  obtain ⟨Cemb,hEmb,embed⟩ := exists_weightedSpatialPointwise_of_orderEnvelope (E := Space)
  let D := (2:ℝ)^17+7
  let Ctime := Cemb*D
  have hD : 1 ≤ D := by dsimp only [D]; norm_num
  refine ⟨Ctime,one_le_mul_of_one_le_of_one_le hEmb hD,?_⟩
  intro T a R C G X v hFlow hv ha hR hC hG I χ μ Y w f X₁ X₂ hS hMap hY hL
  obtain ⟨hRates,hLp⟩ := closedSlabFlow_forwardPositionRates_orderEnvelope hFlow hv hC hG μ hS hMap hY hL
  refine ⟨hRates,?_⟩
  intro t
  obtain ⟨hYt,hwt,hft⟩ := hS t
  have hX₁ : ContDiff ℝ ∞ (X₁ t) := hwt.comp hYt
  have hX₂ : ContDiff ℝ ∞ (X₂ t) := hft.comp hYt
  let C₀ := D*C
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le hD hC
  have hRead {F : Space → Space} (hF : ContDiff ℝ ∞ F)
      (h : ∀ m : ℕ, eLpNorm (iteratedFDeriv ℝ m F) 2 μ ≤ ENNReal.ofReal (Real.exp (C₀*G*((m:ℝ)+1)^16))) :=
    fun m => flow_norm_of_eLpNorm_bound hF m μ (Real.exp_nonneg _) (h m)
  have hM₁ := hRead hX₁ (fun m => (hLp t m).1)
  have hM₂ := hRead hX₂ (fun m => (hLp t m).2)
  have hP₁ := embed ha hR hC₀ hG hX₁ hM₁
  have hP₂ := embed ha hR hC₀ hG hX₂ hM₂
  refine ⟨hX₁,hX₂,?_⟩
  intro m J₁ J₂ B
  have hCC : C₀ ≤ Ctime*C := by
    simpa only [C₀,Ctime,mul_assoc] using le_mul_of_one_le_left (zero_le_one.trans hC₀) hEmb
  have hPay : Real.exp (C₀*G*((m:ℝ)+1)^16) ≤ B := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (zero_le_one.trans hG)) (by positivity))
  refine ⟨⟨(hM₁ m).1,(hM₁ m).2.trans hPay,?_⟩,⟨(hM₂ m).1,(hM₂ m).2.trans hPay,?_⟩⟩
  · simpa only [B, χ, J₁, Ctime, C₀, mul_assoc] using hP₁ m
  · simpa only [B, χ, J₂, Ctime, C₀, mul_assoc] using hP₂ m

end ChaplyginBlowup.Acoustic

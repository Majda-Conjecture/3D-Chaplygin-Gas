import ChaplyginBlowup.WeightedFlowInversePositionTimeJets
import ChaplyginBlowup.ManuscriptFlowOrderEnvelope
import ChaplyginBlowup.DerivativeWeightOrderEnvelope

/-! The two time rates of the actual inverse position preserve the same
logarithmic class, with the original one-order spatial shift. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 13500000 in
theorem exists_closedSlabFlow_inversePositionRateEnvelope :
    ∃ Cinv : ℝ, 1 ≤ Cinv ∧ ∀ {T a R C G : ℝ} (hT : 0 < T) (hC : 1 ≤ C) (hG : 1 ≤ G)
      (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) (hv : ContDiff ℝ 2 v),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      let Q := velocityJacobian Y
      let vt := directional (1,0) v
      let χ := conjugatingWeight a R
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
      ∀ (t : I) (m : ℕ), let B := ENNReal.ofReal (Real.exp (Cinv*C*G*((m:ℝ)+1)^16))
        eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => Y₁ (t,y)) x) 2 volume ≤ B ∧
        eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => Y₂ (t,y)) x) 2 volume ≤ B := by
  obtain ⟨D,hD,hRates⟩ := closedSlabFlow_inversePositionTimeJets_of_weighted_data
  let V := D*(1+(2:ℝ)^16)
  let Cinv := 11+V+(2:ℝ)^17
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  refine ⟨Cinv,by dsimp only [Cinv]; linarith only [hV,pow_nonneg (by norm_num : (0:ℝ)≤2) 17],?_⟩
  intro T a R C G hT hC hG Φ v hv I S X Y Q vt χ Y₁ Y₂ hFlow hY hQ hXs hYs hVs hPoint hWeighted
  let g := C*G
  let A := (2:ℝ)^16*g
  let H := Real.exp g
  let L := 3*H*H*1*Real.exp (D*(1+A))
  let H₁ := Real.exp ((8+V)*g)
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le hC hG
  have hH : 1 ≤ H := Real.one_le_exp (zero_le_one.trans hg)
  have hH₀ := zero_le_one.trans hH
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (zero_le_one.trans hg)
  have hA' : 0 ≤ 1+2*A := by positivity
  have hχ := (conjugatingWeight_contDiff a R).continuous
  have hBound (m : ℕ) : Real.exp (C*G*((m:ℝ)+1)^16) ≤ H*weight m A 1 :=
    manuscriptFlow_orderEnvelope_le_weight (zero_le_one.trans hC) hG m
  obtain ⟨hTime,hNorm⟩ := hRates hT hA (le_rfl : (1:ℝ)≤1) hH₀ hH₀ hH₀ hH₀ Φ v hv volume
    (by norm_num : (1:ℝ≥0∞) ≤ 2) χ hχ hFlow hY hQ hXs hYs hVs
    (fun t m x => (hPoint t m x).1.trans (hBound m))
    (fun t m x => (hPoint t m x).2.trans (hBound m))
    (fun t m => (hWeighted t m).1.trans (ENNReal.ofReal_le_ofReal (hBound m)))
    (fun t m => (hWeighted t m).2.trans (ENNReal.ofReal_le_ofReal (hBound m)))
  refine ⟨fun t x => ⟨(hTime t x).1.sub_const x,(hTime t x).2⟩,?_⟩
  have h₃ : (3:ℝ) ≤ Real.exp (2*g) := by linarith only [hg,Real.add_one_le_exp (2*g)]
  have h₂ : (2:ℝ) ≤ Real.exp g := by linarith only [hg,Real.add_one_le_exp g]
  have hDexp : Real.exp (D*(1+A)) ≤ Real.exp (V*g) := by
    apply Real.exp_le_exp.mpr
    dsimp only [A,V]
    nlinarith only [mul_nonneg hD.le (sub_nonneg.mpr hg)]
  have hExpL : L ≤ Real.exp ((4+V)*g) := by
    dsimp only [L]
    rw [mul_one]
    calc
      _ ≤ Real.exp (2*g)*H*H*Real.exp (V*g) := by gcongr
      _ = _ := by dsimp only [H]; simp only [← Real.exp_add]; congr 1; ring
  have hFirst : 3*H*H ≤ Real.exp ((7+V)*g) := by
    calc
      _ ≤ Real.exp (2*g)*H*H := by gcongr
      _ = Real.exp (4*g) := by dsimp only [H]; simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hg,mul_nonneg hV (zero_le_one.trans hg)])
  have hSecond₀ : 3*L*H ≤ Real.exp ((7+V)*g) := by
    calc
      _ ≤ Real.exp (2*g)*Real.exp ((4+V)*g)*H := by gcongr <;> positivity
      _ = _ := by dsimp only [H]; simp only [← Real.exp_add]; congr 1; ring
  have hSecond : 3*L*H+3*H*H ≤ H₁ := by
    calc
      _ ≤ 2*Real.exp ((7+V)*g) := (add_le_add hSecond₀ hFirst).trans_eq (two_mul _).symm
      _ ≤ Real.exp g*Real.exp ((7+V)*g) := mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _)
      _ = _ := by dsimp only [H₁]; rw [← Real.exp_add]; congr 1; ring
  have hH₁ : 1 ≤ H₁ := Real.one_le_exp (mul_nonneg (by positivity) (zero_le_one.trans hg))
  have hFirst' : 3*H*H ≤ H₁ :=
    hFirst.trans (Real.exp_le_exp.mpr (by nlinarith only [hg] : (7+V)*g ≤ (8+V)*g))
  intro t m B
  have hWeight₀ : 0 ≤ weight m A 1 := by unfold weight; positivity
  have hWeight₁ : 0 ≤ weight m (1+2*A) 1 := by unfold weight; positivity
  have hInc : weight m A 1 ≤ weight m (1+2*A) 1 := by unfold weight; gcongr; linarith only [hA]
  have hLog : Real.log H₁+Real.log 1+(1+2*A)+2 ≤ Cinv*g := by
    dsimp only [H₁,A,Cinv]
    rw [Real.log_exp,Real.log_one]
    norm_num
    linarith only [hg]
  have hCap : H₁*weight m (1+2*A) 1 ≤ Real.exp (Cinv*C*G*((m:ℝ)+1)^16) := by
    refine (scaledWeight_le_orderEnvelope hH₁ le_rfl hA' m).trans (Real.exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_right hLog (by positivity)).trans_eq (by dsimp only [g]; ring)
  have hFst : 3*H*H*weight m A 1 ≤ H₁*weight m (1+2*A) 1 :=
    mul_le_mul hFirst' hInc hWeight₀ (zero_le_one.trans hH₁)
  have hSnd : (3*L*H+3*H*H)*weight m (1+2*A) 1 ≤ H₁*weight m (1+2*A) 1 :=
    mul_le_mul_of_nonneg_right hSecond hWeight₁
  exact ⟨(hNorm t m).1.trans (ENNReal.ofReal_le_ofReal (hFst.trans hCap)),
    (hNorm t m).2.trans (ENNReal.ofReal_le_ofReal (hSnd.trans hCap))⟩

end ChaplyginBlowup.Acoustic

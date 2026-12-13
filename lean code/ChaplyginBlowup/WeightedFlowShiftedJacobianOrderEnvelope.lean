import ChaplyginBlowup.WeightedFlowShiftedJacobians
import ChaplyginBlowup.WeightedFlowCompositionOrderEnvelope
import ChaplyginBlowup.ManuscriptFlowOrderShift

/-! Spatial orders of the shifted forward Jacobian and the shifted inverse
matrix in particle coordinates, both formed from the same pair of maps. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 3200000 in
theorem flow_shiftedJacobians_spatial_orderEnvelope (Φ : ℝ → Space ≃ₜ Space) (t : ℝ)
    (hX : ContDiff ℝ ∞ (Φ t : Space → Space))
    (hY : ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) (μ : Measure Space)
    {C G : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G)
    (hMap : μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (C*G)) • μ)
    (hJet : ∀ j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j (Φ t : Space → Space) x‖ ≤
      Real.exp (C*G*((j:ℝ)+1)^16))
    (hU : ∀ j, 0 < j → let U := iteratedFDeriv ℝ j (fun x => Φ t x-x)
      MemLp U 2 μ ∧ lpNorm U 2 μ ≤ Real.exp (C*G*((j:ℝ)+1)^16))
    (hV : ∀ j, 0 < j → let V := iteratedFDeriv ℝ j (fun x => (Φ t).symm x-x)
      MemLp V 2 μ ∧ lpNorm V 2 μ ≤ Real.exp (C*G*((j:ℝ)+1)^16)) :
    let X (z : SpaceTime) := Φ z.1 z.2
    let F (x : Space) := velocityJacobian X (t,x)-1
    let P (x : Space) := inverseFlowJacobian X (t,x)-1
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ P ∧ ∀ m : ℕ,
      let B := Real.exp ((((2:ℝ)^17+7)*(2:ℝ)^16)*C*G*((m:ℝ)+1)^16)
      (MemLp (iteratedFDeriv ℝ m F) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m F) 2 μ ≤ B) ∧
      MemLp (iteratedFDeriv ℝ m P) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m P) 2 μ ≤ B := by
  intro X F P
  let Q (x : Space) := fderiv ℝ ((Φ t).symm : Space → Space) x-1
  have hQ : ContDiff ℝ ∞ Q := (hY.fderiv_right (by simp)).sub contDiff_const
  have hFderiv : ContDiff ℝ ∞ (fderiv ℝ (Φ t : Space → Space)) := hX.fderiv_right (by simp)
  have hF : ContDiff ℝ ∞ F := hFderiv.sub contDiff_const
  have hP : P = Q ∘ (Φ t : Space → Space) := by
    funext x
    exact congrArg (fun L : Space →L[ℝ] Space => L-1)
      (inverseFlowJacobian_eq_fderiv_symm Φ t x (hX.differentiable (by simp)) (hY.differentiable (by simp)))
  let C' := (2:ℝ)^16*C
  have hC' : 1 ≤ C' := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2^16) hC
  have hC'' : C ≤ C' := le_mul_of_one_le_left (zero_le_one.trans hC) (by norm_num : (1:ℝ) ≤ 2^16)
  have hEnlarge (m : ℕ) : Real.exp (C*G*((m:ℝ)+1)^16) ≤ Real.exp (C'*G*((m:ℝ)+1)^16) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC'' (zero_le_one.trans hG))
      (by positivity))
  have hMap' : μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (C'*G)) • μ := by
    refine hMap.trans (Measure.le_iff'.mpr fun s => ?_)
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hC'' (zero_le_one.trans hG)))) le_rfl
  have hShift (m : ℕ) : Real.exp (C*G*(((m+1:ℕ):ℝ)+1)^16) ≤ Real.exp (C'*G*((m:ℝ)+1)^16) := by
    have h := manuscriptFlow_orderEnvelope_shift_le (zero_le_one.trans hC) hG
      (m := m) (j := m+1) (s := 1) le_rfl
    simpa only [C',Nat.cast_one,show (1:ℝ)+1=2 by norm_num] using h
  have hQJet (m : ℕ) : eLpNorm (iteratedFDeriv ℝ m Q) 2 μ ≤
      ENNReal.ofReal (Real.exp (C'*G*((m:ℝ)+1)^16)) := by
    obtain ⟨hm,hV'⟩ := hV (m+1) (Nat.succ_pos m)
    obtain ⟨hM,hEq⟩ := flow_shiftedJacobian_spatialL2 hY μ m hm
    rw [← ofReal_lpNorm hM,hEq]
    exact ENNReal.ofReal_le_ofReal (hV'.trans (hShift m))
  have hSmoothP : ContDiff ℝ ∞ P := by rw [hP]; exact hQ.comp hX
  refine ⟨hF,hSmoothP,?_⟩
  intro m B
  obtain ⟨hUm,hU'⟩ := hU (m+1) (Nat.succ_pos m)
  obtain ⟨hFm,hFEq⟩ := flow_shiftedJacobian_spatialL2 hX μ m hUm
  have hFactor : C' ≤ ((2:ℝ)^17+7)*(2:ℝ)^16*C := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans hC') (by norm_num)
  have hFsize : lpNorm (iteratedFDeriv ℝ m F) 2 μ ≤ B := by
    change lpNorm (iteratedFDeriv ℝ m (fun x => fderiv ℝ (Φ t : Space → Space) x-1)) 2 μ ≤ B
    rw [hFEq]
    refine hU'.trans ((hShift m).trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor (zero_le_one.trans hG)) (by positivity)
  refine ⟨⟨hFm,hFsize⟩,?_⟩
  have hPsize : eLpNorm (iteratedFDeriv ℝ m P) 2 μ ≤ ENNReal.ofReal B := by
    rw [hP]
    have h := weightedFlow_spatialJets_comp_orderEnvelope hX hQ μ hC' hG hMap'
      (fun j hj x => (hJet j hj x).trans (hEnlarge j)) hQJet m
    simpa only [B,C',mul_assoc] using h
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hPm : MemLp (iteratedFDeriv ℝ m P) 2 μ :=
    ⟨(hSmoothP.continuous_iteratedFDeriv hm).aestronglyMeasurable,hPsize.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hPm,?_⟩
  rwa [← ofReal_lpNorm hPm,ENNReal.ofReal_le_ofReal_iff (by dsimp only [B]; positivity)] at hPsize

end ChaplyginBlowup.Acoustic

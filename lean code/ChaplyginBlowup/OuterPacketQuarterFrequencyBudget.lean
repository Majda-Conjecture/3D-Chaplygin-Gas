import ChaplyginBlowup.OuterUniformTailBudget

/-! At the actual fixed-Mach layer frequency the fixed scalar costs fit
in its quarter power, with a single threshold for all layers. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open Acoustic

theorem exists_outer_packet_quarter_frequency_budget (C η : ℝ) (hη : 0 < η) :
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ z ≥ z₀, ∀ n : ℕ,
    let u := outerFastScale z n
    let freq := outerLayerFrequency z n
    let Y := Real.exp (u^(3/2:ℝ)/4)
    1 ≤ Y ∧ Y^4 = freq ∧
      Real.exp (C*u) ≤ Y ∧ 12/freq ≤ η ∧ 8/Y ≤ η := by
  let M : ℝ := max 1 (max (12/η) (8/η))
  let D : ℝ := max C (Real.log M)
  have hM : 1 ≤ M := le_max_left _ _
  have logM := Real.log_nonneg hM
  have hD : 0 ≤ D := logM.trans (le_max_right _ _)
  let z₀ : ℝ := max 2 ((4*D)^2)
  have hZ₀ : (2:ℝ) ≤ z₀ := le_max_left (2:ℝ) ((4*D)^2)
  refine ⟨z₀,hZ₀,?_⟩
  intro z hZ n u freq Y
  have hz : 1 ≤ z := one_le_two.trans (hZ₀.trans hZ)
  have hScale : ∀ j, z ≤ outerFastScale z j := by
    intro j
    induction j with
    | zero => rfl
    | succ j h =>
      change z ≤ (outerFastScale z j)^2
      have comp : (outerFastScale z j)^(1:ℕ) ≤ (outerFastScale z j)^(2:ℕ) :=
        pow_le_pow_right₀ (hz.trans h) (by decide)
      exact h.trans (by simpa only [pow_one] using comp)
  have huZ : z ≤ u := hScale n
  have hu : 1 ≤ u := hz.trans huZ
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hRoot : 4*D ≤ Real.sqrt u := by
    have h := Real.sqrt_le_sqrt ((le_max_right (2:ℝ) ((4*D)^2)).trans (hZ.trans huZ))
    rw [Real.sqrt_sq (mul_nonneg (by norm_num) hD)] at h
    exact h
  have hPow : u^(3/2:ℝ) = u*Real.sqrt u := calc
    _ = u^((1:ℝ)+1/2) := by norm_num
    _ = u^(1:ℝ)*u^(1/2:ℝ) := Real.rpow_add (zero_lt_one.trans_le hu) _ _
    _ = _ := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
  have hPay : D*u ≤ u^(3/2:ℝ)/4 := by
    rw [hPow]
    nlinarith only [mul_le_mul_of_nonneg_left hRoot hu₀]
  have hY : 1 ≤ Y := Real.one_le_exp (by positivity)
  have hYp := zero_lt_one.trans_le hY
  have hFreq : Y^4 = freq := by
    dsimp only [Y,freq,outerLayerFrequency]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hYF : Y ≤ freq := by
    rw [← hFreq]
    have comp : Y^(1:ℕ) ≤ Y^(4:ℕ) := pow_le_pow_right₀ hY (by decide)
    simpa only [pow_one] using comp
  have hCost : Real.exp (C*u) ≤ Y := Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (le_max_left C (Real.log M)) hu₀).trans hPay)
  have hGate : M ≤ Y := by
    rw [← Real.exp_log (zero_lt_one.trans_le hM)]
    exact Real.exp_le_exp.mpr
      ((le_mul_of_one_le_right logM hu).trans
        ((mul_le_mul_of_nonneg_right (le_max_right C (Real.log M)) hu₀).trans hPay))
  have h12 : 12/η ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h8 : 8/η ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hY,hFreq,hCost,?_ ,?_⟩
  · rw [div_le_iff₀ hη] at h12
    exact (div_le_iff₀ (hYp.trans_le hYF)).mpr
      ((h12.trans (mul_le_mul_of_nonneg_right (hGate.trans hYF) hη.le)).trans_eq (mul_comm _ _))
  · rw [div_le_iff₀ hη] at h8
    exact (div_le_iff₀ hYp).mpr
      ((h8.trans (mul_le_mul_of_nonneg_right hGate hη.le)).trans_eq (mul_comm _ _))

end ChaplyginBlowup.Seed

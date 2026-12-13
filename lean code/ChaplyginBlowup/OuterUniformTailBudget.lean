import ChaplyginBlowup.OuterSummationBounds

/-! The exponentially small layer widths pay for the full polynomial
loss of the fixed-Mach time interval and the initial scale. -/

noncomputable section

open Filter Set
open scoped Topology

namespace ChaplyginBlowup.Acoustic

theorem eventually_outer_exponential_tail_polynomial_budget {r b δ : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Summable (fun n : ℕ => Real.exp (-b*outerFastScale (x^r) n)) ∧
        x^D * (∑' n : ℕ, Real.exp (-b*outerFastScale (x^r) n)) < δ := by
  have hExp : Tendsto (fun x : ℝ => Real.exp (-b*x^r)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul] using stretched_exponential_dominates_power hr hb 0
  have hBudget : Tendsto (fun x : ℝ => 2*(x^D*Real.exp (-b*x^r))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (stretched_exponential_dominates_power hr hb D).const_mul 2
  have hScale : ∀ᶠ x : ℝ in atTop, (2:ℝ) ≤ x^r :=
    (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop 2)
  filter_upwards [hScale,eventually_ge_atTop (0:ℝ),
    hExp.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),hBudget.eventually (Iio_mem_nhds hδ)]
    with x hx hx₀ hX hE
  let q := Real.exp (-b*x^r)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  change q < 1/2 at hX
  obtain ⟨hs,hy⟩ := outer_exponential_tail hx hb 0
  have hTail : (∑' n : ℕ, Real.exp (-b*outerFastScale (x^r) n)) ≤ q/(1-q) := by
    simpa only [Nat.zero_add,outerFastScale] using hy
  refine ⟨by simpa only [Nat.zero_add] using hs,?_⟩
  have hDiv : q/(1-q) ≤ 2*q := by
    apply (div_le_iff₀ (by linarith only [hX])).2
    have h := mul_nonneg hq (show 0 ≤ 1-2*q by linarith only [hX])
    nlinarith only [h]
  calc
    _ ≤ x^D*(2*q) := mul_le_mul_of_nonneg_left (hTail.trans hDiv) (Real.rpow_nonneg hx₀ _)
    _ = 2*(x^D*q) := by ring
    _ < δ := hE

private theorem outerFastScale_rpow {z : ℝ} (hz : 0 ≤ z) (r : ℝ) (n : ℕ) :
    outerFastScale (z^r) n = (outerFastScale z n)^r := by
  have hNonneg (j : ℕ) : 0 ≤ outerFastScale z j := by
    cases j with
    | zero => exact hz
    | succ j => exact sq_nonneg _
  induction n with
  | zero => rfl
  | succ n ih =>
    change (outerFastScale (z^r) n)^2 = (outerFastScale z n ^ 2)^r
    rw [ih]
    let y := outerFastScale z n
    change (y^r)^2 = (y^2)^r
    calc
      _ = (y^r)^(2:ℝ) := (Real.rpow_natCast (y^r) 2).symm
      _ = y^(r*2) := (Real.rpow_mul (hNonneg n) r 2).symm
      _ = y^(2*r) := by rw [mul_comm r (2:ℝ)]
      _ = (y^(2:ℝ))^r := Real.rpow_mul (hNonneg n) 2 r
      _ = _ := by
        have hPow : y^(2:ℝ) = y^(2:ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast y 2
        exact congrArg (fun a : ℝ => a^r) hPow

/-- Frequency of the layer (n+1) with the manuscript's normalized
parameter (z=x_0^{1/4}). -/
def outerLayerFrequency (z : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((outerFastScale z n)^(3/2:ℝ))

/-- The reciprocal-frequency tail estimate follows the inductive
frequency comparison in TorusEuler.InductiveLimitAssembly. Here the
change of initial scale identifies the actual Chaplygin frequencies. -/
theorem outerLayerFrequency_inverse_tail {z : ℝ} (hz : 2 ≤ z) (j : ℕ) :
    Summable (fun n => (outerLayerFrequency z (j+n))⁻¹) ∧
      (∑' n, (outerLayerFrequency z (j+n))⁻¹) ≤
        (outerLayerFrequency z j)⁻¹/(1-(outerLayerFrequency z j)⁻¹) := by
  have hz₀ : 0 ≤ z := zero_le_two.trans hz
  have hScale : 2 ≤ z^(3/2:ℝ) := calc
    _ ≤ z := hz
    _ = z^(1:ℝ) := (Real.rpow_one z).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hz) (by norm_num)
  simpa only [outerLayerFrequency,← Real.exp_neg,neg_mul,one_mul,outerFastScale_rpow hz₀]
    using outer_exponential_tail hScale zero_lt_one j

/-- The actual initial frequency tail is small compared with (mu^2)
for (mu=x_0^{-D}), uniformly over all subsequent layers. -/
theorem eventually_outerLayerFrequency_initial_budget (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      Summable (fun n => (outerLayerFrequency (x^(1/4:ℝ)) n)⁻¹) ∧
      (∑' n, (outerLayerFrequency (x^(1/4:ℝ)) n)⁻¹) < δ*(x^(-D))^2 := by
  have h := eventually_outer_exponential_tail_polynomial_budget
    (by norm_num : (0:ℝ) < 3/8) zero_lt_one hδ (2*D)
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with x hx hX
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hZ : 0 ≤ x^(1/4:ℝ) := Real.rpow_nonneg hx₀.le _
  have hPow : (x^(1/4:ℝ))^(3/2:ℝ) = x^(3/8:ℝ) := by
    rw [← Real.rpow_mul hx₀.le] <;> norm_num
  have hf (n : ℕ) : (outerLayerFrequency (x^(1/4:ℝ)) n)⁻¹ =
      Real.exp (-1*outerFastScale (x^(3/8:ℝ)) n) := by
    rw [outerLayerFrequency,← Real.exp_neg,neg_mul,one_mul,← outerFastScale_rpow hZ,hPow]
  simp only [hf]
  have hEq : (x^(-D))^2 = (x^(2*D))⁻¹ := by
    rw [← Real.rpow_natCast (x^(-D)) 2,← Real.rpow_mul hx₀.le]
    rw [show -D*(↑(2:ℕ):ℝ) = -(2*D) by norm_num; ring,Real.rpow_neg hx₀.le]
  refine ⟨hX.1,?_⟩
  rw [hEq,← div_eq_mul_inv]
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hx₀ _)).mpr (by simpa only [mul_comm] using hX.2)

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.SoundProfileShiftSumExponentialCost

/-! Quantify the spatial derivative shift in the projected source and
the transport coefficient before each actual time recurrence. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 10500000 in
theorem transverseForcingShiftCosts_le_exp {Cs Cv A r U B : ℝ}
    {Sskew Sp So Hv : ℕ → ℝ} (N q : ℕ) (hq : q ≤ N) (hU : 1 ≤ U)
    (hCs : 0 ≤ Cs) (hCv : 0 ≤ Cv) (hA : A ≤ U) (hr : 0 ≤ r) (hrU : 2*r ≤ Real.exp U)
    (hB : U ≤ B)
    (hS : ∀ j ≤ q, Sskew j ≤ Real.exp B ∧ Sp j ≤ Real.exp B ∧ So j ≤ Real.exp B)
    (hV : ∀ j ≤ q, 0 ≤ Hv j ∧ Hv j ≤ Real.exp U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let r₂ := 2*r
    let out (C : ℕ → ℝ) := ∑ j ∈ range (q+1),
      C j*r₂^(j+1)*Real.exp (Cs*(1+A)*(1+(↑(j+1:ℕ):ℝ))^16*(θ⁻¹)^15)
    let Ctransport := ∑ j ∈ range (q+1),
      Hv j*r₂^j*Real.exp (Cv*(1+A)*(1+(j:ℝ))^16*(θ⁻¹)^15)
    let F := out Sskew+out Sp+2*out So
    F ≤ Real.exp (B+(4+Cs*(2:ℝ)^32)*Q^31*U) ∧
      0 ≤ Ctransport ∧ Ctransport ≤ Real.exp ((3+Cv*(2:ℝ)^32)*Q^31*U) := by
  intro Q θ r₂ out Ctransport F
  have hU₀ := zero_le_one.trans hU
  have hQ₁ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQ₀ := zero_le_one.trans hQ₁
  have hQp : Q ≤ Q^31 := by simpa only [pow_one] using pow_le_pow_right₀ hQ₁ (show 1 ≤ 31 by decide)
  have hQe : ((q+1:ℕ):ℝ) ≤ Q := by
    have h : (q:ℝ) ≤ N := by exact_mod_cast hq
    simpa only [Q,Nat.cast_add,Nat.cast_one] using add_le_add h (le_refl (1:ℝ))
  have hQU := mul_le_mul_of_nonneg_right hQp hU₀
  have hC := hQe.trans ((le_mul_of_one_le_right hQ₀ hU).trans hQU)
  have hOne : U ≤ Q^31*U := le_mul_of_one_le_left hU₀ (hQ₁.trans hQp)
  have hr₂ : 0 ≤ r₂ := by dsimp only [r₂]; positivity
  let E := B+Q*U+Cs*(2:ℝ)^32*Q^31*U+((q+1:ℕ):ℝ)
  have ho {C : ℕ → ℝ} (h : ∀ j ≤ q, C j ≤ Real.exp B) : out C ≤ Real.exp E :=
    profileDerivativeShiftSum_le_exp N q 1 hq le_rfl hU hCs hA hr₂ hrU h
  have h₁ := ho (fun j hj => (hS j hj).1)
  have h₂ := ho (fun j hj => (hS j hj).2.1)
  have h₃ := ho (fun j hj => (hS j hj).2.2)
  have hFour : 4 ≤ Real.exp (2*U) := by
    have hTwo : 2 ≤ Real.exp U := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
    rw [two_mul,Real.exp_add]
    nlinarith only [mul_le_mul hTwo hTwo (by norm_num : (0:ℝ) ≤ 2) (Real.exp_nonneg U)]
  refine ⟨?_,sum_nonneg (fun j hj => by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mul_nonneg (mul_nonneg (hV j hj').1 (pow_nonneg hr₂ _)) (Real.exp_nonneg _)),?_⟩
  · calc
      F ≤ 4*Real.exp E := by dsimp only [F]; linarith only [h₁,h₂,h₃]
      _ ≤ Real.exp (E+2*U) := by
        rw [Real.exp_add E (2*U),mul_comm (Real.exp E) (Real.exp (2*U))]
        exact mul_le_mul_of_nonneg_right hFour (Real.exp_nonneg E)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        dsimp only [E]
        nlinarith only [hQU,hC,hOne]
  · have h := profileDerivativeShiftSum_le_exp (B := U) N q 0 hq (by decide) hU hCv hA hr₂ hrU
      (fun j hj => (hV j hj).2)
    simpa only [Nat.add_zero] using h.trans (Real.exp_le_exp.mpr (show
      U+Q*U+Cv*(2:ℝ)^32*Q^31*U+((q+1:ℕ):ℝ) ≤ (3+Cv*(2:ℝ)^32)*Q^31*U by
        nlinarith only [hQU,hC,hOne]))

end ChaplyginBlowup.Acoustic

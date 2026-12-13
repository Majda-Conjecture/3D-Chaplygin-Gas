import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max

/-! The two numerical payments in the manuscript's packet order choice.
The Newton loss is fixed first. The finite geometry determines a later
frequency threshold and a strict margin. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

/-- The fixed Newton constant pays both convergence and the correction
loss when `G = 1 + log freq` and the frequency is at least two. -/
theorem packetCorrectionFrequency_payment {C D freq : ℝ} (hC : 0 ≤ C)
    (hD : (1+(Real.log 2)⁻¹)*C ≤ D) (N : ℕ)
    (hN : (1+(Real.log 2)⁻¹)*C ≤ (N:ℝ)) (hf : 2 ≤ freq) :
    let G := 1+Real.log freq
    C*G ≤ (N:ℝ)*Real.log freq ∧
      Real.exp (-((N:ℝ)*Real.log freq)+C*G) ≤ freq^(-(N:ℝ)+D) := by
  intro G
  have hf₀ : 0 < freq := zero_lt_two.trans_le hf
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log 2 ≤ Real.log freq := Real.log_le_log zero_lt_two hf
  have hl : 0 ≤ Real.log freq := h₂.le.trans hlog
  have hr : (1:ℝ) ≤ (Real.log 2)⁻¹*Real.log freq := by
    rw [mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ h₂).2 (by simpa only [one_mul] using hlog)
  have hG : G ≤ (1+(Real.log 2)⁻¹)*Real.log freq := by
    dsimp only [G]
    rw [add_mul,one_mul]
    linarith only [hr]
  have hpay : C*G ≤ ((1+(Real.log 2)⁻¹)*C)*Real.log freq :=
    (mul_le_mul_of_nonneg_left hG hC).trans_eq (by ring)
  refine ⟨hpay.trans (mul_le_mul_of_nonneg_right hN hl),?_⟩
  rw [Real.rpow_def_of_pos hf₀]
  apply Real.exp_le_exp.mpr
  have h := hpay.trans (mul_le_mul_of_nonneg_right hD hl)
  linarith only [h]

/-- The extra `Ξ` in the chosen logarithmic threshold leaves a strict
margin in a finite packet inequality. -/
theorem packetFrequency_strict_margin {C D E Ξ p δ freq : ℝ}
    (hC : 0 < C) (hΞ : 1 ≤ Ξ) (hp : 0 < p) (hδ : 0 < δ) (hf : 0 < freq)
    (hδinv : Real.log δ⁻¹ ≤ E*Ξ)
    (hlog : (1+(D+E+max 0 (Real.log C))/p)*Ξ ≤ Real.log freq) :
    C*Real.exp (D*Ξ)*freq^(-p) < δ := by
  let L := max 0 (Real.log C)
  have hL : Real.log C ≤ L*Ξ :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hΞ)
  have hPay : p*Ξ+(D+E+L)*Ξ ≤ p*Real.log freq := by
    have hh := mul_le_mul_of_nonneg_left hlog hp.le
    have he : p*(1+(D+E+L)/p) = p+(D+E+L) := by
      rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
    calc
      _ = (p*(1+(D+E+L)/p))*Ξ := by rw [he]; ring
      _ ≤ _ := by rw [mul_assoc]; exact hh
  rw [Real.log_inv] at hδinv
  rw [← Real.exp_log hC,Real.rpow_def_of_pos hf,← Real.exp_add,← Real.exp_add,← Real.exp_log hδ]
  apply Real.exp_lt_exp.mpr
  have hPos : 0 < p*Ξ := mul_pos hp (zero_lt_one.trans_le hΞ)
  linarith only [hL,hPay,hδinv,hPos]

/-- A single finite maximum pays every requested margin and the lower
frequency bound, after all the fixed-order quantities have been chosen. -/
theorem exists_packetFrequency_threshold {ι : Type*} (s : Finset ι)
    (C D E p δ : ι → ℝ) {Ξ : ℝ} (hΞ : 1 ≤ Ξ)
    (hC : ∀ i ∈ s, 0 < C i) (hp : ∀ i ∈ s, 0 < p i) (hδ : ∀ i ∈ s, 0 < δ i)
    (hPay : ∀ i ∈ s, Real.log (δ i)⁻¹ ≤ E i*Ξ) :
    ∃ L : ℝ, Real.log 2 ≤ L ∧ ∀ freq : ℝ, Real.exp (L*Ξ) ≤ freq →
      2 ≤ freq ∧ ∀ i ∈ s, C i*Real.exp (D i*Ξ)*freq^(-p i) < δ i := by
  classical
  let cap (i : ι) := 1+(D i+E i+max 0 (Real.log (C i)))/p i
  let caps := insert (Real.log 2) (s.image cap)
  have hTwo : Real.log 2 ∈ caps := Finset.mem_insert_self _ _
  let L := caps.max' ⟨_,hTwo⟩
  have hL : Real.log 2 ≤ L := Finset.le_max' _ _ hTwo
  refine ⟨L,hL,?_⟩
  intro freq hf
  have hLg : Real.log 2 ≤ L*Ξ := hL.trans
    (le_mul_of_one_le_right ((Real.log_nonneg one_le_two).trans hL) hΞ)
  have hTwoFreq : 2 ≤ freq := by
    rw [← Real.exp_log zero_lt_two]
    exact (Real.exp_le_exp.mpr hLg).trans hf
  have hf₀ := zero_lt_two.trans_le hTwoFreq
  refine ⟨hTwoFreq,?_⟩
  intro i hi
  have hCi : cap i ≤ L := Finset.le_max' caps _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem cap hi))
  have hFreq : L*Ξ ≤ Real.log freq := by
    have h := Real.log_le_log (Real.exp_pos (L*Ξ)) hf
    rwa [Real.log_exp] at h
  have hLi : cap i*Ξ ≤ Real.log freq :=
    (mul_le_mul_of_nonneg_right hCi (zero_le_one.trans hΞ)).trans hFreq
  exact packetFrequency_strict_margin (hC i hi) hΞ (hp i hi) (hδ i hi) hf₀ (hPay i hi) hLi

end ChaplyginBlowup.Acoustic

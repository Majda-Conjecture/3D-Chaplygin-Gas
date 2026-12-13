import ChaplyginBlowup.SoundProfileHomogeneousArrayEnvelope

/-! Pay the forward and history-labelled transverse recurrences with
one prescribed spatial shift for the entire finite construction. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12000000 in
theorem transversePropagationArrayCosts_le_exp {A : ℕ → ℝ}
    {Ct s r U HB CQ CB CV D₂ dY : ℝ} (N p : ℕ) (hp : p ≤ N)
    (hU : 1 ≤ U) (hCt : 0 ≤ Ct) (hs : 0 < s) (hsU : s ≤ Real.exp U)
    (hr : 0 ≤ r) (hrU : r ≤ Real.exp U) (hY : 0 ≤ dY) (hYU : dY ≤ Real.exp U)
    (hB₀ : 0 ≤ HB) (hB : HB ≤ Real.exp U) (hQ₀ : 0 ≤ CQ) (hQU : CQ ≤ Real.exp U)
    (hCB₀ : 0 ≤ CB) (hCBU : CB ≤ Real.exp U) (hCV₀ : 0 ≤ CV) (hCVU : CV ≤ Real.exp U)
    (hD₂U : D₂ ≤ Real.exp U) (hA : ∀ j ≤ p, 1+A j ≤ U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let RW : ℕ → ℝ := Nat.rec s (fun _ r => 8*r)
    let HW := HB*(1+3*CB*(2:ℝ)^p)^p
    let loss (j : ℕ) := 4*RW j*Real.exp (Ct*(1+A j)*2^16*(θ⁻¹)^15)
    let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^p*(3*CQ*HW)) (fun j h => h*(1+(2:ℝ)^p*(3*CV*loss j)))
    let Rout (j : ℕ) := 2*(r*((dY+1)*(4*RW j)+2)*Real.exp (A j))
    let D := ∑ j ∈ range (p+1), (D₂*HJ j+HJ j)
    let rOut := 1+∑ j ∈ range (p+1), Rout j
    D ≤ Real.exp ((272+10*Ct*(2:ℝ)^31)*Q^33*U) ∧ rOut ≤ Real.exp (24*Q*U) := by
  intro Q θ RW HW loss HJ Rout D rOut
  let B := (p:ℝ)+1
  let C := Ct*(Q/B)^15
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB₁ : 1 ≤ B := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hBpos := zero_lt_one.trans_le hB₁
  have hBQ : B ≤ Q := add_le_add (by exact_mod_cast hp) le_rfl
  have hC : 0 ≤ C := by dsimp only [C]; positivity [zero_le_one.trans hQ]
  obtain ⟨hD,hR⟩ := leadingHomogeneousArrayCosts_le_exp (A := A) (Ct := C) (D₂ := D₂) p
    hU hC hs hsU hr hrU hY hYU hB₀ hB hQ₀ hQU hCB₀ hCBU hCV₀ hCVU hD₂U hA
  have hPhase (j : ℕ) : 4*RW j*Real.exp (C*(1+A j)*2^16*(((2*B)⁻¹)⁻¹)^15) = loss j := by
    dsimp only [loss,θ,C]
    rw [inv_inv,inv_inv,div_pow,mul_pow (2:ℝ) B,mul_pow (2:ℝ) Q]
    congr 2
    field_simp [hBpos.ne']
  change (∑ j ∈ range (p+1), (D₂*Nat.rec ((2:ℝ)^p*(3*CQ*HW))
    (fun i h => h*(1+(2:ℝ)^p*(3*CV*(4*RW i*Real.exp (C*(1+A i)*2^16*(((2*B)⁻¹)⁻¹)^15))))) j+
    Nat.rec ((2:ℝ)^p*(3*CQ*HW))
      (fun i h => h*(1+(2:ℝ)^p*(3*CV*(4*RW i*Real.exp (C*(1+A i)*2^16*(((2*B)⁻¹)⁻¹)^15))))) j)) ≤
    Real.exp ((272+10*C*(2:ℝ)^31)*B^18*U) at hD
  simp only [hPhase] at hD
  change D ≤ _ at hD
  have hCU : C ≤ Ct*Q^15 := by
    apply mul_le_mul_of_nonneg_left _ hCt
    exact pow_le_pow_left₀ (by positivity [zero_le_one.trans hQ])
      (div_le_self (zero_le_one.trans hQ) hB₁) _
  have hBpow : B^18 ≤ Q^18 := pow_le_pow_left₀ hBpos.le hBQ _
  have hQpow : 1 ≤ Q^15 := one_le_pow₀ hQ
  have hFactor : 272+10*C*(2:ℝ)^31 ≤ (272+10*Ct*(2:ℝ)^31)*Q^15 := by
    have hTerm := mul_le_mul_of_nonneg_right hCU (by positivity : 0 ≤ 10*(2:ℝ)^31)
    nlinarith only [hTerm,hQpow]
  have hCost : (272+10*C*(2:ℝ)^31)*B^18*U ≤ (272+10*Ct*(2:ℝ)^31)*Q^33*U := by
    calc
      _ ≤ ((272+10*Ct*(2:ℝ)^31)*Q^15)*Q^18*U :=
        mul_le_mul_of_nonneg_right (mul_le_mul hFactor hBpow (by positivity) (by positivity [zero_le_one.trans hQ]))
          (zero_le_one.trans hU)
      _ = _ := by ring
  refine ⟨hD.trans (Real.exp_le_exp.mpr hCost),?_⟩
  change max r rOut ≤ Real.exp (24*B*U) at hR
  exact (le_max_right _ _).trans (hR.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBQ (by norm_num)) (zero_le_one.trans hU))))

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.RayHistoryTimePower
import ChaplyginBlowup.RayHistoryReferencePower

/-! One exponent controls every displayed norm and label-comparison
coefficient of the common history family. -/

noncomputable section
namespace ChaplyginBlowup.Ray

theorem history_family_budgets_le_power (k r : ℕ) {T Kh R : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hKh : 2 ≤ Kh) (hTime : T⁻¹ ≤ Kh^k)
    (hR : 0 ≤ R) (hRBound : R ≤ Kh^r) :
    let B := Kh^k
    let K := 2*(1+T^2)*(B*(1+B*T))^2
    let P := 2*B*(1+T)^2+3*B^2*T^2
    let Wc := (B*K*P+1)*B*R
    let Dc := B*Wc+(B+9*B^2)*B*(B*R)
    let Vc := Wc/Real.sqrt T+Real.sqrt T*Dc
    let d := r+9*k+9
    R ≤ Kh^d ∧ B*R ≤ Kh^d ∧
      (1/Real.sqrt T+Real.sqrt T*B)*(B*R) ≤ Kh^d ∧
      K*P*B*R ≤ Kh^d ∧ Wc ≤ Kh^d ∧ Dc ≤ Kh^d ∧ Vc ≤ Kh^d := by
  intro B K P Wc Dc Vc d
  have hKh₁ : 1 ≤ Kh := one_le_two.trans hKh
  have hKh₀ : 0 ≤ Kh := zero_le_one.trans hKh₁
  have hB₁ : 1 ≤ B := one_le_pow₀ hKh₁
  have hB : 0 ≤ B := zero_le_one.trans hB₁
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  obtain ⟨h₂,h₁,hTrace⟩ := history_time_factors_le_power k hT hT₁ hKh hTime
  have hBase {c : ℝ} (hc : c ≤ Kh^(8*k+9)) : c*B*R ≤ Kh^d := by
    calc
      _ ≤ (Kh^(8*k+9)*B)*Kh^r := mul_le_mul
        (mul_le_mul_of_nonneg_right hc hB) hRBound hR (by positivity)
      _ = _ := by
        dsimp only [B,d]
        rw [← pow_add,← pow_add]
        congr 1
        omega
  have hR' : R ≤ Kh^d := hRBound.trans
    (pow_le_pow_right₀ hKh₁ (by dsimp only [d]; omega))
  have hBR : B*R ≤ Kh^d := by
    simpa only [one_mul] using hBase (one_le_pow₀ hKh₁ : (1:ℝ) ≤ Kh^(8*k+9))
  have hInv : 1/Real.sqrt T ≤ B := by
    rw [one_div,← Real.sqrt_inv]
    apply (Real.sqrt_le_left hB).mpr
    exact hTime.trans (by simpa only [pow_one] using pow_le_pow_right₀ hB₁ (by decide : 1 ≤ 2))
  have hSqrt : Real.sqrt T ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by simpa using hT₁)
  have hFactor : 1/Real.sqrt T+Real.sqrt T*B ≤ Kh^(8*k+9) := by
    calc
      _ ≤ B+1*B := add_le_add hInv (mul_le_mul_of_nonneg_right hSqrt hB)
      _ = 2*B := by ring
      _ ≤ Kh*Kh^k := mul_le_mul_of_nonneg_right hKh hB
      _ = Kh^(k+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ hKh₁ (by omega)
  have hAbsolute : (1/Real.sqrt T+Real.sqrt T*B)*(B*R) ≤ Kh^d := by
    simpa only [mul_assoc] using hBase hFactor
  have hKP : K*P ≤ Kh^(8*k+9) := by
    calc
      _ ≤ B*(K*P) := le_mul_of_one_le_left (mul_nonneg hK hP) hB₁
      _ ≤ B*K*P+1 := by rw [← mul_assoc]; exact le_add_of_nonneg_right zero_le_one
      _ ≤ _ := h₂
  have hCoordinate : K*P*B*R ≤ Kh^d := hBase hKP
  have hW : Wc ≤ Kh^d := hBase h₂
  have hD : Dc ≤ Kh^d := by
    calc
      _ = (B*(B*K*P+1)+(B+9*B^2)*B)*B*R := by dsimp only [Dc,Wc]; ring
      _ ≤ _ := hBase h₁
  have hV : Vc ≤ Kh^d := by
    calc
      _ = ((B*K*P+1)/Real.sqrt T+
          Real.sqrt T*(B*(B*K*P+1)+(B+9*B^2)*B))*B*R := by dsimp only [Vc,Dc,Wc]; ring
      _ ≤ _ := hBase hTrace
  exact ⟨hR',hBR,hAbsolute,hCoordinate,hW,hD,hV⟩

end ChaplyginBlowup.Ray

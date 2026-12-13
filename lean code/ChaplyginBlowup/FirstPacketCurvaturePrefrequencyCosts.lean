import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The cost of the actual ray and the first packet's finite profile is
paid before choosing Mach. The velocity Jacobian is converted to the slow
time variable on the same scale as the selected exact seed. -/

noncomputable section

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 2500000 in
theorem first_packet_curvature_prefrequency_costs
    {μ X T Rm L Cflow Cw Csp price Cprofile U : ℝ}
    (hμ : 0 < μ) (hX : 1 ≤ X) (hRm : 0 < Rm) (hL : 0 < L)
    (hScale : X = μ^(-1/(Rm*L))) (hFlow : 0 ≤ Cflow) (hW : 0 ≤ Cw)
    (hSp : 0 ≤ Csp) (hPrice : 0 ≤ price) :
    let z := X^(1/4:ℝ)
    let slope := (1+Rm)*L
    let G := 1+(1+Rm)*Real.log (X^L)
    let K := Real.exp (Cflow*G)
    let Λ := 1+Real.log (1+T)+Real.log K+Cw*G
    let B := μ⁻¹*Real.exp (Csp*Λ)
    let Uerr := price*U+Csp*Λ+8*z+Real.log (max 1 (2*Real.pi))
    let c := Csp*(2+Cflow+Cw)
    Real.log (1+T) ≤ G → U ≤ Cprofile*z →
    Real.log B ≤ (Rm*L+c*(1+slope))*(1+Real.log X) ∧
      Uerr ≤ (price*Cprofile+c*(1+4*slope)+8+Real.log (max 1 (2*Real.pi)))*z := by
  intro z slope G K Λ B Uerr c hLogT hU
  have hXp := zero_lt_one.trans_le hX
  have hz : 1 ≤ z := Real.one_le_rpow hX (by norm_num)
  have hSlope : 0 ≤ slope := mul_nonneg (by positivity) hL.le
  have hLog := Real.log_nonneg hX
  have hProd : 0 < Rm*L := mul_pos hRm hL
  have hZ : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul hXp.le]
    norm_num
  have hLogX : Real.log X ≤ 4*z := by
    rw [← hZ,Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz)]
  have hG : G = 1+slope*Real.log X := by
    dsimp only [G,slope]
    rw [Real.log_rpow hXp]
    ring
  have hG₁ : 1 ≤ G := by rw [hG]; exact le_add_of_nonneg_right (mul_nonneg hSlope hLog)
  have hPoly : G ≤ (1+slope)*(1+Real.log X) := by
    rw [hG]
    nlinarith only [hSlope,hLog]
  have hPower : G ≤ (1+4*slope)*z := by
    rw [hG]
    nlinarith only [hz,mul_le_mul_of_nonneg_left hLogX hSlope]
  have hΛ : Λ ≤ (2+Cflow+Cw)*G := by
    have hLogK : Real.log K = Cflow*G := Real.log_exp _
    dsimp only [Λ]
    rw [hLogK]
    nlinarith only [hLogT,hG₁]
  have hC : 0 ≤ c := by dsimp only [c]; positivity
  have hCΛ : Csp*Λ ≤ c*G := by
    simpa only [c,mul_assoc] using mul_le_mul_of_nonneg_left hΛ hSp
  have hMuLog : -Real.log μ = (Rm*L)*Real.log X := by
    rw [hScale,Real.log_rpow hμ]
    field_simp [hProd.ne'] <;> ring
  have hBlog : Real.log B = -Real.log μ+Csp*Λ := by
    dsimp only [B]
    rw [Real.log_mul (inv_ne_zero hμ.ne') (Real.exp_pos _).ne',Real.log_inv,Real.log_exp]
  constructor
  · rw [hBlog,hMuLog]
    have hFirst : (Rm*L)*Real.log X ≤ (Rm*L)*(1+Real.log X) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hProd.le
    have hSecond := hCΛ.trans (mul_le_mul_of_nonneg_left hPoly hC)
    exact (add_le_add hFirst hSecond).trans_eq (by ring)
  · have hπ := Real.log_nonneg (le_max_left (1:ℝ) (2*Real.pi))
    have hFixed := le_mul_of_one_le_right hπ hz
    have hProfile := mul_le_mul_of_nonneg_left hU hPrice
    have hReadout := hCΛ.trans (mul_le_mul_of_nonneg_left hPower hC)
    dsimp only [Uerr]
    calc
      _ ≤ price*(Cprofile*z)+c*((1+4*slope)*z)+8*z+Real.log (max 1 (2*Real.pi))*z :=
        add_le_add (add_le_add (add_le_add hProfile hReadout) (le_refl (8*z))) hFixed
      _ = _ := by ring

end ChaplyginBlowup.Seed

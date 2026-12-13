import ChaplyginBlowup.NewtonQuadraticScaledOrderCost
import ChaplyginBlowup.ManuscriptFourierNorm

/-! The physical input caps of one bilinear product give the finite-order
Newton exponent after the two actual Fourier conversions. -/

noncomputable section

namespace ChaplyginBlowup.Newton

open Sobolev

set_option maxHeartbeats 15000000 in
theorem exists_scaledBilinearBudget_of_physicalCaps {D : ℝ} (hD : 0 ≤ D) (b : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G freq : ℝ}, 1 ≤ G → 1 ≤ freq → Real.log freq ≤ G →
      ∀ (m : ℕ), let j := b+m
      ∀ {S Uh Ul Vh Vl : ℝ}, 0 ≤ Uh → 0 ≤ Ul → 0 ≤ Vh → 0 ≤ Vl →
      S ≤ angularFourierFactor*(D*(2:ℝ)^(5*j)*(2:ℝ)^(4*(j+1)^3)*(2:ℝ)^(4*(j+1)^2))*
        max ((freq^(j+1)*Uh/angularFourierFactor)*(freq^b*Vl/angularFourierFactor))
          ((freq^b*Ul/angularFourierFactor)*(freq^(j+1)*Vh/angularFourierFactor)) →
      S ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*max (Uh*Vl) (Ul*Vh) := by
  obtain ⟨C,hC,hCost⟩ := exists_newtonQuadraticScaledOrderCost
    (div_nonneg hD angularFourierFactor_pos.le) b
  refine ⟨C,hC,?_⟩
  intro G freq hG hf hLog m j S Uh Ul Vh Vl hUh hUl hVh hVl hS
  let a := angularFourierFactor
  let B := D*(2:ℝ)^(5*j)*(2:ℝ)^(4*(j+1)^3)*(2:ℝ)^(4*(j+1)^2)
  let R := freq^(b+j+1)/a^2
  let M := max (Uh*Vl) (Ul*Vh)
  have hR : 0 ≤ R := div_nonneg (pow_nonneg (zero_le_one.trans hf) _) (sq_nonneg _)
  have hM : 0 ≤ M := (mul_nonneg hUh hVl).trans (le_max_left _ _)
  have hAux (x y : ℝ) : (freq^(j+1)*x/a)*(freq^b*y/a) = R*(x*y) := by
    dsimp only [R]
    rw [show b+j+1 = b+(j+1) by omega,pow_add]
    ring
  have hRev : (freq^b*Ul/a)*(freq^(j+1)*Vh/a) = R*(Ul*Vh) := by
    rw [mul_comm,hAux,mul_comm Vh Ul]
  have h' : S ≤ (a*B*R)*M := by
    change S ≤ a*B*max _ _ at hS
    rw [hAux Uh Vl,hRev,← mul_max_of_nonneg _ _ hR,← mul_assoc] at hS
    exact hS
  have hE : a*B*R = (D/a)*freq^(b+j+1)*(2:ℝ)^(5*j+4*(j+1)^3+4*(j+1)^2) := by
    dsimp only [B,R]
    simp only [pow_add]
    field_simp [show a ≠ 0 from angularFourierFactor_pos.ne']
  refine h'.trans (mul_le_mul_of_nonneg_right ?_ hM)
  rw [hE]
  have hBase : 0 ≤ (D/a)*freq^(b+j+1) :=
    mul_nonneg (div_nonneg hD angularFourierFactor_pos.le) (pow_nonneg (zero_le_one.trans hf) _)
  have hPower : 5*j+4*(j+1)^3+4*(j+1)^2 ≤ 7*j+4*(j+1)^3+4*(j+1)^2+2 := by omega
  have hTwo := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hPower
  exact (mul_le_mul_of_nonneg_left hTwo hBase).trans (hCost hG hf hLog m)

end ChaplyginBlowup.Newton

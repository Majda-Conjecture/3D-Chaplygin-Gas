import ChaplyginBlowup.NewtonPhysicalTimeCoefficientCost
import ChaplyginBlowup.NewtonLinearCoefficientBudget
import ChaplyginBlowup.ManuscriptInverseNorm

/-! The cost of the same spatial and time estimates fits the first
Newton tame bound with its constant chosen before the current trial. -/

noncomputable section

namespace ChaplyginBlowup.Newton

open Sobolev

theorem exists_weightedNewtonLinearCost_of_manuscriptGrowth
    {D Cbg B : ℝ} (hD : 1 ≤ D) (hCbg : 0 ≤ Cbg) (hB : 0 ≤ B)
    (dHigh a₀ bLin b dBg : ℕ) (hb : bLin+2 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T G freq P A : ℝ}, 1 ≤ G → 1 ≤ freq → 1 ≤ P → Real.log freq ≤ G →
        Real.log P ≤ B*G → 0 ≤ A → A ≤ P^a₀ → Real.sqrt T ≤ P^a₀ →
      ∀ m : ℕ, let j := b+m
      let growth (i : ℕ) := P^(dHigh*(i+1)^2)*Real.exp ((dHigh:ℝ)*((i:ℝ)+1)^5)
      let K := growth j*Real.sqrt T
      let Klo := growth (bLin+2)*Real.sqrt T*(2+angularFourierFactor*P^a₀)
      let H := 6*(D*(2:ℝ)^(9*j^2))^2*(1+A)^2
      let Dbg := (1+angularFourierFactor*Cbg)*P^(dBg*(j+1)^2)*Real.exp (239*((j:ℝ)+1)^3)
      (H*(2+K+Klo))*max 2 (Dbg*(1+2/angularFourierFactor))*freq^(j+b+2) ≤
        Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6) := by
  let α := angularFourierFactor
  let K₀ := 24*D^2*(5+α)
  let D₀ := (1+α*Cbg)*(1+2/α)
  let hα : 0 < α := angularFourierFactor_pos
  obtain ⟨C,hC,hCost⟩ :=
    exists_newtonLinearOrderCost_of_physicalCoefficients
      (K₀ := K₀) (D₀ := D₀) (A₁ := (dHigh:ℝ)+4*a₀) (A₂ := dBg)
      (B₁ := (dHigh:ℝ)+18) (B₂ := 239) (L := B)
      (by dsimp only [K₀]; positivity) (by dsimp only [D₀]; positivity)
      (by positivity) (Nat.cast_nonneg _) (by positivity) (by norm_num) hB b
  refine ⟨C,hC,?_⟩
  intro T G freq P A hG hf hP hLog hLogP hA hAL hT m j growth K Klo H Dbg
  let s : ℝ := (j:ℝ)+1
  have hs : 1 ≤ s := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hJ : bLin+2 ≤ j := hb.trans (Nat.le_add_right _ _)
  have htime : H*(2+K+Klo) ≤ K₀*P^(dHigh*(j+1)^2+4*a₀)*
      Real.exp ((dHigh:ℝ)*s^5+18*s^2) := by
    simpa only [H,K,Klo,growth,K₀,s,α] using
      (physicalTimeCoefficient_le_of_spatialBounds (D := D) hP hA hα.le dHigh a₀ bLin j hJ hAL hT)
  have hPow : P^(dHigh*(j+1)^2+4*a₀) ≤ P^(((dHigh:ℝ)+4*a₀)*s^2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hP ?_
    push_cast
    change (dHigh:ℝ)*s^2+4*a₀ ≤ ((dHigh:ℝ)+4*a₀)*s^2
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hs (n := 2)) (by positivity : 0 ≤ 4*(a₀:ℝ))
    linarith only [h]
  have hExp₁ : Real.exp ((dHigh:ℝ)*s^5+18*s^2) ≤ Real.exp (((dHigh:ℝ)+18)*s^6) := by
    apply Real.exp_le_exp.mpr
    have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 5 ≤ 6))
      (Nat.cast_nonneg (α := ℝ) dHigh)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 2 ≤ 6))
      (by norm_num : (0:ℝ) ≤ 18)
    linarith only [h₅,h₂]
  have hK : H*(2+K+Klo) ≤ K₀*P^(((dHigh:ℝ)+4*a₀)*s^2)*Real.exp (((dHigh:ℝ)+18)*s^6) :=
    htime.trans (mul_le_mul (mul_le_mul_of_nonneg_left hPow (by dsimp only [K₀]; positivity))
      hExp₁ (Real.exp_nonneg _) (by dsimp only [K₀]; positivity))
  have hPowBg : P^(dBg*(j+1)^2) = P^((dBg:ℝ)*s^2) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have hExp₂ : Real.exp (239*s^3) ≤ Real.exp (239*s^6) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 3 ≤ 6)) (by norm_num))
  have hDbg : Dbg*(1+2/α) ≤ D₀*P^((dBg:ℝ)*s^2)*Real.exp (239*s^6) := by
    calc
      _ = D₀*P^((dBg:ℝ)*s^2)*Real.exp (239*s^3) := by dsimp only [Dbg,D₀]; rw [hPowBg]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp₂ (by dsimp only [D₀]; positivity)
  exact hCost hG hf hP hLog hLogP m hK hDbg

end ChaplyginBlowup.Newton

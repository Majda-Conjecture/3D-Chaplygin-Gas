import ChaplyginBlowup.NewtonCarlemanControl
import ChaplyginBlowup.NewtonRadiusLossConstant
import ChaplyginBlowup.NewtonRadiusSchedule

/-! Choose the second Newton loss before choosing the time interval,
frequency, or function spaces. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

theorem exists_carlemanNorm_diagonal_remainder_on_schedule
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G freq : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G →
      ∀ (n : ℕ) (U S : ℕ → ℝ≥0∞),
      (∀ m, S m ≤ ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6))*
        (U (m+1)*U 0+U 0*U (m+1))) →
      carlemanNorm (iterationRadius 1 (n+1)*G) freq S ≤
        ENNReal.ofReal (Real.exp (K*G*(radiusLoss n)⁻¹^15))*
          (carlemanNorm ((iterationRadius 1 n+radiusLoss n)*G) freq U)^2 := by
  obtain ⟨K,hK,hShift⟩ := exists_newton_finiteOrderLoss hC
  refine ⟨K+1,by positivity,?_⟩
  intro G freq hG hf hLog n U S hCost
  let a := iterationRadius 1 n+radiusLoss n
  let δ := radiusLoss n
  have hδ : 0 < δ := radiusLoss_pos n
  have ha : 1 ≤ a := (iterationRadius_bounds 1 n).1.trans (iterationRadius_bounds 1 n).2.1.le
  have hNext : a+δ = iterationRadius 1 (n+1) := by
    rw [iterationRadius_succ]
    dsimp only [a,δ]
    ring
  have hRadius : a+δ ≤ 2 := by
    rw [hNext]
    exact (iterationRadius_bounds 1 n).2.2.2.trans (by norm_num)
  have hδ₁ : δ ≤ 1 := by linarith
  have h := carlemanNorm_of_tame_product (zero_lt_one.trans_le hf)
    (Real.exp_nonneg (K*G*δ⁻¹^15))
    (fun m => Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)) U U S
    (fun m => hShift hG hf hLog ha hδ hRadius m 1 (by decide)) hCost
  rw [hNext,mul_assoc _ (carlemanNorm _ _ _) _,← pow_two] at h
  exact h.trans (by gcongr; exact two_mul_exp_radiusLoss_le hG hδ hδ₁)

end ChaplyginBlowup.Newton

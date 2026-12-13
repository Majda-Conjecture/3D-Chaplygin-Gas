import ChaplyginBlowup.SoundProfileLongitudinalExponentialCost

/-! Combine the actual leading-wave array costs with the first acoustic
drive, keeping the exponent of the derivative weight separate. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Finset

set_option maxHeartbeats 8000000 in
theorem closedFirstSoundPrefix_costs_le_exp :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {Cs A r H d C B D U UA : ℝ} {m₀ : Space} (N : ℕ) (Cz : ℕ → ℝ),
      1 ≤ U → 0 ≤ Cs → 0 ≤ A → 1+A ≤ UA → UA ≤ U →
      1 ≤ r → 0 ≤ H → 0 < d → m₀ ≠ 0 → 0 ≤ C → 0 ≤ B → 0 ≤ D →
      r ≤ Real.exp U → 1+H ≤ Real.exp U → d⁻¹ ≤ Real.exp U → ‖m₀‖⁻¹ ≤ Real.exp U →
      C ≤ Real.exp U → B ≤ Real.exp U → D ≤ Real.exp U →
      (∀ j ≤ N+1, 0 ≤ Cz j ∧ Cz j ≤ Real.exp U) →
      let Q := ((N+1:ℕ):ℝ)+1
      let θ := (2*Q)⁻¹
      let U' := (56+2*Q)*U
      let F := closedFirstAcousticDriveWordCap (N+1) Cz (fun _ => D)
      let P := closedLongitudinalStepArrayBudget Cs A r θ H d C B F F m₀
      1+(A+θ*(1+A)) ≤ 2*UA ∧
      max r P.2 ≤ Real.exp ((C₀+9)*U') ∧
      max D (max 0 P.1) ≤ Real.exp ((C₀+14+Cs*(2:ℝ)^32*Q^15)*U') := by
  obtain ⟨C₀,hC₀,estimate⟩ := closedLongitudinalStepArrayBudget_le_exp
  refine ⟨C₀,hC₀,?_⟩
  intro Cs A r H d C B D U UA m₀ N Cz hU hCs hA hAUA hUA hr hH hd hm hC hB hD
    hrU hHU hdU hmU hCU hBU hDU hCz Q θ U' F P
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg (N+1))
  have hQ₀ := zero_le_one.trans hQ
  have hU₀ := zero_le_one.trans hU
  have hUU : U ≤ U' := le_mul_of_one_le_left hU₀ (by linarith only [hQ] : 1 ≤ 56+2*Q)
  have hLift := Real.exp_le_exp.mpr hUU
  have hF : F ≤ Real.exp U' := closedFirstAcousticDriveWordCap_le_exp (N+1) hU
    (fun j hj => (hCz j hj).2) (fun _ _ => ⟨hD,hDU⟩)
  have hF₀ : 0 ≤ F := by
    unfold F closedFirstAcousticDriveWordCap
    apply sum_nonneg
    intro j hj
    refine mul_nonneg (by norm_num) (sum_nonneg fun i hi => mul_nonneg ?_ hD)
    exact (hCz i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans (Nat.le_of_lt_succ (mem_range.mp hj)))).1
  have hAU : A ≤ U' := (le_add_of_nonneg_left zero_le_one).trans (hAUA.trans (hUA.trans hUU))
  obtain ⟨hP₁,hP₂⟩ := estimate (Cs := Cs) (A := A) (N+1) (hU.trans hUU) hCs hAU hH hd hm
    (zero_le_one.trans hr) hC hB hF₀ hF₀ (hrU.trans hLift) (hHU.trans hLift) (hdU.trans hLift)
    (hmU.trans hLift) (hCU.trans hLift) (hBU.trans hLift) hF hF
  have hθ : θ ≤ 1 := (inv_le_one₀ (mul_pos zero_lt_two (zero_lt_one.trans_le hQ))).2 (by linarith only [hQ])
  have hU' : 0 ≤ U' := hU₀.trans hUU
  refine ⟨?_,max_le ?_ hP₂,max_le ?_ (max_le (Real.exp_nonneg _) hP₁)⟩
  · calc
      _ = (1+A)*(1+θ) := by ring
      _ ≤ UA*2 := mul_le_mul hAUA (by linarith only [hθ]) (by dsimp only [θ]; positivity)
        (le_trans (by positivity : 0 ≤ 1+A) hAUA)
      _ = _ := by ring
  · exact hrU.trans (hLift.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left hU' (by linarith only [hC₀]))))
  · have hCoef : 1 ≤ C₀+14+Cs*(2:ℝ)^32*Q^15 := by
      linarith only [hC₀,mul_nonneg (mul_nonneg hCs (by positivity : 0 ≤ (2:ℝ)^32)) (pow_nonneg hQ₀ 15)]
    exact hDU.trans (hLift.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left hU' hCoef)))

end ChaplyginBlowup.Acoustic

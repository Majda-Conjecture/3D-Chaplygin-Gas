import ChaplyginBlowup.SoundProfileMeanSourceWordCost
import ChaplyginBlowup.SoundProfileMeanArrayBudget

/-! Apply the mean solve's exact array cost to the common logarithmic
budget of the preceding profile levels. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Finset

/-- The mean forcing retains both the actual angular coupling and the
normalizing amplitude bound. Its logarithm is paid by a polynomial in
the order and the retained time grade. -/
theorem closedMeanSourceUniformWordCap_le_exp {n q : ℕ} {Peak U : ℝ}
    {Bphase : ℕ → ℝ} {Hm Hu : ℕ → ℕ → ℝ}
    (hn : 1 ≤ n) (hU : 1 ≤ U) (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hPhase : ∀ j ≤ q, 0 ≤ Bphase j ∧ Bphase j ≤ Real.exp U)
    (hProfiles : ∀ i ∈ Icc 1 n, ∀ j ≤ q,
      (0 ≤ Hm i j ∧ Hm i j ≤ Real.exp U) ∧ (0 ≤ Hu i j ∧ Hu i j ≤ Real.exp U)) :
    closedMeanSourceUniformWordCap n q Peak Bphase Hm Hu ≤ Real.exp ((50+3*(q:ℝ)+2*(n:ℝ))*U) := by
  have hU₀ := zero_le_one.trans hU
  have hB : 1 ≤ Real.exp (3*U) := Real.one_le_exp (by positivity)
  have hE₃ : Real.exp U ≤ Real.exp (3*U) := Real.exp_le_exp.mpr (by linarith only [hU₀])
  have hProfiles' (i : ℕ) (hi : i ∈ Icc 1 n) (j : ℕ) (hj : j ≤ q) :
      let C := (if i=n then 0 else Hm i j)+Peak*Hu i j
      0 ≤ C ∧ C ≤ Real.exp (3*U) := by
    obtain ⟨⟨hm₀,hmU⟩,⟨hu₀,huU⟩⟩ := hProfiles i hi j hj
    have hm : (if i=n then 0 else Hm i j) ≤ Real.exp U := by
      split
      · exact Real.exp_nonneg _
      · exact hmU
    have hm₀' : 0 ≤ (if i=n then 0 else Hm i j) := by
      split
      · exact le_rfl
      · exact hm₀
    have hPeak₂ : Peak*Hu i j ≤ Real.exp (2*U) := by
      rw [two_mul,Real.exp_add]
      exact mul_le_mul hPeakU huU hu₀ (Real.exp_nonneg _)
    refine ⟨add_nonneg hm₀' (mul_nonneg hPeak hu₀),?_⟩
    calc
      _ ≤ Real.exp (2*U)+Real.exp (2*U) :=
        add_le_add (hm.trans (Real.exp_le_exp.mpr (by linarith only [hU₀]))) hPeak₂
      _ = Real.exp (2*U)*2 := by ring
      _ ≤ Real.exp (2*U)*Real.exp U := mul_le_mul_of_nonneg_left
        (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)) (Real.exp_nonneg _)
      _ = Real.exp (3*U) := by rw [← Real.exp_add]; congr 1; ring
  have hCap := closedMeanSourceUniformWordCap_le hB
    (fun j hj => ⟨(hPhase j hj).1,(hPhase j hj).2.trans hE₃⟩) hProfiles' hn
  have hQ : ((q:ℝ)+1)^3 ≤ Real.exp (3*((q:ℝ)+1)) := by
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp ((q:ℝ)+1)]) 3
  have hN : (n:ℝ)^2+1 ≤ Real.exp (2*(n:ℝ)+1) := by
    have h₁ : (n:ℝ) ≤ Real.exp (n:ℝ) := by linarith only [Real.add_one_le_exp (n:ℝ)]
    have h₂ : (n:ℝ)^2 ≤ Real.exp (2*(n:ℝ)) := by
      rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) h₁ 2
    calc
      _ ≤ Real.exp (2*(n:ℝ))+Real.exp (2*(n:ℝ)) := add_le_add h₂ (Real.one_le_exp (by positivity))
      _ = Real.exp (2*(n:ℝ))*2 := by ring
      _ ≤ _ := by rw [Real.exp_add]; gcongr; exact Real.exp_one_gt_two.le
  have hK : (Real.exp (3*U))^3 = Real.exp (9*U) := by
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    push_cast
    ring
  have h36 : (36:ℝ) ≤ Real.exp 36 := by linarith only [Real.add_one_le_exp (36:ℝ)]
  refine hCap.trans ?_
  rw [hK]
  calc
    _ ≤ Real.exp 36*Real.exp (3*((q:ℝ)+1))*Real.exp (2*(n:ℝ)+1)*Real.exp (9*U) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h36 hQ (by positivity) (Real.exp_nonneg _))
        hN (by positivity) (by positivity)) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hpay := mul_le_mul_of_nonneg_left hU (show 0 ≤ 41+3*(q:ℝ)+2*(n:ℝ) by positivity)
      nlinarith only [hpay]

end ChaplyginBlowup.Acoustic

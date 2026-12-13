import ChaplyginBlowup.SoundProfileMeanArrayBudget

/-! The derivative exponent of the mean right inverse depends on the
old exponent and low background cap alone. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem closedProfileMeanArrayBudget_exponent_le
    {Cs Cd Ce T Plo A r H Bc Csrc aWt U : ℝ} {bLin dHigh q : ℕ}
    (hU : 1 ≤ U) (hA : A ≤ U) (hP : Real.log Plo ≤ U) :
    let d : ℝ := (bLin+2:ℕ)
    let C := 149+(dHigh:ℝ)*((d+1)^2+(d+1)^5)
    let B := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc Csrc aWt bLin dHigh q
    1+B.2 ≤ C*U := by
  intro d C B
  let A₀ := max A 33
  let A₁ := A₀+(1+A₀)
  let loss := 9+(dHigh:ℝ)*(Real.log Plo*(d+1)^2+(d+1)^5)
  have h₀ : A₀ ≤ 34*U := max_le (by linarith) (by linarith)
  have h₁ : A₁ ≤ 69*U := by dsimp only [A₁]; linarith
  have hd : 0 ≤ d+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hlog := mul_le_mul_of_nonneg_right hP (sq_nonneg (d+1))
  have hbase := mul_le_mul_of_nonneg_left hU (pow_nonneg hd 5)
  have hgrowth := mul_le_mul_of_nonneg_left (add_le_add hlog hbase) (Nat.cast_nonneg dHigh : (0:ℝ) ≤ dHigh)
  change 1+(A₁+(1+A₁+loss)) ≤ C*U
  dsimp only [loss,C]
  nlinarith only [h₁,hgrowth,hU]

end ChaplyginBlowup.Acoustic

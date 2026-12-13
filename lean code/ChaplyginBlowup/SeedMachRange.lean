import ChaplyginBlowup.SeedFrequencyParameters

/-! Realize the prescribed seed scales for every sufficiently small
Mach number, with one geometric threshold and one slow-time bound. -/

noncomputable section

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 6400000 in
theorem exists_seedMachRange {X₀ τ₀ μseed L R : ℝ} (hX₀ : 2 ≤ X₀)
    (hτ₀ : 0 < τ₀) (hμseed : 0 < μseed) (hL : 0 < L) (hR : 0 < R) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ μseed ∧ μ₀ ≤ 1/2 ∧
      ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
        let D := R*L
        let X := μ^(-1/D)
        let freq := X^L
        let τ := 6*X^(-(498:ℝ))
        X₀ ≤ X ∧ 1 ≤ freq ∧ 0 < τ ∧ τ ≤ τ₀ ∧ τ ≤ 1 ∧
          X^(-D) = μ ∧ freq = μ^(-1/R) ∧ freq^(-R) = μ ∧ τ/μ ≤ μ⁻¹ ∧
          ∀ cost : ℝ, 10*cost ≤ L → X^cost ≤ freq^(1/10:ℝ) := by
  let D := R*L
  let X₁ := max X₀ (max 6 (6/τ₀))
  have hD : 0 < D := mul_pos hR hL
  have hX₁ : 2 ≤ X₁ := hX₀.trans (le_max_left ..)
  have hX₁pos : 0 < X₁ := (by norm_num : (0:ℝ) < 2).trans_le hX₁
  let μ₀ := min μseed (min (1/2) (X₁^(-D)))
  have hμ₀ : 0 < μ₀ := lt_min hμseed (lt_min (by norm_num) (Real.rpow_pos_of_pos hX₁pos _))
  refine ⟨μ₀,hμ₀,min_le_left ..,(min_le_right ..).trans (min_le_left ..),?_⟩
  intro μ hμ hμ₁ D' X freq τ
  have hμX : μ ≤ X₁^(-D) := hμ₁.trans ((min_le_right ..).trans (min_le_right ..))
  have hXs : X₁ ≤ X := calc
    X₁ = (X₁^(-D))^(-1/D) := by
      rw [← Real.rpow_mul hX₁pos.le,show -D*(-1/D) = 1 by field_simp [hD.ne'] <;> ring,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hμ hμX (div_nonpos_of_nonpos_of_nonneg (by norm_num) hD.le)
  have hX : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 2).trans (hX₁.trans hXs)
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hFreq : 1 ≤ freq := Real.one_le_rpow hX hL.le
  have hτ : 0 < τ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hXp _)
  have hτInv : τ ≤ 6/X := calc
    _ ≤ 6*X^(-1:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by norm_num)) (by norm_num)
    _ = _ := by rw [Real.rpow_neg_one,div_eq_mul_inv]
  have h6 : 6 ≤ X := ((le_max_left ..).trans (le_max_right ..)).trans hXs
  have hτ' : τ ≤ τ₀ := hτInv.trans ((div_le_iff₀ hXp).2
    (by
      have hh : 6/τ₀ ≤ X := ((le_max_right ..).trans (le_max_right ..)).trans hXs
      exact ((div_le_iff₀ hτ₀).1 hh).trans_eq (mul_comm X τ₀)))
  have hτ₁ : τ ≤ 1 := hτInv.trans ((div_le_iff₀ hXp).2 (by simpa only [one_mul] using h6))
  have hMX : X^(-D') = μ := by
    dsimp only [X,D']
    rw [← Real.rpow_mul hμ.le,show (-1/(R*L))*(-(R*L)) = 1 by
      field_simp [hR.ne',hL.ne'] <;> ring,Real.rpow_one]
  have hFμ : freq = μ^(-1/R) := by
    dsimp only [freq,X,D']
    rw [← Real.rpow_mul hμ.le]
    congr 1
    field_simp [hR.ne',hL.ne'] <;> ring
  have hMF : freq^(-R) = μ := by
    rw [hFμ,← Real.rpow_mul hμ.le,show (-1/R)*(-R) = 1 by
      field_simp [hR.ne'] <;> ring,Real.rpow_one]
  refine ⟨(le_max_left _ _).trans hXs,hFreq,hτ,hτ',hτ₁,hMX,hFμ,hMF,
    (div_le_div_of_nonneg_right hτ₁ hμ.le).trans_eq (one_div _),?_⟩
  intro cost hcost
  have hExp : cost ≤ L*(1/10:ℝ) := by linarith only [hcost]
  exact (Real.rpow_le_rpow_of_exponent_le hX hExp).trans_eq (by
    change X^(L*(1/10:ℝ)) = (X^L)^(1/10:ℝ)
    rw [Real.rpow_mul hXp.le])

end ChaplyginBlowup.Seed

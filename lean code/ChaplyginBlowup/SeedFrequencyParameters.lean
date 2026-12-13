import ChaplyginBlowup.OuterSummationBounds

/-! The finite choices of Section 6.4 and the initial size bound of
Section 7.2. The finite profile cost is evaluated only after the
truncation order has been fixed. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

/-- Choose the manuscript's Mach to frequency ratio, truncation order,
and frequency exponent in the indicated order. -/
theorem exists_seedFrequencyParameters {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η)
    (q₀ : ℕ) (C d : ℝ) (cost : ℕ → ℝ) :
    let R := s+11+s/η
    s+10 < R ∧ s/R < η/(1+η) ∧
      ∃ N : ℕ, (2*C+d+2)*(1+R)+2 < (N:ℝ) ∧
        ∃ L D : ℝ, 0 < L ∧ 10*(cost N+q₀+100) < L ∧
          D = R*L ∧ 1506 < D := by
  intro R
  have h₀ : 0 ≤ s/η := div_nonneg hs hη.le
  have hR : s+10 < R := by dsimp only [R]; linarith only [h₀]
  have hR₀ : 0 < R := by linarith only [hs,hR]
  have hη₀ : 0 < 1+η := by positivity
  have hE : R*η = s*(1+η)+11*η := by
    dsimp only [R]
    rw [add_mul,div_mul_cancel₀ s hη.ne']
    ring
  have hRatio : s/R < η/(1+η) := by
    apply (div_lt_div_iff₀ hR₀ hη₀).2
    rw [mul_comm η R,hE]
    linarith only [hη]
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*C+d+2)*(1+R)+2)
  let M := max 1 (max (10*(cost N+q₀+100)) (1506/R))
  let L := M+1
  have hL : 0 < L := by
    have h := le_max_left (1:ℝ) (max (10*(cost N+q₀+100)) (1506/R))
    change 1 ≤ M at h
    dsimp only [L]
    linarith only [h]
  have hML : M < L := lt_add_of_pos_right _ zero_lt_one
  have hCost : 10*(cost N+q₀+100) ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hLife : 1506/R ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hD : 1506 < R*L := by
    have h := (div_lt_iff₀ hR₀).1 (hLife.trans_lt hML)
    rwa [mul_comm L R] at h
  exact ⟨hR,hRatio,N,hN,L,R*L,hL,hCost.trans_lt hML,rfl,hD⟩

/-- The polynomial cost of the inverse and the weight radius leaves
the prescribed seed correction budget. -/
theorem seed_correction_power_le {freq R C d : ℝ} {N : ℕ} (hFreq : 1 ≤ freq)
    (hN : (2*C+d+2)*(1+R)+2 < (N:ℝ)) :
    freq^(-(N:ℝ)+(2*C+d)*(1+R)) ≤ (freq^(-R))^2*freq⁻¹ := by
  have hFreqPos : 0 < freq := zero_lt_one.trans_le hFreq
  have hPower : -(N:ℝ)+(2*C+d)*(1+R) ≤ -2*R-1 := by nlinarith only [hN]
  calc
    _ ≤ freq^(-2*R-1) := Real.rpow_le_rpow_of_exponent_le hFreq hPower
    _ = _ := by
      have hTwo : (freq^(-R))^(2:ℝ) = (freq^(-R))^(2:ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (freq^(-R)) 2
      rw [show -2*R-1 = (-R)*2+(-1) by ring,Real.rpow_add hFreqPos,
        Real.rpow_mul hFreqPos.le,Real.rpow_neg_one,hTwo]

/-- The actual polynomial profile cost, the two initial oscillatory
terms and the correction fit under the final Mach norm budget. -/
theorem seed_initial_size_le {x freq μ Rω s η R cost : ℝ}
    (hFreq : 1 ≤ freq) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hRω : 1 ≤ Rω)
    (hs : 0 ≤ s) (hη : 0 < η) (hR : 0 < R) (hRatio : s/R ≤ η/(1+η))
    (hRel : freq = μ^(-1/R)) (hCost : x^cost ≤ freq^(1/10:ℝ)) :
    μ+x^cost*(μ*freq^(s-1)+μ^2*freq^(s-2))+μ^2*freq⁻¹/Rω ≤
      6*μ^(1/(1+η)) := by
  have hF : 0 < freq := zero_lt_one.trans_le hFreq
  have hB : 1 ≤ freq^s := Real.one_le_rpow hFreq hs
  have hTerm₁ : x^cost*freq^(s-1) ≤ freq^s := calc
    _ ≤ freq^(1/10:ℝ)*freq^(s-1) := mul_le_mul_of_nonneg_right hCost (Real.rpow_nonneg hF.le _)
    _ = freq^(1/10+(s-1)) := (Real.rpow_add hF _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hFreq (by linarith)
  have hTerm₂ : x^cost*freq^(s-2) ≤ freq^s := calc
    _ ≤ freq^(1/10:ℝ)*freq^(s-2) := mul_le_mul_of_nonneg_right hCost (Real.rpow_nonneg hF.le _)
    _ = freq^(1/10+(s-2)) := (Real.rpow_add hF _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hFreq (by linarith)
  have hμ₂ : μ^2 ≤ μ := by simpa only [pow_two,mul_one] using
    mul_le_mul_of_nonneg_left hμ₁ hμ.le
  have hCorr : μ^2*freq⁻¹/Rω ≤ μ^2 := by
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg μ) (inv_nonneg.mpr hF.le))
      (inv_le_one_of_one_le₀ hRω)).trans
      (mul_le_of_le_one_right (sq_nonneg μ) (inv_le_one_of_one_le₀ hFreq))
  have hSmall : μ*freq^s+μ^2 ≤ 2*μ^(1/(1+η)) := by
    rw [hRel]
    exact seed_frequency_smallness hμ hμ₁ hη hR hRatio
  calc
    _ = μ+μ*(x^cost*freq^(s-1))+μ^2*(x^cost*freq^(s-2))+μ^2*freq⁻¹/Rω := by ring
    _ ≤ μ*freq^s+μ*freq^s+μ*freq^s+μ^2 := by
      exact add_le_add (add_le_add
        (add_le_add (le_mul_of_one_le_right hμ.le hB) (mul_le_mul_of_nonneg_left hTerm₁ hμ.le))
        ((mul_le_mul_of_nonneg_left hTerm₂ (sq_nonneg μ)).trans
          (mul_le_mul_of_nonneg_right hμ₂ (Real.rpow_nonneg hF.le _)))) hCorr
    _ ≤ 3*(μ*freq^s+μ^2) := by linarith only [sq_nonneg μ]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hSmall (by norm_num : (0:ℝ) ≤ 3)
      linarith only [h]

end ChaplyginBlowup.Acoustic

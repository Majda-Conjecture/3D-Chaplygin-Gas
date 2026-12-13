import ChaplyginBlowup.SoundProfileMeanExponentialCost
import ChaplyginBlowup.SoundProfileMeanExponentCost

/-! Combine the actual source with the weighted mean inverse. The
derivative exponent uses the smaller background budget. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12200000 in
theorem closedFiniteMeanStepCosts_le_exp (Cs Cd Ce aWt : ℝ) (bLin dHigh : ℕ)
    (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd) (hCe : 0 ≤ Ce) :
    ∃ C₀ C₁ : ℝ, 1 ≤ C₀ ∧ 1 ≤ C₁ ∧
    ∀ {T Plo A r H Bc Peak U UA : ℝ} {n q : ℕ} (Bphase : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ),
      1 ≤ n → 1 ≤ UA → UA ≤ U → 0 ≤ A → A ≤ UA → 1 ≤ Plo → Real.log Plo ≤ UA →
      0 ≤ T → T ≤ Real.exp U → 1 ≤ r → r ≤ Real.exp U → 0 ≤ H → H ≤ Real.exp U →
      0 ≤ Bc → Bc ≤ Real.exp U → 0 ≤ Peak → Peak ≤ Real.exp U →
      (∀ j ≤ q-1, 0 ≤ Bphase j) → (∀ j ≤ q-1, Bphase j ≤ Real.exp U) →
      (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
      (∀ i ∈ Icc 1 n, ∀ j ≤ q-1, Hm i j ≤ Real.exp U ∧ Hu i j ≤ Real.exp U) →
      let F := closedMeanSourceUniformWordCap n (q-1) Peak Bphase Hm Hu
      let M := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc F aWt bLin dHigh q
      let V := (50+3*((q-1:ℕ):ℝ)+2*(n:ℝ))*U
      M.1 ≤ Real.exp (C₀*((q:ℝ)+1)^2*V) ∧ 1+M.2 ≤ C₁*UA := by
  obtain ⟨C₀,hC₀,pay⟩ := closedProfileMeanArrayBudget_le Cs Cd Ce aWt bLin dHigh hCs hCd hCe
  let d : ℝ := (bLin+2:ℕ)
  let C₁ := 149+(dHigh:ℝ)*((d+1)^2+(d+1)^5)
  have hC₁ : 1 ≤ C₁ := by
    dsimp only [C₁,d]
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) dHigh)
      (show 0 ≤ (((bLin+2:ℕ):ℝ)+1)^2+(((bLin+2:ℕ):ℝ)+1)^5 by positivity)
    linarith only [h]
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro T Plo A r H Bc Peak U UA n q Bphase Hm Hu hn hUA hAUp hA ha hPlo hLog hT hTU hr hrU hH hHU hBc hBcU
    hPeak hPeakU hPhase₀ hPhase hCoeff hProfiles F M V
  have hU := hUA.trans hAUp
  have hU₀ := zero_le_one.trans hU
  have hUV : U ≤ V := by
    exact le_mul_of_one_le_left hU₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (q-1),Nat.cast_nonneg (α := ℝ) n])
  have hLift := Real.exp_le_exp.mpr hUV
  have hF : F ≤ Real.exp V := closedMeanSourceUniformWordCap_le_exp hn hU hPeak hPeakU
    (fun j hj => ⟨hPhase₀ j hj,hPhase j hj⟩) (fun i hi j hj =>
      ⟨⟨(hCoeff i j).1,(hProfiles i hi j hj).1⟩,⟨(hCoeff i j).2,(hProfiles i hi j hj).2⟩⟩)
  have hF₀ : 0 ≤ F := by
    let C (i j : ℕ) := (if i=n then 0 else Hm i j)+Peak*Hu i j
    let φ (a : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(a*Bphase l)*C i (j-l)
    let fast (a : ℝ) (i l k : ℕ) := ∑ j ∈ range (k+1), 3*φ a i j*C l (k-j)
    have hC (i j : ℕ) : 0 ≤ C i j := by
      dsimp only [C]
      apply add_nonneg _ (mul_nonneg hPeak (hCoeff i j).2)
      split
      · exact le_rfl
      · exact (hCoeff i j).1
    have hφ (a : ℝ) (ha : 0 ≤ a) (i j : ℕ) (hj : j ≤ q-1) : 0 ≤ φ a i j := sum_nonneg (fun l hl =>
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha (hPhase₀ l ((Nat.le_of_lt_succ (mem_range.mp hl)).trans hj))))
        (hC i (j-l)))
    have hFast (a : ℝ) (ha : 0 ≤ a) (i l k : ℕ) (hk : k ≤ q-1) : 0 ≤ fast a i l k := sum_nonneg (fun j hj =>
      mul_nonneg (mul_nonneg (by norm_num) (hφ a ha i j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk)))
        (hC l (k-j)))
    change 0 ≤ ∑ k ∈ range (q-1+1),
      ((∑ ij ∈ profileLevelPairs 1 (n-1) n, 18*∑ j ∈ range (k+1), C ij.1 j*C ij.2 (k-j))+
        (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), fast 2 ij.1 ij.2 k)+fast 1 n 1 k)
    exact sum_nonneg fun k hk =>
      let hk' := Nat.le_of_lt_succ (mem_range.mp hk)
      add_nonneg (add_nonneg (sum_nonneg fun ij _ =>
        mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg (hC ij.1 j) (hC ij.2 (k-j))))
        (sum_nonneg fun ij _ => hFast 2 zero_le_two ij.1 ij.2 k hk')) (hFast 1 zero_le_one n 1 k hk')
  exact ⟨(pay q (hU.trans hUV) hT (hTU.trans hLift) hPlo (hLog.trans (hAUp.trans hUV)) hA
    (ha.trans (hAUp.trans hUV)) hr (hrU.trans hLift) hH (hHU.trans hLift) hBc (hBcU.trans hLift) hF₀ hF).1,
    closedProfileMeanArrayBudget_exponent_le hUA ha hLog⟩

end ChaplyginBlowup.Acoustic

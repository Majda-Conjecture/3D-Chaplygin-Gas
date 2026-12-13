import ChaplyginBlowup.SoundProfileFiniteLongitudinalStepExponentialCost

/-! The longitudinal source uses the new actual mean and transverse
size together with the original incoming longitudinal time slot. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13400000 in
theorem closedFiniteLongitudinalAfterTransverseCosts_le_exp :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {Cs AM AK r rK H d DM DK Peak U UA : ℝ} {m₀ : Space} (N n q : ℕ)
      (Cz Hb Hc : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ),
      1 ≤ U → 0 ≤ Cs → 0 ≤ AM → 0 ≤ AK → 1+AM ≤ UA → 1+AK ≤ UA → UA ≤ U →
      0 ≤ H → 0 < d → m₀ ≠ 0 → 1 ≤ r → 1 ≤ rK → r ≤ Real.exp U → rK ≤ Real.exp U →
      1+H ≤ Real.exp U → d⁻¹ ≤ Real.exp U → ‖m₀‖⁻¹ ≤ Real.exp U →
      0 ≤ DM → DM ≤ Real.exp U → 0 ≤ DK → DK ≤ Real.exp U → 0 ≤ Peak → Peak ≤ Real.exp U →
      (∀ j ≤ q, (0 ≤ Cz j ∧ Cz j ≤ Real.exp U) ∧ (0 ≤ Hb j ∧ Hb j ≤ Real.exp U) ∧
        (0 ≤ Hc j ∧ Hc j ≤ Real.exp U)) →
      (∀ i ≤ n, ∀ j ≤ q+1, (0 ≤ Hm i j ∧ Hm i j ≤ Real.exp U) ∧ (0 ≤ Hu i j ∧ Hu i j ≤ Real.exp U)) →
      let Hm₁ := Function.update Hm n (fun _ => DM)
      let CV (i j : ℕ) := Hm₁ i j+Peak*Hu i j
      let Q := (N:ℝ)+1
      let θ := (2*Q)⁻¹
      let F := closedAcousticInputUniformWordCap n q Cz Hb CV Hm₁ Hu (Hu n) (fun _ => DK)
      let A := max AM AK
      let rUp := max (2*r) rK
      let P := closedLongitudinalStepArrayBudget Cs A rUp θ H d (∑ j ∈ range (q+1), Hc j)
        (∑ j ∈ range (q+1), Hb j) F F m₀
      let V := (240+2*(n:ℝ)+3*((q:ℝ)+1))*(3*U)
      P.1 ≤ Real.exp ((C₀+14+Cs*(2:ℝ)^32*Q^15)*V) ∧ P.2 ≤ Real.exp ((C₀+9)*V) ∧
        1+(A+θ*(1+A)) ≤ 2*UA := by
  obtain ⟨C₀,hC₀,pay⟩ := closedFiniteLongitudinalStepCosts_le_exp
  refine ⟨C₀,hC₀,?_⟩
  intro Cs AM AK r rK H d DM DK Peak U UA m₀ N n q Cz Hb Hc Hm Hu hU hCs hAM hAK hAMU hAKU hUA
    hH hd hm hr hrK hrU hrKU hHU hdU hmU hDM hDMU hDK hDKU hPeak hPeakU hCoeff hProfiles
    Hm₁ CV Q θ F A rUp P V
  have hU₀ := zero_le_one.trans hU
  have hU₂ : U ≤ 2*U := by linarith only [hU₀]
  have hU₃ : U ≤ 3*U := by linarith only [hU₀]
  have hExp := Real.exp_le_exp.mpr hU₃
  have hTwo : 2 ≤ Real.exp U := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have hM (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ q+1) : 0 ≤ Hm₁ i j ∧ Hm₁ i j ≤ Real.exp U := by
    by_cases hEq : i=n
    · subst i
      simpa only [Hm₁,Function.update_self] using And.intro hDM hDMU
    · simpa only [Hm₁,Function.update_of_ne hEq] using (hProfiles i hi j hj).1
  have hCV (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ q+1) : 0 ≤ CV i j ∧ CV i j ≤ Real.exp (3*U) := by
    obtain ⟨hM₀,hM'⟩ := hM i hi j hj
    obtain ⟨hH₀,hH'⟩ := (hProfiles i hi j hj).2
    have hOsc : Peak*Hu i j ≤ Real.exp (2*U) := by
      rw [two_mul,Real.exp_add]
      exact mul_le_mul hPeakU hH' hH₀ (Real.exp_nonneg _)
    refine ⟨add_nonneg hM₀ (mul_nonneg hPeak hH₀),?_⟩
    calc
      _ ≤ Real.exp (2*U)+Real.exp (2*U) := add_le_add (hM'.trans (Real.exp_le_exp.mpr hU₂)) hOsc
      _ = Real.exp (2*U)*2 := by ring
      _ ≤ Real.exp (2*U)*Real.exp U := mul_le_mul_of_nonneg_left hTwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hr₂ : 2*r ≤ Real.exp (2*U) := by
    rw [two_mul U,Real.exp_add U U]
    exact mul_le_mul hTwo hrU (zero_le_one.trans hr) (Real.exp_nonneg _)
  have hRU : rUp ≤ Real.exp (3*U) := max_le
    (hr₂.trans (Real.exp_le_exp.mpr (by linarith only [hU₀]))) (hrKU.trans hExp)
  have hRange : 1+A ≤ UA := by rw [show A = max AM AK from rfl,add_max]; exact max_le hAMU hAKU
  have hData (j : ℕ) (hj : j ≤ q) := hCoeff j hj
  exact pay N n q Cz Hb Hc (Hu n) (fun _ => DK) CV Hm₁ Hu (hU.trans hU₃) hCs (hAM.trans (le_max_left _ _))
    hRange (hUA.trans hU₃) hH hd hm (zero_le_one.trans (hrK.trans (le_max_right _ _))) hRU
    (hHU.trans hExp) (hdU.trans hExp) (hmU.trans hExp)
    (fun j hj => let h := hData j hj; ⟨⟨h.1.1,h.1.2.trans hExp⟩,⟨h.2.1.1,h.2.1.2.trans hExp⟩,
      ⟨hDK,hDKU.trans hExp⟩,⟨h.2.2.1,h.2.2.2.trans hExp⟩⟩)
    (fun j hj => let h := (hProfiles n le_rfl j hj).2; ⟨h.1,h.2.trans hExp⟩)
    (fun i hi j hj => by
      have hi' := (mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
      have hj' := hj.trans (Nat.le_succ _)
      obtain ⟨hm₀,hmU'⟩ := hM i hi' j hj'
      obtain ⟨hu₀,huU'⟩ := (hProfiles i hi' j hj').2
      exact ⟨hCV i hi' j hj',⟨hm₀,hmU'.trans hExp⟩,⟨hu₀,huU'.trans hExp⟩⟩)

end ChaplyginBlowup.Acoustic

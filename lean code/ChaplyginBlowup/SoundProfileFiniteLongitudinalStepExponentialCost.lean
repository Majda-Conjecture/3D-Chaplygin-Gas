import ChaplyginBlowup.SoundProfileAcousticSourceExponentialCost
import ChaplyginBlowup.SoundProfileLongitudinalExponentialCost

/-! Pay the exact longitudinal source and symbol at a general step. The
source uses the retained local time grade and the inverse uses the same
global derivative shift as all the other stages. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12000000 in
theorem closedFiniteLongitudinalStepCosts_le_exp :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {Cs A r H d U UA : ℝ} {m₀ : Space} (N n q : ℕ) (Cz B Hc Hp Hκ : ℕ → ℝ) (C D Hprev : ℕ → ℕ → ℝ),
      1 ≤ U → 0 ≤ Cs → 0 ≤ A → 1+A ≤ UA → UA ≤ U → 0 ≤ H → 0 < d → m₀ ≠ 0 →
      0 ≤ r → r ≤ Real.exp U → 1+H ≤ Real.exp U → d⁻¹ ≤ Real.exp U → ‖m₀‖⁻¹ ≤ Real.exp U →
      (∀ j ≤ q, (0 ≤ Cz j ∧ Cz j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U) ∧
        (0 ≤ Hκ j ∧ Hκ j ≤ Real.exp U) ∧ (0 ≤ Hc j ∧ Hc j ≤ Real.exp U)) →
      (∀ j ≤ q+1, 0 ≤ Hp j ∧ Hp j ≤ Real.exp U) →
      (∀ i ∈ Icc 1 (n-1), ∀ j ≤ q,
        (0 ≤ C i j ∧ C i j ≤ Real.exp U) ∧ (0 ≤ D i j ∧ D i j ≤ Real.exp U) ∧
          (0 ≤ Hprev i j ∧ Hprev i j ≤ Real.exp U)) →
      let Q := (N:ℝ)+1
      let θ := (2*Q)⁻¹
      let F := closedAcousticInputUniformWordCap n q Cz B C D Hprev Hp Hκ
      let V := (240+2*(n:ℝ)+3*((q:ℝ)+1))*U
      let P := closedLongitudinalStepArrayBudget Cs A r θ H d (∑ j ∈ range (q+1), Hc j)
        (∑ j ∈ range (q+1), B j) F F m₀
      P.1 ≤ Real.exp ((C₀+14+Cs*(2:ℝ)^32*Q^15)*V) ∧
        P.2 ≤ Real.exp ((C₀+9)*V) ∧ 1+(A+θ*(1+A)) ≤ 2*UA := by
  obtain ⟨C₀,hC₀,pay⟩ := closedLongitudinalStepArrayBudget_le_exp
  refine ⟨C₀,hC₀,?_⟩
  intro Cs A r H d U UA m₀ N n q Cz B Hc Hp Hκ C D Hprev hU hCs hA hAUA hUA hH hd hm hr hrU hHU hdU hmU
    hCoeff hP hPrev Q θ F V P
  have hU₀ := zero_le_one.trans hU
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hV : U ≤ V := by
    dsimp only [V]
    have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hq₀ : (0:ℝ) ≤ q := Nat.cast_nonneg q
    exact le_mul_of_one_le_left hU₀ (by linarith only [hn₀,hq₀])
  have hLift := Real.exp_le_exp.mpr hV
  have hF := closedAcousticInputUniformWordCap_le_exp (n := n) (q := q) hU
    (fun j hj => ⟨(hCoeff j hj).1,(hCoeff j hj).2.1,(hCoeff j hj).2.2.1⟩) hP hPrev
  have hF₀ : 0 ≤ F := by
    unfold F closedAcousticInputUniformWordCap
    exact sum_nonneg fun _ _ => le_max_left _ _
  have hSum (G : ℕ → ℝ) (hG : ∀ j ≤ q, 0 ≤ G j ∧ G j ≤ Real.exp U) :
      0 ≤ (∑ j ∈ range (q+1), G j) ∧ (∑ j ∈ range (q+1), G j) ≤ Real.exp V := by
    refine ⟨sum_nonneg (fun j hj => (hG j (Nat.le_of_lt_succ (mem_range.mp hj))).1),?_⟩
    refine (sum_range_le_exp_of_le_exp (q+1) (fun j hj => (hG j (Nat.le_of_lt_succ hj)).2)).trans ?_
    apply Real.exp_le_exp.mpr
    have hq₀ : (0:ℝ) ≤ q := Nat.cast_nonneg q
    have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hqU := mul_le_mul_of_nonneg_left hU (show 0 ≤ 240+2*(n:ℝ)+3*((q:ℝ)+1) by positivity)
    dsimp only [V]
    push_cast
    nlinarith only [hU,hU₀,hq₀,hn₀,hqU,mul_nonneg hq₀ hU₀,mul_nonneg hn₀ hU₀,
      mul_le_mul_of_nonneg_left hU hq₀]
  obtain ⟨hC₀',hCap⟩ := hSum Hc (fun j hj => (hCoeff j hj).2.2.2)
  obtain ⟨hB₀',hNormal⟩ := hSum B (fun j hj => (hCoeff j hj).2.1)
  have hAU : A ≤ V := (le_add_of_nonneg_left zero_le_one).trans (hAUA.trans (hUA.trans hV))
  obtain ⟨hD,hR⟩ := pay N (hU.trans hV) hCs hAU hH hd hm hr hC₀' hB₀' hF₀ hF₀
    (hrU.trans hLift) (hHU.trans hLift) (hdU.trans hLift) (hmU.trans hLift) hCap hNormal hF hF
  refine ⟨hD,hR,?_⟩
  have hθ : θ ≤ 1 := (inv_le_one₀ (mul_pos zero_lt_two (zero_lt_one.trans_le hQ))).2 (by linarith only [hQ])
  have hθ₀ : 0 ≤ θ := inv_nonneg.mpr (by positivity)
  calc
    _ = (1+A)*(1+θ) := by ring
    _ ≤ UA*2 := mul_le_mul hAUA (by linarith only [hθ]) (by positivity) ((by positivity : 0 ≤ 1+A).trans hAUA)
    _ = _ := mul_comm _ _

end ChaplyginBlowup.Acoustic

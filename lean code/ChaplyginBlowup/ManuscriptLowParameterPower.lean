import ChaplyginBlowup.ManuscriptFixedBackgroundBudget
import ChaplyginBlowup.MassWeightedEstimate

/-! Algebraic consequences of the manuscript low-order parameter and the
feedback integral. The exponent is chosen before the slab and the source. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Acoustic
open Helmholtz

theorem exists_manuscript_scalar_parameter_power (u q : ℕ) (D d C Cinv κ₀ : ℝ)
    (hCinv : 0 < Cinv) (hκ₀ : 0 < κ₀) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {P T κ Rγ Kv Kγ : ℝ}, 2 ≤ P → 0 < T → κ₀ ≤ κ →
      1+T+T⁻¹ ≤ P^u → Kv ≤ P^q → Kγ ≤ P^q → Rγ ≤ 2*Real.log (Real.pi*Cinv) →
      let Q := P^k
      P^u ≤ Q ∧ P^q ≤ Q ∧ 1+T+T⁻¹ ≤ Q ∧ D ≤ Q ∧ d⁻¹ ≤ Q ∧ κ⁻¹ ≤ Q ∧ Real.exp Rγ ≤ Q ∧
      Kv ≤ Q ∧ Kv+Kγ/2 ≤ Q ∧ C ≤ Q ∧ massEstimateConstant ≤ Q ∧ 2*Kv+Kγ ≤ Q ∧ 2*Kv ≤ Q ∧
      Kγ ≤ Q ∧ (T/Real.pi)*Real.exp (Rγ/2) ≤ Q := by
  classical
  let fixed : Finset ℝ := {D,d⁻¹,κ₀⁻¹,C,massEstimateConstant,Cinv,Real.exp (2*Real.log (Real.pi*Cinv))}
  let B := fixed.sup' (by simp [fixed]) id
  have bound (x : ℝ) (hx : x ∈ fixed) : x ≤ B := Finset.le_sup' id hx
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
  let k := u+q+j+2
  refine ⟨k,by dsimp only [k]; omega,?_⟩
  intro P T κ Rγ Kv Kγ hP hT hκ hTime hv hg hR Q
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hB := hj.le.trans (pow_le_pow_left₀ zero_le_two hP j)
  have hp (a : ℕ) (ha : a ≤ k) : P^a ≤ Q := pow_le_pow_right₀ hP₁ ha
  have huP := hp u (by dsimp only [k]; omega)
  have hqP := hp q (by dsimp only [k]; omega)
  have hjP := hp j (by dsimp only [k]; omega)
  have hbQ := hB.trans hjP
  have hD := bound D (by simp [fixed])
  have hd := bound d⁻¹ (by simp [fixed])
  have hi := bound κ₀⁻¹ (by simp [fixed])
  have hc := bound C (by simp [fixed])
  have hm := bound massEstimateConstant (by simp [fixed])
  have hci := bound Cinv (by simp [fixed])
  have he := bound (Real.exp (2*Real.log (Real.pi*Cinv))) (by simp [fixed])
  have h4 : 4*P^q ≤ Q := calc
    _ ≤ P^2*P^q := mul_le_mul_of_nonneg_right (by nlinarith only [hP,sq_nonneg (P-2)]) (pow_nonneg hP₀ _)
    _ = P^(2+q) := (pow_add P 2 q).symm
    _ ≤ _ := hp _ (by dsimp only [k]; omega)
  have hq₀ := pow_nonneg hP₀ q
  have hT' : T ≤ P^u := by linarith only [hTime,inv_nonneg.mpr hT.le]
  have hHalf : Real.exp (Rγ/2) ≤ Real.pi*Cinv := by
    rw [← Real.exp_log (mul_pos Real.pi_pos hCinv)]
    exact Real.exp_le_exp.mpr (by linarith only [hR])
  refine ⟨huP,hqP,hTime.trans huP,hD.trans hbQ,hd.trans hbQ,
    ((inv_le_inv₀ (hκ₀.trans_le hκ) hκ₀).mpr hκ).trans (hi.trans hbQ),
    (Real.exp_le_exp.mpr hR).trans (he.trans hbQ),hv.trans hqP,?_,hc.trans hbQ,hm.trans hbQ,?_,?_,hg.trans hqP,?_⟩
  · linarith only [hv,hg,h4,hq₀]
  · linarith only [hv,hg,h4,hq₀]
  · linarith only [hv,h4,hq₀]
  · calc
      _ ≤ (T/Real.pi)*(Real.pi*Cinv) := mul_le_mul_of_nonneg_left hHalf (div_nonneg hT.le Real.pi_pos.le)
      _ = T*Cinv := by field_simp [Real.pi_ne_zero]
      _ ≤ P^u*P^j := mul_le_mul hT' (hci.trans hB) hCinv.le (pow_nonneg hP₀ _)
      _ = P^(u+j) := (pow_add P u j).symm
      _ ≤ _ := hp _ (by dsimp only [k]; omega)

end ChaplyginBlowup.Acoustic

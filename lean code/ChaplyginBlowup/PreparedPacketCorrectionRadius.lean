import ChaplyginBlowup.ConjugatingWeightRadius
import ChaplyginBlowup.LagrangianChangeOfVariables

/-! Choose the weight radius from fixed low-order caps. The quarter
margins are retained for perturbing the approximate packet. -/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 6000000 in
theorem exists_preparedPacketCorrectionRadius_with_existing_radii {P T I L C V A κ Rprev Rmean a : ℝ}
    (d : ℕ) (hP : 2 ≤ P) (hT : 0 ≤ T) (hI : 0 ≤ I) (_hL : 0 ≤ L)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hA : 0 ≤ A) (hκ : 0 < κ) (ha : |a| ≤ (3:ℝ)/2)
    (hTcap : T ≤ P^d) (hIcap : I ≤ P^d) (hLcap : L ≤ P^d) (hCcap : C ≤ P^d)
    (hVcap : V ≤ P^d) (hAcap : A ≤ P^d) (hκcap : κ⁻¹ ≤ P^d)
    (hPrev : Rprev ≤ P^(7*d+3)) (hMean : Rmean ≤ P^(7*d+3)) :
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P^(7*d+3) ∧
      L*I*Real.sqrt T/R ≤ 1/4 ∧
      C*T*(|a| * V/(2*R))+C^2*T^2*((|a| * V/(2*R))*A) ≤ κ/4 := by
  let M := P^d
  let J := L*I*Real.sqrt T
  let D := (C*T+C^2*T^2*A)*(|a| * V)/2
  let R := max (max (max Rprev Rmean) (max T 1)) (max (4*J) (4*D/κ))
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hM : 1 ≤ M := one_le_pow₀ hP₁
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hMpow (n : ℕ) (hn : 1 ≤ n) : M ≤ M^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hM hn
  have hSqrt : Real.sqrt T ≤ M := by
    apply (Real.sqrt_le_left hM₀).mpr
    exact hTcap.trans (hMpow 2 (by decide))
  have hJ : J ≤ M^3 := by
    calc
      J ≤ M*M*M :=
        mul_le_mul (mul_le_mul hLcap hIcap hI hM₀) hSqrt (Real.sqrt_nonneg _) (by positivity)
      _ = M^3 := by ring
  have hCT : C*T ≤ M^2 := by
    simpa only [pow_two] using mul_le_mul hCcap hTcap hT hM₀
  have hHigh : C^2*T^2*A ≤ M^5 := by
    calc
      _ ≤ M^2*M^2*M := by gcongr
      _ = _ := by ring
  have hSum : C*T+C^2*T^2*A ≤ 2*M^5 := by
    linarith only [hCT,hHigh,pow_le_pow_right₀ hM (show 2 ≤ (5:ℕ) by decide)]
  have hAmp : |a| * V ≤ 2*M :=
    mul_le_mul (ha.trans (by norm_num)) hVcap hV zero_le_two
  have hD : D ≤ 2*M^6 := by
    change (C*T+C^2*T^2*A)*(|a| * V)/2 ≤ 2*M^6
    calc
      _ ≤ (2*M^5)*(2*M)/2 := by gcongr
      _ = _ := by ring
  have hCapD : 4*D/κ ≤ 8*M^7 := by
    calc
      _ = 4*D*κ⁻¹ := div_eq_mul_inv _ _
      _ ≤ (4*(2*M^6))*M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hκcap (inv_nonneg.mpr hκ.le) (by positivity)
      _ = _ := by ring
  have hCapJ : 4*J ≤ 8*M^7 := by
    have h : M^3 ≤ M^7 := pow_le_pow_right₀ hM (by decide)
    linarith only [hJ,h,pow_nonneg hM₀ 7]
  have hCapM : M ≤ 8*M^7 := by
    linarith only [hMpow 7 (by decide),pow_nonneg hM₀ 7]
  have hTPow : 8*M^7 ≤ P^(7*d+3) := by
    have hCube : (8:ℝ) ≤ P^3 := by
      have h := pow_le_pow_left₀ zero_le_two hP 3
      norm_num at h
      exact h
    have hd' : 7*d+3 = 3+d*7 := by omega
    rw [hd',pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right hCube (pow_nonneg hM₀ _)
  have hBound : R ≤ P^(7*d+3) := by
    dsimp only [R]
    exact max_le (max_le (max_le hPrev hMean)
      (max_le ((hTcap.trans hCapM).trans hTPow) ((hM.trans hCapM).trans hTPow)))
      (max_le (hCapJ.trans hTPow) (hCapD.trans hTPow))
  have hLower : max (max Rprev Rmean) (max T 1) ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le ((le_max_right T 1).trans ((le_max_right _ _).trans hLower))
  refine ⟨R,hLower,hBound,?_ ,?_⟩
  · have hJR : 4*J ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ hR).mpr (by linarith only [hJR])
  · have hDR : 4*D/κ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hProd := (div_le_iff₀ hκ).mp hDR
    calc
      _ = D/R := by dsimp only [D]; ring
      _ ≤ κ/4 := (div_le_iff₀ hR).mpr (by linarith only [hProd])

theorem exists_preparedPacketCorrectionRadius {P T I L C V A κ Rprev Rmean a : ℝ}
    (d : ℕ) (hP : 2 ≤ P) (hT : 0 ≤ T) (hI : 0 ≤ I) (_hL : 0 ≤ L)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hA : 0 ≤ A) (hκ : 0 < κ) (ha : |a| ≤ (3:ℝ)/2)
    (hTcap : T ≤ P^d) (hIcap : I ≤ P^d) (hLcap : L ≤ P^d) (hCcap : C ≤ P^d)
    (hVcap : V ≤ P^d) (hAcap : A ≤ P^d) (hκcap : κ⁻¹ ≤ P^d)
    (hPrev : Rprev ≤ P^d) (hMean : Rmean ≤ P^d) :
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P^(7*d+3) ∧
      L*I*Real.sqrt T/R ≤ 1/4 ∧
      C*T*(|a| * V/(2*R))+C^2*T^2*((|a| * V/(2*R))*A) ≤ κ/4 := by
  have hPow : P^d ≤ P^(7*d+3) := pow_le_pow_right₀ (one_le_two.trans hP) (by omega)
  exact exists_preparedPacketCorrectionRadius_with_existing_radii d hP hT hI _hL hC hV hA hκ ha
    hTcap hIcap hLcap hCcap hVcap hAcap hκcap (hPrev.trans hPow) (hMean.trans hPow)

private theorem lpNorm_top_le_ae_cap {E : Type*} [NormedAddCommGroup E]
    {μ : Measure SpaceTime} {f : SpaceTime → E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) : lpNorm f ⊤ μ ≤ M := by
  classical
  by_cases hm : AEStronglyMeasurable f μ
  · simpa only [lpNorm,if_pos hm,eLpNorm_exponent_top,ENNReal.toReal_ofReal hM] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)
  · simpa only [lpNorm,if_neg hm] using hM

theorem preparedPacketCorrectionRadius_drift_bound {T C V A κ a R : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hR : 0 < R) (hV : 0 ≤ V) (hA : 0 ≤ A)
    (v : SpaceTime → Space) (hv : ∀ᵐ y ∂slabVolume T, ‖v y‖ ≤ V)
    (hAv : ∀ᵐ y ∂slabVolume T, ‖velocityJacobian v y‖ ≤ A)
    (hCap : C*T*(|a| * V/(2*R))+C^2*T^2*((|a| * V/(2*R))*A) ≤ κ/4) :
    let β (y : SpaceTime) := ⟪v y,conjugatingLogGradient a R y.2⟫
    C*T*lpNorm β ⊤ (slabVolume T)+
      C^2*T^2*lpNorm (fun y => β y • velocityJacobian v y) ⊤ (slabVolume T) ≤ κ/4 := by
  intro β
  let U := |a| * V/(2*R)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hβ : ∀ᵐ y ∂slabVolume T, ‖β y‖ ≤ U := by
    filter_upwards [hv] with y hvy
    have hg := (conjugatingWeight_log_gradient_bounds a hR y.2).1
    change ‖⟪v y,conjugatingLogGradient a R y.2⟫‖ ≤ U
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hvy hg (norm_nonneg _) hV).trans_eq (by dsimp only [U]; ring))
  have hβv : ∀ᵐ y ∂slabVolume T, ‖β y • velocityJacobian v y‖ ≤ U*A := by
    filter_upwards [hβ,hAv] with y hb hy
    rw [norm_smul]
    exact mul_le_mul hb hy (norm_nonneg _) hU
  have hb := lpNorm_top_le_ae_cap hU hβ
  have hbb := lpNorm_top_le_ae_cap (mul_nonneg hU hA) hβv
  exact (add_le_add (mul_le_mul_of_nonneg_left hb (mul_nonneg hC hT))
    (mul_le_mul_of_nonneg_left hbb (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).trans hCap

end ChaplyginBlowup.Acoustic

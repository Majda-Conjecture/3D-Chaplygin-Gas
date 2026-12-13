import ChaplyginBlowup.ManuscriptNewtonEnergyConstantBound
import ChaplyginBlowup.PreparedPacketCorrectionRadius
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! Choose the spatial radius of the old layer's mean inverse before
choosing any source, profile coefficients, or frequency. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz

theorem exactClosedBackground_massCaps_zero {T : ℝ} (hT : 0 ≤ T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hγ : EqOn (relativeMassResidual (fun z => (c z)⁻¹) v) 0 (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) = 0 ∧
      ManuscriptNewtonTrialLowGeometry.massIntegral T c v = 0 := by
  let γ := relativeMassResidual (fun z => (c z)⁻¹) v
  have hγae : γ =ᵐ[slabVolume T] 0 := ae_slab_of_forall_interior fun z hz =>
    hγ ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hMeas : AEStronglyMeasurable γ (slabVolume T) := aestronglyMeasurable_zero.congr hγae.symm
  refine ⟨?_,?_⟩
  · change lpNorm γ ⊤ (slabVolume T) = 0
    rw [← toReal_eLpNorm hMeas,eLpNorm_congr_ae hγae,eLpNorm_zero]
    rfl
  · unfold ManuscriptNewtonTrialLowGeometry.massIntegral
    rw [intervalIntegral.integral_of_le hT]
    calc
      _ = ∫ _t in Ioc (0:ℝ) T, (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        change lpNorm (fun x : Space => γ (t,x)) ⊤ volume = 0
        have h : (fun x : Space => γ (t,x)) = 0 := funext fun x => hγ ⟨Ioc_subset_Icc_self ht,mem_univ x⟩
        rw [h,lpNorm_zero]
      _ = _ := by simp

set_option maxHeartbeats 11500000 in
theorem exactClosedBackground_meanInverseCaps_of_largeRadius {P T d D C Cinv κ a R : ℝ}
    (hP : 2 ≤ P) (hT : 0 ≤ T) (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hCinv : 0 ≤ Cinv) (hκ : 0 < κ) (ha : |a| ≤ (3:ℝ)/2)
    (hTP : T ≤ P) (hdP : d⁻¹ ≤ P) (hDP : D ≤ P) (hCP : C ≤ P)
    (hInvP : Cinv ≤ P) (hκP : κ⁻¹ ≤ P) (hmP : massEstimateConstant ≤ P) (hR : P^45 ≤ R)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hγ : EqOn (relativeMassResidual (fun z => (c z)⁻¹) v) 0 (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hv : ∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ P) (hJ : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ P) :
    let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
    let I₀ := ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
    1 ≤ R ∧ T ≤ R ∧ I₀*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/2 ∧
      Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*
        lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  intro cap I₀ β
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hPow {m n : ℕ} (h : m ≤ n) : P^m ≤ P^n := pow_le_pow_right₀ hP₁ h
  have hRP : P ≤ R := (by simpa only [pow_one] using hPow (show 1 ≤ 45 by decide) : P ≤ P^45).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le (hP₁.trans hRP)
  obtain ⟨hΓ,hMass⟩ := exactClosedBackground_massCaps_zero hT hγ
  have hJcap : lpNorm (velocityJacobian v) ⊤ (slabVolume T) ≤ P := by
    by_cases hm : AEStronglyMeasurable (velocityJacobian v) (slabVolume T)
    · rw [← toReal_eLpNorm hm,eLpNorm_exponent_top]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hJ)).trans_eq
        (ENNReal.toReal_ofReal hP₀)
    · simpa only [lpNorm_of_not_aestronglyMeasurable hm] using hP₀
  have hI : I₀ ≤ P^39 := ManuscriptNewtonTrialLowGeometry.energyConstant_le_pow
    hP hT hd hD hC hκ c v hTP hdP hDP hCP hκP hmP hJcap
    (by rw [hΓ]; exact hP₀) (by rw [hMass,Real.exp_zero]; exact hP₁)
  have hvP : (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal ≤ P := by
    rw [← slabVolume_eq_prod,eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hv)).trans_eq
      (ENNReal.toReal_ofReal hP₀)
  have hP₃ : P ≤ P^3 := by simpa only [pow_one] using hPow (show 1 ≤ 3 by decide)
  have hcap : cap ≤ P^4 := by
    calc
      cap ≤ P^3+P^3 := add_le_add (hvP.trans hP₃) (max_le (pow_le_pow_left₀ hD hDP _) (hdP.trans hP₃))
      _ = P^3*2 := by ring
      _ ≤ P^3*P := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := (pow_succ P 3).symm
  have hcap₀ : 0 ≤ cap := add_nonneg ENNReal.toReal_nonneg (le_trans (by positivity) (le_max_left _ _))
  have hHalf : |a|/2 ≤ 1 := by linarith only [ha]
  have hSqrt : Real.sqrt T ≤ P := (Real.sqrt_le_sqrt (hTP.trans
    (by simpa only [pow_one] using hPow (show 1 ≤ 2 by decide)))).trans_eq (Real.sqrt_sq hP₀)
  refine ⟨hP₁.trans hRP,hTP.trans hRP,?_,?_⟩
  · have hProd : I₀*(cap*|a|/2*Real.sqrt T) ≤ P^44 := by
      have hTerm : cap*|a|/2*Real.sqrt T ≤ P^5 := by
        rw [show cap*|a|/2 = cap*(|a|/2) by ring,pow_succ]
        exact mul_le_mul ((mul_le_of_le_one_right hcap₀ hHalf).trans hcap) hSqrt (Real.sqrt_nonneg _) (by positivity)
      exact (mul_le_mul hI hTerm (by positivity) (by positivity)).trans_eq (by rw [← pow_add])
    have hR2 : 2*P^44 ≤ R := by
      calc
        _ ≤ P*P^44 := mul_le_mul_of_nonneg_right hP (by positivity)
        _ = P^45 := by ring
        _ ≤ _ := hR
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hR₀).mpr (hProd.trans (by linarith only [hR2]))
  · apply preparedPacketCorrectionRadius_drift_bound hT hCinv hR₀ hP₀ hP₀ v hv hJ
    let B := (Cinv*T+Cinv^2*T^2*P)*(|a| * P/2)
    have hEq : Cinv*T*(|a| * P/(2*R))+Cinv^2*T^2*((|a| * P/(2*R))*P) = B/R := by
      dsimp only [B]
      ring
    rw [hEq]
    have hB : B ≤ 2*P^6 := by
      have hOne : Cinv*T ≤ P^5 := (show Cinv*T ≤ P^2 from by
        simpa only [pow_two] using mul_le_mul hInvP hTP hT hP₀).trans (hPow (by decide))
      have hTwo : Cinv^2*T^2*P ≤ P^5 := by
        calc
          _ ≤ P^2*P^2*P := by gcongr
          _ = _ := by ring
      have hAmp : |a| * P/2 ≤ P := by
        rw [show |a| * P/2 = P*(|a|/2) by ring]
        exact mul_le_of_le_one_right hP₀ hHalf
      calc
        B ≤ (P^5+P^5)*P := mul_le_mul (add_le_add hOne hTwo) hAmp (by positivity) (by positivity)
        _ = _ := by ring
    have h8 : 8*P^7 ≤ R := by
      have hP8 : (8:ℝ) ≤ P^3 := by
        have h := pow_le_pow_left₀ zero_le_two hP 3
        norm_num at h
        exact h
      calc
        _ ≤ P^3*P^7 := mul_le_mul_of_nonneg_right hP8 (by positivity)
        _ = P^10 := by ring
        _ ≤ R := (hPow (by decide)).trans hR
    have hκMul : 1 ≤ κ*P := by
      have h := mul_le_mul_of_nonneg_left hκP hκ.le
      rwa [mul_inv_cancel₀ hκ.ne'] at h
    have hh : 8*P^6 ≤ κ*R := by
      calc
        _ ≤ (κ*P)*(8*P^6) := le_mul_of_one_le_left (by positivity) hκMul
        _ = κ*(8*P^7) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 hκ.le
    exact (div_le_iff₀ hR₀).mpr (by linarith only [hB,hh])

end ChaplyginBlowup.Acoustic

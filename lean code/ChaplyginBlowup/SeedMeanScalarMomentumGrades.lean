import ChaplyginBlowup.SeedMeanSoundGradient
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! Recover the sharper sound-speed bounds of the mean from the
same momentum equation, using the homogeneous Agmon estimate. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 17500000 in
theorem exists_seedMean_scalarGrades_of_momentum_polynomial :
    ∃ K : ℝ, ∃ d : ℕ, 0 < K ∧ ∀ {x A B D F A₀ C₀ R : ℝ}, 1 ≤ x →
    0 ≤ A → 0 ≤ B → 0 ≤ D → 0 ≤ F → 0 ≤ A₀ → 0 ≤ C₀ → 0 ≤ R →
    A ≤ x → B ≤ x → D ≤ x → F ≤ x → A₀ ≤ x → C₀ ≤ x → R ≤ x →
    ∃ C Q : ℝ, 0 < C ∧ 1 ≤ Q ∧ C ≤ K*x^d ∧ Q ≤ K*x^d ∧ ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ 1 →
      ∀ (Z U Dt G : Space → AcousticFibre),
      let W (x : Space) := soundRest+Z x
      let c (x : Space) := (W x).fst
      let σ (x : Space) := (U x).fst
      ContDiff ℝ ∞ Z → ContDiff ℝ ∞ U → ContDiff ℝ ∞ Dt → ContDiff ℝ ∞ G →
      SpatialGevreyL2 Z (A*μ) R → SpatialGevreyL2 U (B*μ) R →
      SpatialGevreyL2 Dt (D*μ^2) R → SpatialGevreyL2 G (F*μ^2) R →
      (∀ x, c x ∈ Icc ((2:ℝ)⁻¹) 2) → HasCompactSupport σ →
      SpatialGevreySup c A₀ R → SpatialGevreyL2 (gradient c) (C₀*μ^2) R →
      (∀ x, Dt x = (∑ i, soundPrincipal (axis i) (W x) (fderiv ℝ U x (axis i)))+
        linearSoundLowerFromSpatialDerivative (fderiv ℝ W x) (U x)+G x) →
      SpatialGevreyL2 (gradient σ) (C*μ^2) Q ∧ SpatialGevreySup σ (C*μ^2) Q := by
  let P := WithLp.fstL 2 ℝ ℝ Space
  obtain ⟨P₁,k,hP₁,hGrad₁⟩ := exists_seedMean_soundProductGradient_gevrey_polynomial
  obtain ⟨P₂,j,hP₂,hClose₂⟩ := exists_seedMean_scalarGevrey_of_productGradient_polynomial
  let G := 10+‖P‖+P₁
  have hG : 1 ≤ G := by dsimp only [G]; linarith only [norm_nonneg P,hP₁]
  refine ⟨P₂*G^j,(k+1)*j,mul_pos hP₂ (pow_pos (zero_lt_one.trans_le hG) _),?_⟩
  intro x A B D F A₀ C₀ R hx hA hB hD hF hA₀ hC₀ hR hAx hBx hDx hFx hA₀x hC₀x hRx
  let y := G*x^(k+1)
  have hx₀ := zero_le_one.trans hx
  have hxPow : x ≤ x^(k+1) := by simpa only [pow_one] using
    (pow_le_pow_right₀ hx (show 1 ≤ k+1 by omega))
  have hy : x ≤ y := hxPow.trans (le_mul_of_one_le_left (pow_nonneg hx₀ _) hG)
  obtain ⟨M,hM,hMx,hGrad⟩ := hGrad₁ hx hA hB hD hF hR hAx hBx hDx hFx hRx
  let C' := max C₀ M
  have hC' : 0 ≤ C' := hC₀.trans (le_max_left _ _)
  have hR₈ : R ≤ 8*R := by linarith only [hR]
  have hMy : M ≤ y := hMx.trans (mul_le_mul
    (by dsimp only [G]; linarith only [norm_nonneg P] : P₁ ≤ G)
    (pow_le_pow_right₀ hx (Nat.le_succ k)) (pow_nonneg hx₀ _) (zero_le_one.trans hG))
  have hPy : ‖P‖*B ≤ y := mul_le_mul (by dsimp only [G]; linarith only [hP₁])
    (hBx.trans hxPow) hB (zero_le_one.trans hG)
  have hRy : 8*R ≤ y := mul_le_mul (by dsimp only [G]; linarith only [norm_nonneg P,hP₁])
    (hRx.trans hxPow) hR (zero_le_one.trans hG)
  obtain ⟨C,Q,hC,hQ,hCy,hQy,hClose⟩ := hClose₂ (hx.trans hy) hA₀
    (show 0 ≤ ‖P‖*B by positivity) hC' (show 0 ≤ 8*R by positivity)
    (hA₀x.trans hy) hPy (max_le (hC₀x.trans hy) hMy) hRy
  have hY : P₂*y^j = (P₂*G^j)*x^((k+1)*j) := by rw [show y = G*x^(k+1) from rfl,mul_pow,pow_mul,mul_assoc]
  refine ⟨C,Q,hC,hQ,hCy.trans_eq hY,hQy.trans_eq hY,?_⟩
  intro μ hμ hμ₁ Z U Dt G W c σ hZ hU hDt hG hZL hUL hDtL hGL hRange hSupp hcG hD₀ hEq
  have hσ : ContDiff ℝ ∞ σ := P.contDiff.comp hU
  have hc : ContDiff ℝ ∞ c := P.contDiff.comp (contDiff_const.add hZ)
  have hσG : SpatialGevreyL2 σ ((‖P‖*B)*μ) (8*R) := by
    apply spatialGevreyL2_mono (by positivity) hR le_rfl hR₈
    have hProj := hUL.postcomp hU P
    change SpatialGevreyL2 σ (‖P‖*(B*μ)) R at hProj
    simpa only [mul_assoc] using hProj
  have hGprod := hGrad hμ Z U Dt G hZ hU hDt hG hZL hUL hDtL hGL hEq
  have hcs := spatialGevreySup_mono hA₀ hR le_rfl hR₈ hcG
  have hcg : SpatialGevreyL2 (gradient c) (C'*μ^2) (8*R) :=
    spatialGevreyL2_mono (by positivity) hR
      (mul_le_mul_of_nonneg_right (le_max_left C₀ M) (sq_nonneg μ)) hR₈ hD₀
  have hprod : SpatialGevreyL2 (gradient (fun x => c x*σ x)) (C'*μ^2) (8*R) :=
    spatialGevreyL2_mono (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right C₀ M) (sq_nonneg μ)) le_rfl hGprod
  exact hClose hμ hμ₁ hc hσ hRange hSupp hcs hσG hcg hprod

theorem exists_seedMean_scalarGrades_of_momentum {A B D F A₀ C₀ R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hA₀ : 0 ≤ A₀) (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R) :
    ∃ C Q : ℝ, 0 < C ∧ 1 ≤ Q ∧ ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ 1 →
      ∀ (Z U Dt G : Space → AcousticFibre),
      let W (x : Space) := soundRest+Z x
      let c (x : Space) := (W x).fst
      let σ (x : Space) := (U x).fst
      ContDiff ℝ ∞ Z → ContDiff ℝ ∞ U → ContDiff ℝ ∞ Dt → ContDiff ℝ ∞ G →
      SpatialGevreyL2 Z (A*μ) R → SpatialGevreyL2 U (B*μ) R →
      SpatialGevreyL2 Dt (D*μ^2) R → SpatialGevreyL2 G (F*μ^2) R →
      (∀ x, c x ∈ Icc ((2:ℝ)⁻¹) 2) → HasCompactSupport σ →
      SpatialGevreySup c A₀ R → SpatialGevreyL2 (gradient c) (C₀*μ^2) R →
      (∀ x, Dt x = (∑ i, soundPrincipal (axis i) (W x) (fderiv ℝ U x (axis i)))+
        linearSoundLowerFromSpatialDerivative (fderiv ℝ W x) (U x)+G x) →
      SpatialGevreyL2 (gradient σ) (C*μ^2) Q ∧ SpatialGevreySup σ (C*μ^2) Q := by
  obtain ⟨_,_,_,h⟩ := exists_seedMean_scalarGrades_of_momentum_polynomial
  obtain ⟨C,Q,hC,hQ,_,_,hResult⟩ := h (x := 1+A+B+D+F+A₀+C₀+R) (by linarith)
    hA hB hD hF hA₀ hC₀ hR (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  exact ⟨C,Q,hC,hQ,hResult⟩

end ChaplyginBlowup.Seed

import ChaplyginBlowup.ManuscriptNewtonEnergyConstantBound
import ChaplyginBlowup.PreparedPacketCorrectionRadius

/-! The fixed weight radius of the single-layer construction, chosen
from low-order caps shared by the approximate state and its trials. -/

noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Variational Helmholtz

set_option maxHeartbeats 9000000 in
theorem exists_manuscriptNewtonCommonWeightRadius_with_existing_radii {ι : Type*}
    {P T d D C Cinv η a Rprev Rmean : ℝ}
    (hP : 2 ≤ P) (hT : 0 ≤ T) (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hCinv : 0 ≤ Cinv) (hη : 0 < η) (ha : |a| ≤ (3:ℝ)/2)
    (hTcap : T ≤ P) (hdcap : d⁻¹ ≤ P) (hDcap : D ≤ P) (hCcap : C ≤ P)
    (hCinvCap : Cinv ≤ P) (hηcap : η⁻¹ ≤ P) (hmcap : massEstimateConstant ≤ P)
    (hPrev : Rprev ≤ P^276) (hMean : Rmean ≤ P^276)
    (c : ι → SpaceTime → ℝ) (v : ι → SpaceTime → Space) (κ : ι → ℝ)
    (hκ : ∀ i, η ≤ κ i)
    (hv : ∀ i, ∀ᵐ z ∂slabVolume T, ‖v i z‖ ≤ P)
    (hV : ∀ i, ∀ᵐ z ∂slabVolume T, ‖velocityJacobian (v i) z‖ ≤ P)
    (hVcap : ∀ i, lpNorm (velocityJacobian (v i)) ⊤ (slabVolume T) ≤ P)
    (hΓcap : ∀ i, lpNorm (relativeMassResidual (fun z => (c i z)⁻¹) (v i)) ⊤
      (slabVolume T) ≤ P)
    (hMass : ∀ i, Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T (c i) (v i)) ≤ P) :
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P^276 ∧
      ∀ i,
        let cap := (eLpNorm (v i) ⊤ ((TimeSobolev.timeMeasure T).prod (volume : Measure Space))).toReal +
          max (D^3) d⁻¹
        let I := ManuscriptNewtonTrialLowGeometry.energyConstant T d D C (κ i) (c i) (v i)
        let β (z : SpaceTime) := ⟪v i z,conjugatingLogGradient a R z.2⟫
        I*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
          Cinv*T*lpNorm β ⊤ (slabVolume T)+
          Cinv^2*T^2*lpNorm (fun z => β z • velocityJacobian (v i) z) ⊤
            (slabVolume T) ≤ κ i/4 := by
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hLift {m n : ℕ} (h : m ≤ n) : P^m ≤ P^n := pow_le_pow_right₀ hP₁ h
  have hPow : P ≤ P^39 := by simpa only [pow_one] using hLift (show 1 ≤ 39 by decide)
  have hM₀ : 0 ≤ P^39 := pow_nonneg hP₀ _
  obtain ⟨R,hLower,hUpper,hNeumann,hDrift⟩ :=
    exists_preparedPacketCorrectionRadius_with_existing_radii (P := P) (T := T) (I := P^39) (L := P^39)
      (C := Cinv) (V := P) (A := P) (κ := η) 39 hP hT hM₀ hM₀ hCinv hP₀ hP₀ hη ha
      (hTcap.trans hPow) le_rfl le_rfl (hCinvCap.trans hPow) hPow hPow
      (hηcap.trans hPow) hPrev hMean
  have hR : 0 < R :=
    zero_lt_one.trans_le ((le_max_right T 1).trans ((le_max_right _ _).trans hLower))
  refine ⟨R,hLower,hUpper,?_⟩
  intro i cap I β
  have hκpos : 0 < κ i := hη.trans_le (hκ i)
  have hI : I ≤ P^39 :=
    ManuscriptNewtonTrialLowGeometry.energyConstant_le_pow hP hT hd hD hC hκpos (c i)
      (v i) hTcap hdcap hDcap hCcap ((inv_anti₀ hη (hκ i)).trans hηcap) hmcap
      (hVcap i) (hΓcap i) (hMass i)
  have hvP : (eLpNorm (v i) ⊤ ((TimeSobolev.timeMeasure T).prod (volume : Measure Space))).toReal ≤ P := by
    rw [← slabVolume_eq_prod]
    rw [eLpNorm_exponent_top]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound (hv i))
    rwa [ENNReal.toReal_ofReal hP₀] at h
  have hP3 : P ≤ P^3 := by simpa only [pow_one] using hLift (show 1 ≤ 3 by decide)
  have hD3 : D^3 ≤ P^3 := pow_le_pow_left₀ hD hDcap _
  have hc : cap ≤ P^39 := by
    calc
      cap ≤ P^3+P^3 := add_le_add (hvP.trans hP3) (max_le hD3 (hdcap.trans hP3))
      _ = P^3*2 := by ring
      _ ≤ P^3*P := mul_le_mul_of_nonneg_left hP (pow_nonneg hP₀ _)
      _ = P^4 := (pow_succ P 3).symm
      _ ≤ P^39 := hLift (by decide)
  have hc₀ : 0 ≤ cap :=
    add_nonneg ENNReal.toReal_nonneg ((pow_nonneg hD 3).trans (le_max_left _ _))
  have hca : cap*|a|/2 ≤ P^39 := by
    calc
      _ ≤ cap*2/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha.trans (by norm_num)) hc₀) zero_le_two
      _ = cap := by ring
      _ ≤ _ := hc
  constructor
  · calc
      I*((cap*|a|/2)*Real.sqrt T/R) = (I*(cap*|a|/2))*Real.sqrt T/R := by ring
      _ ≤ P^39*P^39*Real.sqrt T/R :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hI hca (by positivity) hM₀)
            (Real.sqrt_nonneg _)) hR.le
      _ ≤ 1/4 := hNeumann
  · exact (preparedPacketCorrectionRadius_drift_bound hT hCinv hR hP₀ hP₀
      (v i) (hv i) (hV i) hDrift).trans (div_le_div_of_nonneg_right (hκ i) (by norm_num))

theorem exists_manuscriptNewtonCommonWeightRadius {ι : Type*}
    {P T d D C Cinv η a Rprev Rmean : ℝ}
    (hP : 2 ≤ P) (hT : 0 ≤ T) (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hCinv : 0 ≤ Cinv) (hη : 0 < η) (ha : |a| ≤ (3:ℝ)/2)
    (hTcap : T ≤ P) (hdcap : d⁻¹ ≤ P) (hDcap : D ≤ P) (hCcap : C ≤ P)
    (hCinvCap : Cinv ≤ P) (hηcap : η⁻¹ ≤ P) (hmcap : massEstimateConstant ≤ P)
    (hPrev : Rprev ≤ P^39) (hMean : Rmean ≤ P^39)
    (c : ι → SpaceTime → ℝ) (v : ι → SpaceTime → Space) (κ : ι → ℝ)
    (hκ : ∀ i, η ≤ κ i)
    (hv : ∀ i, ∀ᵐ z ∂slabVolume T, ‖v i z‖ ≤ P)
    (hV : ∀ i, ∀ᵐ z ∂slabVolume T, ‖velocityJacobian (v i) z‖ ≤ P)
    (hVcap : ∀ i, lpNorm (velocityJacobian (v i)) ⊤ (slabVolume T) ≤ P)
    (hΓcap : ∀ i, lpNorm (relativeMassResidual (fun z => (c i z)⁻¹) (v i)) ⊤
      (slabVolume T) ≤ P)
    (hMass : ∀ i, Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T (c i) (v i)) ≤ P) :
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P^276 ∧
      ∀ i,
        let cap := (eLpNorm (v i) ⊤ ((TimeSobolev.timeMeasure T).prod (volume : Measure Space))).toReal +
          max (D^3) d⁻¹
        let I := ManuscriptNewtonTrialLowGeometry.energyConstant T d D C (κ i) (c i) (v i)
        let β (z : SpaceTime) := ⟪v i z,conjugatingLogGradient a R z.2⟫
        I*((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
          Cinv*T*lpNorm β ⊤ (slabVolume T)+
          Cinv^2*T^2*lpNorm (fun z => β z • velocityJacobian (v i) z) ⊤
            (slabVolume T) ≤ κ i/4 := by
  have hPow : P^39 ≤ P^276 := pow_le_pow_right₀ (one_le_two.trans hP) (by decide)
  exact exists_manuscriptNewtonCommonWeightRadius_with_existing_radii hP hT hd hD hC hCinv hη ha
    hTcap hdcap hDcap hCcap hCinvCap hηcap hmcap (hPrev.trans hPow) (hMean.trans hPow)
    c v κ hκ hv hV hVcap hΓcap hMass

end ChaplyginBlowup.Acoustic

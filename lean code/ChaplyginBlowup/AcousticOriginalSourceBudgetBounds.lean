import ChaplyginBlowup.AcousticSourceOrderFactor
import ChaplyginBlowup.AcousticSourceBudgetGrowth
import ChaplyginBlowup.AcousticOriginalDifferentiatedEnergy
import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.AcousticVelocityTimeWordControl

/-! Bound the actual four source costs by the original three-term
right-hand side of the weighted one-order recurrence. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 27500000 in
/-- With the lower traces of the same inverse and its recovered top
velocity, absorb each of the four actual differentiated acoustic costs
into one quartic step factor. High coefficients multiply low source data. -/
theorem exists_original_acousticSourceCosts_le_stepFactor
    (b a₀ d dρ dKin dLow dVel : ℕ) (Cf Cs₀ Cs₁ Cs₂ Cp₀ Cp₁ : ℝ) :
    ∃ e : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
    let Ic := Icc (0:ℝ) T
    let m := n+1
    ∀ (B W : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)) (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) →
    let src (k : ℕ) := weightedInverseSourceSobolevNorm X k
    let Bg (k : ℕ) := weightedInverseBackgroundSobolevNorm k B Γ E
    (3:ℝ)^(b+3)*Bg (b+2) ≤ P^a₀ →
    ∀ prev : ℝ, 0 ≤ prev →
    let D := src m+prev+Bg m*src b
    ‖spatialSobolevTraceSize W b‖ ≤ P^dLow*src b →
    ‖spatialSobolevTraceSize W n‖ ≤ P^(dKin*(n+1))*Real.exp ((dKin:ℝ)*((n:ℝ)+1)^4)*(prev+Bg n*src b) →
    ‖spatialSobolevTraceSize U b‖ ≤ (2:ℝ)^b*(P^a₀*src b) →
    ‖spatialSobolevTraceSize U n‖ ≤ (2:ℝ)^n*prev →
    ‖spatialSobolevTraceSize U m‖ ≤ inverseStepFactor P n ^ dVel*D →
    let Cρ := inverseStepFactor P n ^ dρ*D
    let Acoef (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
    let Strace (k : ℕ) := (3:ℝ)^(k+1)*(Real.sqrt T*‖spatialSobolevTraceSize W k‖)
    let Cflux := (2:ℝ)^(n+2)*Cf*(Acoef (n+2)*Strace b+Acoef b*Strace n)
    let Rw (k : ℕ) := ‖acousticScalarL2‖*((2:ℝ)^k*(3:ℝ)^(k+1))*
      (‖staticScalarFeedbackMap‖*(|a| * R⁻¹*(max 1 (R⁻¹))^k*(2:ℝ)^((k+1)^2)))*‖acousticVectorInsert‖
    let Hext (k : ℕ) := ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm X k+
      Rw k*(Real.sqrt T*‖spatialSobolevTraceSize U k‖)
    let Cext := Hext m+(2:ℝ)^m*Cs₂*(Acoef m*((3:ℝ)^(b+1)*Hext b)+Acoef b*((3:ℝ)^(m+1)*Hext m))
    let Q (C₀ : ℝ) (k : ℕ) := C₀*((max 1 (R⁻¹))^(k+1)*acousticFeedbackDerivativeFactor a P k)*
      ((3:ℝ)^(k+1)*weightedInverseBackgroundSobolevNorm k B Γ E)
    let L₀ := |a| *(max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)
    let S (C₀ C₁ : ℝ) (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Z : List Space → Trace T EnergySpace) :=
      let V (j : List Space) := traceToLp hT.le (Z j)
      (2:ℝ)^m*C₁*Q C₀ m*‖timeSpatialWordControl V b‖+
        (2:ℝ)^m*(C₁*Q C₀ b+‖M‖*L₀)*‖timeSpatialWordControl V (m-1)‖
    let Ccomm := S Cs₀ Cs₁ staticScalarFeedbackMap W
    let U₁ (j : List Space) := acousticVectorInsert.compLeftContinuous ℝ Ic (U j)
    let V₀ := (3*P^d+P^d*(|a|/(2*R)))*(Real.sqrt T*‖spatialSobolevTraceSize U m‖)
    let Cpressure := Real.sqrt T*(‖acousticVectorL2‖*weightedInverseSourceSobolevNorm X m+V₀+Cρ+
      S Cp₀ Cp₁ staticPressureFeedbackMap W+S Cp₀ Cp₁ staticScalarFeedbackMap U₁)
    let N := inverseStepFactor P n
    Cflux ≤ N^e*D ∧ Cext ≤ N^e*D ∧ Ccomm ≤ N^e*D ∧ Cpressure ≤ N^e*D := by
  classical
  let constants : Finset ℝ := {|Cf|, |Cs₀|, |Cs₁|, |Cs₂|, |Cp₀|, |Cp₁|,
    ‖acousticScalarL2‖, ‖acousticVectorL2‖, ‖staticScalarFeedbackMap‖,
    ‖staticPressureFeedbackMap‖, ‖acousticVectorInsert‖}
  have hSome : constants.Nonempty := ⟨|Cf|,by simp [constants]⟩
  obtain ⟨k₀,hk₀⟩ := pow_unbounded_of_one_lt (constants.sup' hSome id) (by norm_num : (1:ℝ) < 2)
  let r := k₀+200+a₀+d+dρ+dKin+dLow+dVel
  refine ⟨r*17,?_⟩
  intro T a R P hT hR hP ha hTscale n hbn Ic m B W Γ E U X hW src Bg hBgLo prev hPrev D hWlo hWhi hUlo hUprev hUhi Cρ
    Acoef Strace Cflux Rw Hext Cext Q L₀ S Ccomm U₁ V₀ Cpressure N
  let H := N^r
  have hN₂ : 2 ≤ N := hP.trans (le_inverseStepFactor hP n)
  have hN₁ : 1 ≤ N := one_le_two.trans hN₂
  have hN₀ : 0 ≤ N := zero_le_one.trans hN₁
  have hH₂ : 2 ≤ H := hN₂.trans (by
    change N ≤ N^r
    simpa only [pow_one] using pow_le_pow_right₀ hN₁ (by dsimp only [r]; omega : 1 ≤ r))
  have hH₁ : 1 ≤ H := one_le_two.trans hH₂
  have hH₀ : 0 ≤ H := zero_le_one.trans hH₁
  have hKn {j : ℕ} (hj : j ≤ r) : N^j ≤ H := pow_le_pow_right₀ hN₁ hj
  have hPn {j : ℕ} (hj : j ≤ r) : P^j ≤ H :=
    (pow_le_pow_left₀ (zero_le_two.trans hP) (le_inverseStepFactor hP n) _).trans (hKn hj)
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hConstP {x : ℝ} (hx : x ∈ constants) : x ≤ P^k₀ :=
    (Finset.le_sup' id hx).trans (hk₀.le.trans (pow_le_pow_left₀ zero_le_two hP k₀))
  have hConst {x : ℝ} (hx : x ∈ constants) : x ≤ H := (hConstP hx).trans (hPn (by dsimp only [r]; omega))
  have hTime : |Real.sqrt T| ≤ H := by
    rw [abs_of_nonneg (Real.sqrt_nonneg T)]
    exact hTscale.trans (hPn (by dsimp only [r]; omega))
  have hTwo {j : ℕ} (hj : j ≤ n+2) : (2:ℝ)^j ≤ H :=
    (binaryPow_le_inverseStepFactor hP hj).trans (by simpa only [pow_one] using hKn (by dsimp only [r]; omega : 1 ≤ r))
  have hThree {j : ℕ} (hj : j ≤ n+2) : (3:ℝ)^j ≤ H :=
    (coordPow_le_inverseStepFactor_pow hP hj).trans (hKn (by dsimp only [r]; omega))
  have hBinarySq {j : ℕ} (hj : j ≤ n+2) : (2:ℝ)^(j^2) ≤ H :=
    (binarySquarePow_le_inverseStepFactor hP hj).trans (by
      simpa only [pow_one] using hKn (by dsimp only [r]; omega : 1 ≤ r))
  have hBg₁ (j : ℕ) : 1 ≤ Bg j := by
    dsimp only [Bg,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize B (j+2)),
      norm_nonneg (spatialSobolevTraceSize Γ (j+1)),norm_nonneg (spatialSobolevTraceSize E j)]
  have hBg₀ (j : ℕ) : 0 ≤ Bg j := zero_le_one.trans (hBg₁ j)
  have hLoBg : Bg (b+2) ≤ H :=
    ((le_mul_of_one_le_left (hBg₀ _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hBgLo).trans
      (hPn (by dsimp only [r]; omega))
  have hSrc (j : ℕ) : 0 ≤ src j := weightedInverseSourceSobolevNorm_nonneg X j
  have hD : 0 ≤ D := add_nonneg (add_nonneg (hSrc m) hPrev) (mul_nonneg (hBg₀ _) (hSrc b))
  have hProdD : Bg m*src b ≤ D := le_add_of_nonneg_left (add_nonneg (hSrc m) hPrev)
  have hSrcD : src m ≤ D := (le_add_of_nonneg_right hPrev).trans
    (le_add_of_nonneg_right (mul_nonneg (hBg₀ _) (hSrc b)))
  have hPrevD : prev ≤ D := (le_add_of_nonneg_left (hSrc m)).trans
    (le_add_of_nonneg_right (mul_nonneg (hBg₀ _) (hSrc b)))
  have hWloH : ‖spatialSobolevTraceSize W b‖ ≤ H*src b :=
    hWlo.trans (mul_le_mul_of_nonneg_right (hPn (by dsimp only [r]; omega)) (hSrc b))
  have hPreBg : prev+Bg n*src b ≤ D := calc
    _ ≤ prev+Bg m*src b := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (weightedInverseBackgroundSobolevNorm_monotone B Γ E (by omega : n ≤ m)) (hSrc b))
    _ ≤ _ := by dsimp only [D]; linarith only [hSrc m]
  have hPrevCost : P^(dKin*(n+1))*Real.exp ((dKin:ℝ)*((n:ℝ)+1)^4) ≤ H := by
    apply le_trans _ (hKn (by dsimp only [r]; omega : dKin ≤ r))
    apply le_inverseStepFactor_pow_of_exponents hP₁
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (Nat.cast_nonneg _)
  have hWhiH : ‖spatialSobolevTraceSize W n‖ ≤ H*D := hWhi.trans
    (mul_le_mul hPrevCost hPreBg (add_nonneg hPrev (mul_nonneg (hBg₀ _) (hSrc b))) hH₀)
  have hUloH : ‖spatialSobolevTraceSize U b‖ ≤ H*src b := by
    have hPow : (2:ℝ)^b*P^a₀ ≤ H := calc
      _ ≤ P^b*P^a₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hP _) (pow_nonneg hP₀ _)
      _ = P^(b+a₀) := (pow_add P _ _).symm
      _ ≤ _ := (pow_le_inverseStepFactor_pow hP (n := n) (d := a₀+1) (by
        rw [Nat.add_mul,one_mul]
        have h := Nat.mul_le_mul_left a₀ (show 1 ≤ n+2 by omega)
        simp only [Nat.mul_one] at h
        omega)).trans (hKn (by dsimp only [r]; omega))
    exact hUlo.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hPow (hSrc b))
  have hUprevH : ‖spatialSobolevTraceSize U n‖ ≤ H*D :=
    hUprev.trans (mul_le_mul (hTwo (by omega)) hPrevD hPrev hH₀)
  have hUhiH : ‖spatialSobolevTraceSize U m‖ ≤ H*D :=
    hUhi.trans (mul_le_mul_of_nonneg_right (hKn (by dsimp only [r]; omega)) hD)
  have hTriple {j : ℕ} {x y : ℝ} (hj : j+1 ≤ n+2) (hx : 0 ≤ x) (hy : x ≤ H*y) (hy₀ : 0 ≤ y) :
      (3:ℝ)^(j+1)*(Real.sqrt T*x) ≤ H^3*y := by
    have ht := hTime
    rw [abs_of_nonneg (Real.sqrt_nonneg T)] at ht
    calc
      _ ≤ H*(H*(H*y)) := mul_le_mul (hThree hj) (mul_le_mul ht hy hx hH₀)
        (mul_nonneg (Real.sqrt_nonneg T) hx) hH₀
      _ = _ := by ring
  have hWbTime : |Strace b| ≤ H^3*src b := by
    rw [abs_of_nonneg (by dsimp only [Strace]; positivity)]
    exact hTriple (by omega) (norm_nonneg _) hWloH (hSrc b)
  have hWnTime : |Strace n| ≤ H^3*D := by
    rw [abs_of_nonneg (by dsimp only [Strace]; positivity)]
    exact hTriple (by omega) (norm_nonneg _) hWhiH hD
  have hTraceTime := predecessor_traceToLp_spatialWord_bound hT.le W hW
  have hWTlo : |‖timeSpatialWordControl (fun l => traceToLp hT.le (W l)) b‖| ≤ H^3*src b := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact ((hTraceTime.2 b (by omega)).1).trans (hTriple (by omega) (norm_nonneg _) hWloH (hSrc b))
  have hWThi : |‖timeSpatialWordControl (fun l => traceToLp hT.le (W l)) (m-1)‖| ≤ H^3*D := by
    rw [abs_of_nonneg (norm_nonneg _), show m-1=n by omega]
    exact ((hTraceTime.2 n (by omega)).1).trans (hTriple (by omega) (norm_nonneg _) hWhiH hD)
  have hUTlo : |‖timeSpatialWordControl (fun l => traceToLp hT.le (U₁ l)) b‖| ≤ H^3*src b := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (timeSpatialWordControl_of_velocityTrace hT.le U b).trans
      (hTriple (by omega) (norm_nonneg _) hUloH (hSrc b))
  have hUThi : |‖timeSpatialWordControl (fun l => traceToLp hT.le (U₁ l)) (m-1)‖| ≤ H^3*D := by
    rw [abs_of_nonneg (norm_nonneg _), show m-1=n by omega]
    exact (timeSpatialWordControl_of_velocityTrace hT.le U n).trans
      (hTriple (by omega) (norm_nonneg _) hUprevH hD)
  have hA {j k : ℕ} (hj : j ≤ n+2) (hjk : j ≤ k+2) : |Acoef j| ≤ H*Bg k := by
    rw [abs_of_nonneg (by dsimp only [Acoef]; positivity)]
    have hBgTrace : 1+‖spatialSobolevTraceSize B j‖ ≤ Bg k := by
      dsimp only [Bg,weightedInverseBackgroundSobolevNorm]
      linarith only [norm_spatialSobolevTraceSize_monotone B hjk,
        norm_nonneg (spatialSobolevTraceSize Γ (k+1)), norm_nonneg (spatialSobolevTraceSize E k)]
    dsimp only [Acoef]
    rw [← mul_assoc]
    exact mul_le_mul ((acousticFluxCoefficient_le_inverseStepFactor_pow hP hj).trans
      (hKn (by dsimp only [r]; omega))) hBgTrace (by positivity) hH₀
  have hAlo : |Acoef b| ≤ H^2 := (hA (k := b+2) (by omega) (by omega)).trans (by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left hLoBg hH₀)
  have hAhi : |Acoef (n+2)| ≤ H*Bg m := hA le_rfl (by omega)
  have hAm : |Acoef m| ≤ H*Bg m := hA (by omega) (by omega)
  have hOuter {j : ℕ} {Cf' : ℝ} (hj : j ≤ n+2) (hCf' : |Cf'| ∈ constants) : |(2:ℝ)^j*Cf'| ≤ H^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j),pow_two]
    exact mul_le_mul (hTwo hj) (hConst hCf') (abs_nonneg _) hH₀
  have hFlux : |Cflux| ≤ H^8*D := acousticFluxCost_abs_le_of_stepBounds hH₂ (hBg₀ m) (hSrc b) hD hProdD
    (hOuter le_rfl (by simp [constants])) hAhi hAlo hWbTime hWnTime
  have hInvR : R⁻¹ ≤ 1 := by
    simpa only [inv_one] using (inv_le_inv₀ (zero_lt_one.trans_le hR) zero_lt_one).mpr hR
  have hMaxR := max_eq_left hInvR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have haH : |a| ≤ H := ha.trans ((by norm_num : (3:ℝ)/2 ≤ 2).trans hH₂)
  have hRw {j : ℕ} (hj : j ≤ m) : |Rw j| ≤ H^7 := by
    rw [abs_of_nonneg (by dsimp only [Rw]; positivity)]
    dsimp only [Rw]
    simp only [hMaxR,one_pow,mul_one]
    have hWeight : |a| *R⁻¹*(2:ℝ)^((j+1)^2) ≤ H*H := calc
      _ ≤ |a| *1*(2:ℝ)^((j+1)^2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hInvR (abs_nonneg _)) (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul haH (hBinarySq (by omega)) (by positivity) hH₀
    calc
      _ ≤ H*(H*H)*(H*(H*H))*H := by
        gcongr
        · exact hConst (by simp [constants])
        · exact hTwo (by omega)
        · exact hThree (by omega)
        · exact hConst (by simp [constants])
        · exact hConst (by simp [constants])
      _ = _ := by ring
  have hExtlo : |Hext b| ≤ H^10*src b := acousticInhomogeneousCost_abs_le_of_stepBounds hH₂ (hSrc b) hTime
    (by rw [abs_of_nonneg (norm_nonneg _)]; exact hConst (by simp [constants]))
    (by rw [abs_of_nonneg (hSrc b)]) (hRw (by omega)) (by rw [abs_of_nonneg (norm_nonneg _)]; exact hUloH)
  have hExthi : |Hext m| ≤ H^10*D := acousticInhomogeneousCost_abs_le_of_stepBounds hH₂ hD hTime
    (by rw [abs_of_nonneg (norm_nonneg _)]; exact hConst (by simp [constants]))
    (by rw [abs_of_nonneg (hSrc m)]; exact hSrcD) (hRw le_rfl) (by rw [abs_of_nonneg (norm_nonneg _)]; exact hUhiH)
  have hExt : |Cext| ≤ H^17*D := acousticScalarExternalCost_abs_le_of_stepBounds hH₂ (hBg₀ m) (hSrc b) hD hProdD
    (hOuter (by omega) (by simp [constants])) hAm hAlo
    (by rw [abs_of_nonneg (by positivity)]; exact hThree (by omega))
    (by rw [abs_of_nonneg (by positivity)]; exact hThree (by omega)) hExtlo hExthi
  have hQ (C₀ : ℝ) (hC₀ : |C₀| ∈ constants) {j : ℕ} (hj : j ≤ m) : |Q C₀ j| ≤ H*Bg j :=
    (acousticFeedbackCoefficient_abs_le_inverseStepFactor_pow hP hR ha hj (hConstP hC₀) (hBg₀ _)).trans
      (mul_le_mul_of_nonneg_right (hKn (by dsimp only [r]; omega)) (hBg₀ _))
  have hQLo (C₀ : ℝ) (hC₀ : |C₀| ∈ constants) : |Q C₀ b| ≤ H^2 :=
    (hQ C₀ hC₀ (by omega)).trans (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        ((weightedInverseBackgroundSobolevNorm_monotone B Γ E (by omega : b ≤ b+2)).trans hLoBg) hH₀)
  have hL : |L₀| ≤ H^2 := by
    rw [abs_of_nonneg (by dsimp only [L₀]; positivity)]
    simp only [L₀,hMaxR,one_pow,mul_one]
    rw [pow_two H]
    exact mul_le_mul haH (hBinarySq (j := m+1) (by omega)) (by positivity) hH₀
  have hFeedback (C₀ C₁ : ℝ) (hC₀ : |C₀| ∈ constants) (hC₁ : |C₁| ∈ constants)
      (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre) (hM : ‖M‖ ∈ constants)
      (Z : List Space → Trace T EnergySpace)
      (hZTlo : |‖timeSpatialWordControl (fun l => traceToLp hT.le (Z l)) b‖| ≤ H^3*src b)
      (hZThi : |‖timeSpatialWordControl (fun l => traceToLp hT.le (Z l)) (m-1)‖| ≤ H^3*D) :
      |S C₀ C₁ M Z| ≤ H^9*D := by
    apply acousticFeedbackCost_abs_le_of_stepBounds hH₂ (hBg₀ m) (hSrc b) hD hProdD
      (by rw [abs_of_nonneg (by positivity)]; exact hTwo (by omega)) (hConst hC₁)
      (hQ C₀ hC₀ le_rfl) (hQLo C₀ hC₀) _ hZTlo hZThi
    rw [abs_mul,abs_of_nonneg (norm_nonneg M),pow_succ']
    exact mul_le_mul (hConst hM) hL (abs_nonneg _) hH₀
  have hCom := hFeedback Cs₀ Cs₁ (by simp [constants]) (by simp [constants]) staticScalarFeedbackMap
    (by simp [constants]) W hWTlo hWThi
  have hQc := hFeedback Cp₀ Cp₁ (by simp [constants]) (by simp [constants]) staticPressureFeedbackMap
    (by simp [constants]) W hWTlo hWThi
  have hUc := hFeedback Cp₀ Cp₁ (by simp [constants]) (by simp [constants]) staticScalarFeedbackMap
    (by simp [constants]) U₁ hUTlo hUThi
  have hVelCoeff : 3*P^d+P^d*(|a|/(2*R)) ≤ H^3 := by
    have hv : |a|/(2*R) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [ha,hR])
    have h4 : (4:ℝ) ≤ H^2 := by
      simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ zero_le_two hH₂ 2
    calc
      _ ≤ 3*P^d+P^d*1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (pow_nonneg hP₀ _))
      _ = 4*P^d := by ring
      _ ≤ H^2*H := mul_le_mul h4 (hPn (by dsimp only [r]; omega)) (pow_nonneg hP₀ _) (by positivity)
      _ = _ := by ring
  have hV : |V₀| ≤ H^5*D := by
    rw [abs_of_nonneg (by dsimp only [V₀]; positivity)]
    have ht := hTime
    rw [abs_of_nonneg (Real.sqrt_nonneg T)] at ht
    calc
      _ ≤ H^3*(H*(H*D)) := mul_le_mul hVelCoeff (mul_le_mul ht hUhiH (norm_nonneg _) hH₀) (by positivity) (by positivity)
      _ = _ := by ring
  have hρ : |Cρ| ≤ H*D := by
    rw [abs_of_nonneg (by dsimp only [Cρ,N]; exact mul_nonneg (pow_nonneg hN₀ _) hD)]
    exact mul_le_mul_of_nonneg_right (hKn (by dsimp only [r]; omega)) hD
  have hPres : |Cpressure| ≤ H^12*D := acousticPressureCost_abs_le_of_stepBounds hH₂ hD hTime
    (by rw [abs_of_nonneg (norm_nonneg _)]; exact hConst (by simp [constants]))
    (by rw [abs_of_nonneg (hSrc m)]; exact hSrcD) hV hρ hQc hUc
  have finish {x : ℝ} {j : ℕ} (hj : j ≤ 17) (hx : |x| ≤ H^j*D) : x ≤ N^(r*17)*D := by
    rw [pow_mul]
    exact (le_abs_self x).trans (hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ hj) hD))
  exact ⟨finish (by decide) hFlux, finish le_rfl hExt, finish (by decide) hCom, finish (by decide) hPres⟩

end ChaplyginBlowup.Acoustic

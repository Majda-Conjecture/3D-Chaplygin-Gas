import ChaplyginBlowup.AcousticFixedGradientRemainder
import ChaplyginBlowup.AcousticFixedDivergenceRemainder
import ChaplyginBlowup.AcousticFixedJacobiVelocityCoefficients
import ChaplyginBlowup.AcousticBesselInputTimeBounds

/-! Bound the exact four Bessel terms of the fixed-order regular source
using the original background and the preceding acoustic input order. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 21500000 in
theorem exists_fixedFiniteJacobiBesselRemainders_of_background (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 ≤ T), 2 ≤ P → ∀ {n : ℕ}, n < b →
    ∀ {c : SpaceTime → ℝ} {v : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    let V (t : I) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    ∀ (hV : ∀ t, BoundedBesselCoefficientWords (V t)),
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    ∀ (Z r Y : List Space → TimeL2 T Sobolev.SpatialL2)
      (Q H : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n r →
    HasTimeL2SpatialWeakDerivativesTo n Y →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) →
    ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ n →
      ‖Z (w.map axis)‖ ≤ M ∧ ‖r (w.map axis)‖ ≤ M ∧ ‖Y (w.map axis)‖ ≤ M ∧
        ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖H i (w.map axis)‖ ≤ M) →
    let τ := timeMeasure T
    let s := projIcc 0 T hT
    ∃ (A B : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2) (D E : List Space → TimeL2 T Sobolev.SpatialL2),
      (∀ i, ∀ᵐ t ∂τ, A i [] t = finiteGradientBesselRemainderL2 (hV (s t))
        (Z [] t) (r [] t) (fun j => Q j [] t) i) ∧
      (∀ᵐ t ∂τ, D [] t = finiteDivergenceBesselRemainderL2 (hV (s t)) (Y [] t)
        (fun j => Q j [] t) (fun j => H j [] t)) ∧
      (∀ i, ∀ᵐ t ∂τ, B i [] t = besselGradientL2 i (Z [] t)) ∧
      (∀ᵐ t ∂τ, E [] t = besselDivergenceL2 (fun j => Q j [] t)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (A i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) D ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (B i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) E ∧
      ∀ i (w : List (Fin 3)), w.length ≤ n+1 →
        ‖A i (w.map axis)‖ ≤ P^d*M ∧ ‖D (w.map axis)‖ ≤ P^d*M ∧
        ‖B i (w.map axis)‖ ≤ 3*M ∧ ‖E (w.map axis)‖ ≤ 9*M := by
  obtain ⟨d₀,hBgCoeff⟩ := exists_fixedJacobiVelocityCoefficient_bounds b a₀
  let e := 3*b+4+d₀
  refine ⟨e+9,?_⟩
  intro T P hT hP n hn c v I V hV hc hv Bg hBg hBg₀ hLow Z r Y Q H hZ hr hY hQ hH M hM hWord τ s
  obtain ⟨hSmooth,hJets,hCap⟩ := hBgCoeff hP hn hc hv Bg hBg hBg₀ hLow
  have hp : 0 ≤ P := zero_le_two.trans hP
  have hp₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  have hC : 0 ≤ P^d₀ := pow_nonneg hp _
  have hQnorm (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ n) : ‖Q i (w.map axis)‖ ≤ M :=
    ((hWord w hw).2.2.2 i).1
  choose A hA₀ hA hAnorm using fun i => exists_fixed_finiteGradientBesselRemainder_timeJets hT n V hV hSmooth i
    (fun j l hl => hJets j l (hl.trans (by omega))) hC hM (fun j w hw => hCap j w (hw.trans (by omega)))
    Z r Q hZ hr hQ (fun w hw => (hWord w hw).1) (fun w hw => (hWord w hw).2.1) hQnorm
  obtain ⟨D,hD₀,hD,hDnorm⟩ := exists_fixed_finiteDivergenceBesselRemainder_timeJets hT n V hV hSmooth hJets hC hM
    hCap Y Q H hY hQ hH (fun w hw => (hWord w hw).2.2.1) hQnorm (fun i w hw => ((hWord w hw).2.2.2 i).2)
  choose B hB₀ hB hBnorm using fun i => exists_besselGradient_timeL2_uniformWordBound n i Z hZ (fun w hw => (hWord w hw).1)
  obtain ⟨E,hE₀,hE,hEnorm⟩ := exists_besselDivergence_timeL2_wordBound n Q hQ
  let L := (2:ℝ)^(n+1)*(3:ℝ)^(n+3)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hLnorm : L ≤ P^(3*b+4) := by
    have hTwo := (pow_le_pow_left₀ zero_le_two hP (n+1)).trans (pow_le_pow_right₀ hp₁ (show n+1 ≤ b by omega))
    have hThree : (3:ℝ) ≤ P^2 := (by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP 2)
    calc
      L ≤ P^b*(P^2)^(n+3) := mul_le_mul hTwo (pow_le_pow_left₀ (by norm_num) hThree _) (by positivity) (by positivity)
      _ = P^b*P^(2*(n+3)) := congrArg (fun x : ℝ => P^b*x) (pow_mul P 2 (n+3)).symm
      _ = P^(b+2*(n+3)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hp₁ (by omega)
  have hE' : 1 ≤ P^e := one_le_pow₀ hp₁
  have hBudget : 12*M+324*L*(P^d₀*M) ≤ P^(e+9)*M := by
    calc
      _ ≤ 12*(P^e*M)+(324:ℝ)*P^(3*b+4)*(P^d₀*M) := add_le_add
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM hE') (by norm_num))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLnorm (by norm_num)) (by positivity))
      _ = 336*P^e*M := by dsimp only [e]; rw [pow_add]; ring
      _ ≤ P^9*P^e*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((by norm_num : (336:ℝ) ≤ (2:ℝ)^9).trans (pow_le_pow_left₀ zero_le_two hP 9)) (by positivity)) hM
      _ = P^(e+9)*M := congrArg (fun x : ℝ => x*M) ((mul_comm _ _).trans (pow_add P e 9).symm)
  refine ⟨A,B,D,E,hA₀,hD₀,hB₀,hE₀,hA,hD,hB,hE,?_⟩
  intro i w hw
  refine ⟨(hAnorm i w hw).trans ?_,(hDnorm w hw).trans hBudget,hBnorm i w hw,?_⟩
  · apply le_trans _ hBudget
    exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hM)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hL) (by positivity))
  · have hLen : (w.drop (w.length-n)).length ≤ n := by simp only [List.length_drop]; omega
    exact (hEnorm w hw).trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => hQnorm j _ hLen) (by norm_num)).trans_eq
      (by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring))

set_option maxHeartbeats 21500000 in
theorem exists_fixedJacobiBesselRemainders_of_background (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 ≤ T), 2 ≤ P → ∀ {n : ℕ}, n < b →
    ∀ {c : SpaceTime → ℝ} {v : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    let V (t : I) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    ∀ (hV : ∀ t j, boundedSobolevCoefficient 3 (V t j)),
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    ∀ (Z r Y : List Space → TimeL2 T Sobolev.SpatialL2)
      (Q H : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n r →
    HasTimeL2SpatialWeakDerivativesTo n Y →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) →
    ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ n →
      ‖Z (w.map axis)‖ ≤ M ∧ ‖r (w.map axis)‖ ≤ M ∧ ‖Y (w.map axis)‖ ≤ M ∧
        ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖H i (w.map axis)‖ ≤ M) →
    let τ := timeMeasure T
    let s := projIcc 0 T hT
    ∃ (A B : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2) (D E : List Space → TimeL2 T Sobolev.SpatialL2),
      (∀ i, ∀ᵐ t ∂τ, A i [] t = gradientBesselRemainderL2 (V (s t)) (hV (s t))
        (Z [] t) (r [] t) (fun j => Q j [] t) i) ∧
      (∀ᵐ t ∂τ, D [] t = divergenceBesselRemainderL2 (V (s t)) (hV (s t)) (Y [] t)
        (fun j => Q j [] t) (fun j => H j [] t)) ∧
      (∀ i, ∀ᵐ t ∂τ, B i [] t = besselGradientL2 i (Z [] t)) ∧
      (∀ᵐ t ∂τ, E [] t = besselDivergenceL2 (fun j => Q j [] t)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (A i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) D ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (B i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) E ∧
      ∀ i (w : List (Fin 3)), w.length ≤ n+1 →
        ‖A i (w.map axis)‖ ≤ P^d*M ∧ ‖D (w.map axis)‖ ≤ P^d*M ∧
        ‖B i (w.map axis)‖ ≤ 3*M ∧ ‖E (w.map axis)‖ ≤ 9*M := by
  obtain ⟨d,h⟩ := exists_fixedFiniteJacobiBesselRemainders_of_background b a₀
  refine ⟨d,?_⟩
  intro T P hT hP n hn c v I V hV hc hv Bg hBg hBg₀ hLow Z r Y Q H hZ hr hY hQ hH M hM hWord τ s
  exact h hT hP hn (fun t j W hW => (hV t j W hW).2) hc hv Bg hBg hBg₀ hLow
    Z r Y Q H hZ hr hY hQ hH hM hWord

end ChaplyginBlowup.Acoustic

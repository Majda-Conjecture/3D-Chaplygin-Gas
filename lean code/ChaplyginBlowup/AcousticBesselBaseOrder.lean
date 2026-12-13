import ChaplyginBlowup.AcousticBesselAdvectionTimeJets
import ChaplyginBlowup.AcousticBesselTimeBounds
import ChaplyginBlowup.AcousticFixedCoefficientTimeBound

/-! At orders below the fixed base order the coefficients are controlled
by their bounded derivatives. This estimate needs only the input
derivatives at the current order. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

set_option maxHeartbeats 10000000 in
theorem exists_besselAdvectionProduct_timeJets_of_uniform_bounds {T : ℝ}
    (n : ℕ) (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hvSmooth : ∀ t j, ContDiff ℝ ∞ (v t j)) (I : List (Fin 3)) (hI : I.length ≤ 3)
    (s : Fin 3 → List Space → ℝ)
    (hs : ∀ j t l x, ‖orderedDerivative l (spatialCoefficientJet I (v t j)) x‖ ≤ s j l)
    (hMeas : ∀ j l, AEStronglyMeasurable
      (fun z : ℝ × Space => orderedDerivative l (spatialCoefficientJet I (v z.1 j)) z.2)
      ((timeMeasure T).prod (volume : Measure Space)))
    (U : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j))
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hCoef : ∀ j (J : List (Fin 3)), J.length ≤ n → s j (J.map axis) ≤ B)
    (hWord : ∀ j (J : List (Fin 3)), J.length ≤ n → ‖U j (J.map axis)‖ ≤ M) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = besselAdvectionProductL2 (v t) (hv t) I hI (fun j => U j [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ J : List (Fin 3), J.length ≤ n →
        ‖V (J.map axis)‖ ≤ (2:ℝ)^J.length*(3:ℝ)^(J.length+2)*(B*M) := by
  choose W hW₀ hW hNorm using fun j : Fin 3 =>
    exists_boundedComplexCoefficient_timeJets_norm n (fun t => spatialCoefficientJet I (v t j))
      (fun t => spatialCoefficientJet_contDiff (hvSmooth t j) I) (s j) (hs j) (hMeas j)
      (fun t => (hv t j I hI).2) (U j) (hU j) hB hM (hCoef j) (hWord j)
  let V (l : List Space) := ∑ j,W j l
  refine ⟨V,?_,HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ W (fun j _ => hW j),?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => W j []),ae_all_iff.mpr hW₀] with t ht hP
    rw [show V [] t = ∑ j,W j [] t from ht,besselAdvectionProductL2]
    exact Finset.sum_congr rfl fun j _ => hP j
  · intro J hJ
    change ‖∑ j,W j (J.map axis)‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hNorm j J hJ).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      show J.length+2 = (J.length+1)+1 by omega,pow_succ]
    ring

set_option maxHeartbeats 8600000 in
theorem exists_besselPair_timeJets_uniform_wordBound {T : ℝ} (n : ℕ) (i : Fin 3)
    (P Q : List Space → TimeL2 T SpatialL2)
    (hP : HasTimeL2SpatialWeakDerivativesTo n P) (hQ : HasTimeL2SpatialWeakDerivativesTo n Q)
    {M N : ℝ}
    (hM : ∀ I : List (Fin 3), I.length ≤ n → ‖P (I.map axis)‖ ≤ M)
    (hN : ∀ I : List (Fin 3), I.length ≤ n → ‖Q (I.map axis)‖ ≤ N) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = besselGradientL2 i (P [] t)-besselL2 (Q [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
      ∀ I : List (Fin 3), I.length ≤ n+1 → ‖V (I.map axis)‖ ≤ 3*(M+N) := by
  obtain ⟨F,hF₀,hF,hNormF⟩ := exists_besselGradient_timeL2_wordBound n i P hP
  obtain ⟨G,hG₀,hG,hNormG⟩ := exists_bessel_timeL2_wordBound n Q hQ
  refine ⟨F-G,?_,hF.sub (hG.mono (by omega)),?_⟩
  · have hRf : ∀ᵐ t ∂timeMeasure T, F [] t = besselGradientL2 i (P [] t) := by
      rw [hF₀]
      exact (besselGradientL2 i).coeFn_compLpL _
    have hRg : ∀ᵐ t ∂timeMeasure T, G [] t = besselL2 (Q [] t) := by
      rw [hG₀]
      exact besselL2.coeFn_compLpL _
    filter_upwards [hRf,hRg,Lp.coeFn_sub (F []) (G [])] with t hft hgt ht
    change (F []-G []) t = _
    rw [show (F []-G []) t = F [] t-G [] t from ht,hft,hgt]
  · intro I hI
    let J := I.drop (I.length-n)
    have hJ : J.length ≤ n := by simp only [J,List.length_drop]; omega
    have hF' : ‖F (I.map axis)‖ ≤ 3*M :=
      (hNormF I hI).trans (mul_le_mul (besselGradient_coordinate_bound_le_three i)
        (hM J hJ) (norm_nonneg _) (by norm_num))
    have hG' : ‖G (I.map axis)‖ ≤ 3*N :=
      (hNormG I).trans (mul_le_mul bessel_coordinate_bound_le_three
        (hN J hJ) (norm_nonneg _) (by norm_num))
    change ‖F (I.map axis)-G (I.map axis)‖ ≤ _
    rw [mul_add]
    exact (norm_sub_le _ _).trans (add_le_add hF' hG')

end ChaplyginBlowup.Sobolev

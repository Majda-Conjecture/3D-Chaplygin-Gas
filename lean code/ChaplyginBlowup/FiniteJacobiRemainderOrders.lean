import ChaplyginBlowup.FiniteGradientBesselRemainderTimeBound
import ChaplyginBlowup.FiniteDivergenceBesselRemainderTimeBound
import ChaplyginBlowup.AcousticBesselInputTimeBounds

/-! Treat the actual two Bessel remainders at the fixed order first.
Their low-order estimates then apply to the same remainders used
at the high order, by uniqueness of spatial weak derivatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 18000000 in
theorem exists_finiteJacobiBesselRemainders_twoOrders :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ (v : ℝ → Fin 3 → Space → ℂ)
      (hv : ∀ t, BoundedBesselCoefficientWords (v t))
      (hvSmooth : ∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (v t j)),
    (∀ j l, AEStronglyMeasurable
      (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    (∀ j (l : List Space), l.length ≤ n →
      MemLp (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2) ⊤
        ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ (A : Fin 3 → ℝ → List Space → SpatialL2)
      (Z r Y : List Space → TimeL2 T SpatialL2)
      (Q H : Fin 3 → List Space → TimeL2 T SpatialL2),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n r →
    HasTimeL2SpatialWeakDerivativesTo n Y →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) →
    ∀ {A₀ A₁ U₀ U₁ M₀ M₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ → 0 ≤ M₀ → 0 ≤ M₁ →
    (∀ j, ∀ᵐ t ∂timeMeasure T,
      (∀ l : List Space, l.length ≤ n+2 → (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
      HasSpatialWeakDerivativesTo (n+2) (A j t) ∧
      (∀ k ≤ b+2, spatialWordMaximum (A j t) k ≤ A₀) ∧
      (∀ k ≤ n+2, spatialWordMaximum (A j t) k ≤ A₁)) →
    (∀ i (I : List (Fin 3)), I.length ≤ b → ‖Z (I.map axis)‖ ≤ U₀ ∧ ‖Q i (I.map axis)‖ ≤ U₀) →
    (∀ i (I : List (Fin 3)), I.length ≤ n → ‖Z (I.map axis)‖ ≤ U₁ ∧ ‖Q i (I.map axis)‖ ≤ U₁) →
    (∀ i (I : List (Fin 3)), I.length ≤ b →
      ‖r (I.map axis)‖+‖Q i (I.map axis)‖ ≤ M₀ ∧ ‖Y (I.map axis)‖+‖H i (I.map axis)‖ ≤ M₀) →
    (∀ i (I : List (Fin 3)), I.length ≤ n →
      ‖r (I.map axis)‖+‖Q i (I.map axis)‖ ≤ M₁ ∧ ‖Y (I.map axis)‖+‖H i (I.map axis)‖ ≤ M₁) →
    let E (k : ℕ) := C*(2:ℝ)^(k+1)*(3:ℝ)^(k+3)
    let F₀ := 12*M₀+E b*(2*A₀*U₀)
    let F₁ := 12*M₁+E n*(A₁*U₀+A₀*U₁)
    ∃ (R P : Fin 3 → List Space → TimeL2 T SpatialL2) (S Q₀ : List Space → TimeL2 T SpatialL2),
      (∀ i, ∀ᵐ t ∂timeMeasure T, R i [] t =
        finiteGradientBesselRemainderL2 (hv t) (Z [] t) (r [] t) (fun j => Q j [] t) i) ∧
      (∀ᵐ t ∂timeMeasure T, S [] t =
        finiteDivergenceBesselRemainderL2 (hv t) (Y [] t) (fun j => Q j [] t) (fun j => H j [] t)) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, P i [] t = besselGradientL2 i (Z [] t)) ∧
      (∀ᵐ t ∂timeMeasure T, Q₀ [] t = besselDivergenceL2 (fun j => Q j [] t)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (R i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) S ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (P i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) Q₀ ∧
      (∀ i (I : List (Fin 3)), I.length ≤ b →
        ‖R i (I.map axis)‖ ≤ F₀ ∧ ‖S (I.map axis)‖ ≤ F₀ ∧
        ‖P i (I.map axis)‖ ≤ 3*U₀ ∧ ‖Q₀ (I.map axis)‖ ≤ 9*U₀) ∧
      (∀ i (I : List (Fin 3)), I.length ≤ n+1 →
        ‖R i (I.map axis)‖ ≤ F₁ ∧ ‖S (I.map axis)‖ ≤ F₁ ∧
        ‖P i (I.map axis)‖ ≤ 3*U₁ ∧ ‖Q₀ (I.map axis)‖ ≤ 9*U₁) := by
  obtain ⟨C₁,hC₁,hGrad⟩ := exists_finite_gradientBesselRemainder_timeJets_bound
  obtain ⟨C₂,hC₂,hDiv⟩ := exists_finite_divergenceBesselRemainder_timeJets_bound
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro T b n hb hbn v hv hvSmooth hMeas hFinite A Z r Y Q H hZ hr hY hQ hH A₀ A₁ U₀ U₁ M₀ M₁
    hA₀ hA₁ hU₀ hU₁ hM₀ hM₁ hA hLo hHi hMlo hMhi E F₀ F₁
  have hOrder (k : ℕ) (hbk : b ≤ k) (hkn : k ≤ n) {Ak Uk Mk : ℝ}
      (hAk : 0 ≤ Ak) (hUk : 0 ≤ Uk) (hMk : 0 ≤ Mk)
      (hTk : ∀ j, ∀ᵐ t ∂timeMeasure T, ∀ d ≤ k+2, spatialWordMaximum (A j t) d ≤ Ak)
      (hU : ∀ i (I : List (Fin 3)), I.length ≤ k → ‖Z (I.map axis)‖ ≤ Uk ∧ ‖Q i (I.map axis)‖ ≤ Uk)
      (hM : ∀ i (I : List (Fin 3)), I.length ≤ k →
        ‖r (I.map axis)‖+‖Q i (I.map axis)‖ ≤ Mk ∧ ‖Y (I.map axis)‖+‖H i (I.map axis)‖ ≤ Mk) :
      ∃ (R : Fin 3 → List Space → TimeL2 T SpatialL2) (S : List Space → TimeL2 T SpatialL2),
        (∀ i, ∀ᵐ t ∂timeMeasure T, R i [] t =
          finiteGradientBesselRemainderL2 (hv t) (Z [] t) (r [] t) (fun j => Q j [] t) i) ∧
        (∀ᵐ t ∂timeMeasure T, S [] t =
          finiteDivergenceBesselRemainderL2 (hv t) (Y [] t) (fun j => Q j [] t) (fun j => H j [] t)) ∧
        (∀ i, HasTimeL2SpatialWeakDerivativesTo (k+1) (R i)) ∧ HasTimeL2SpatialWeakDerivativesTo (k+1) S ∧
        ∀ i (I : List (Fin 3)), I.length ≤ k+1 →
          ‖R i (I.map axis)‖ ≤ 12*Mk+E k*(Ak*U₀+A₀*Uk) ∧
          ‖S (I.map axis)‖ ≤ 12*Mk+E k*(Ak*U₀+A₀*Uk) := by
    have hTA (j : Fin 3) := (hA j).and (hTk j)
    have hAA (j : Fin 3) : ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ k+2 → (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
        HasSpatialWeakDerivativesTo (k+2) (A j t) ∧
        (∀ d ≤ b, spatialWordMaximum (A j t) d ≤ A₀) ∧
        (∀ d ≤ k+2, spatialWordMaximum (A j t) d ≤ Ak) :=
      (hTA j).mono fun _ ⟨⟨hRep,hWeak,hBnd,_⟩,hK⟩ =>
        ⟨fun l hl => hRep l (hl.trans (Nat.add_le_add_right hkn 2)),
          fun l e hl => hWeak l e (hl.trans_le (Nat.add_le_add_right hkn 2)),
          fun d hd => hBnd d (hd.trans (Nat.le_add_right b 2)),hK⟩
    choose R hR₀ hR hRnorm using fun i : Fin 3 =>
      hGrad v hv hvSmooth i b k hb hbk hMeas (fun j l hl => hFinite j l (hl.trans hkn))
        A Z r (Q i) (hZ.mono hkn) (hr.mono hkn) ((hQ i).mono hkn) hA₀ hAk hAA
        (fun I hI => (hLo i I hI).1) (fun I hI => (hU i I hI).1) (fun I hI => (hM i I hI).1)
    obtain ⟨S,hS₀,hS,hSnorm⟩ := hDiv v hv hvSmooth b k hb hbk hMeas (fun j l hl => hFinite j l (hl.trans hkn)) A Y Q H
      (hY.mono hkn) (fun i => (hQ i).mono hkn) (fun i => (hH i).mono hkn) hA₀ hAk hAA
      (fun i I hI => (hLo i I hI).2) (fun i I hI => (hU i I hI).2) (fun i I hI => (hM i I hI).2)
    have hE₁ : C₁*(2:ℝ)^(k+1)*(3:ℝ)^(k+3) ≤ E k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC₂.le) (by positivity)) (by positivity)
    have hE₂ : C₂*(2:ℝ)^(k+1)*(3:ℝ)^(k+1) ≤ E k := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (by positivity)
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · positivity
      · positivity
    refine ⟨R,S,?_,hS₀,hR,hS,?_⟩
    · intro i
      simpa only [finiteGradientBesselRemainderL2] using hR₀ i
    · intro i I hI
      constructor
      · exact (hRnorm i I hI).trans (add_le_add (by linarith)
          (mul_le_mul_of_nonneg_right hE₁ (by positivity)))
      · exact (hSnorm I hI).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hE₂ (by positivity)))
  obtain ⟨R,S,hR₀,hS₀,hR,hS,hNorm⟩ := hOrder n hbn le_rfl hA₁ hU₁ hM₁
    (fun j => (hA j).mono fun _ h => h.2.2.2) hHi hMhi
  obtain ⟨R₀,S₀,hR₀',hS₀',hR',hS',hNorm'⟩ := hOrder b le_rfl hbn hA₀.le hU₀ hM₀
    (fun j => (hA j).mono fun _ h => h.2.2.1) hLo hMlo
  have hRbase (i : Fin 3) : R i [] = R₀ i [] := by
    apply Lp.ext
    filter_upwards [hR₀ i,hR₀' i] with t h₁ h₂
    exact h₁.trans h₂.symm
  have hSbase : S [] = S₀ [] := by
    apply Lp.ext
    filter_upwards [hS₀,hS₀'] with t h₁ h₂
    exact h₁.trans h₂.symm
  choose P hP₀ hP hPnorm using fun i : Fin 3 => exists_besselGradient_timeL2_wordBound n i Z hZ
  obtain ⟨Q₀,hQ₀,hQ₀der,hQ₀norm⟩ := exists_besselDivergence_timeL2_wordBound n Q hQ
  have hNormPair (i : Fin 3) (I : List (Fin 3)) (hI : I.length ≤ n+1) {U : ℝ}
      (hCut : ∀ j, ‖Z ((I.drop (I.length-n)).map axis)‖ ≤ U ∧ ‖Q j ((I.drop (I.length-n)).map axis)‖ ≤ U) :
      ‖P i (I.map axis)‖ ≤ 3*U ∧ ‖Q₀ (I.map axis)‖ ≤ 9*U := by
    constructor
    · exact (hPnorm i I hI).trans (mul_le_mul (besselGradient_coordinate_bound_le_three i) (hCut i).1
        (norm_nonneg _) (by norm_num))
    · exact (hQ₀norm I hI).trans ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => (hCut j).2) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
          (by simp [Finset.sum_const] <;> ring))
  refine ⟨R,P,S,Q₀,hR₀,hS₀,?_,hQ₀,hR,hS,hP,hQ₀der,?_,?_⟩
  · intro i
    rw [hP₀ i]
    exact (besselGradientL2 i).coeFn_compLpL _
  · intro i I hI
    have hIb : (I.map axis).length ≤ b+1 := by rw [List.length_map]; omega
    have hIn : (I.map axis).length ≤ n+1 := hIb.trans (Nat.succ_le_succ hbn)
    have hRSLow : ‖R i (I.map axis)‖ ≤ F₀ ∧ ‖S (I.map axis)‖ ≤ F₀ := by
      rw [(hR i).eq_of_base (hR' i) (hRbase i) _ hIn hIb,hS.eq_of_base hS' hSbase _ hIn hIb]
      simpa only [F₀,show A₀*U₀+A₀*U₀ = 2*A₀*U₀ by ring] using hNorm' i I (hI.trans (Nat.le_succ b))
    exact ⟨hRSLow.1,hRSLow.2,hNormPair i I (by omega)
      (fun j => hLo j _ (by simp only [List.length_drop]; omega))⟩
  · intro i I hI
    have hRS := hNorm i I hI
    exact ⟨hRS.1,hRS.2,hNormPair i I hI
      (fun j => hHi j _ (by simp only [List.length_drop]; omega))⟩

end ChaplyginBlowup.Sobolev

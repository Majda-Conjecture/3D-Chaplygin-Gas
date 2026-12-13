import ChaplyginBlowup.FiniteBesselCorrectionTimeBound

/-! Quantitative estimate for the divergence remainder in the physical
Jacobi source. Each product involving the acoustic field uses its
previous spatial order. The weighted source uses just the one measured
high norm for velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 48000000 in
theorem exists_finite_divergenceBesselRemainder_timeJets_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
      (hvSmooth : ∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (v t j)) (b n : ℕ), 5 ≤ b → b ≤ n →
      (∀ j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) →
      (∀ j (l : List Space), l.length ≤ n →
        MemLp (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2) ⊤
          ((timeMeasure T).prod (volume : Measure Space))) →
      ∀ (A : Fin 3 → ℝ → List Space → SpatialL2)
        (Y : List Space → TimeL2 T SpatialL2) (Q F : Fin 3 → List Space → TimeL2 T SpatialL2),
      HasTimeL2SpatialWeakDerivativesTo n Y →
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (F i)) →
      ∀ {A₀ A₁ Q₀ Q₁ M : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ j, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ n+2 →
          (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
        HasSpatialWeakDerivativesTo (n+2) (A j t) ∧
        (∀ r ≤ b, spatialWordMaximum (A j t) r ≤ A₀) ∧
        (∀ r ≤ n+2, spatialWordMaximum (A j t) r ≤ A₁)) →
      (∀ i (I : List (Fin 3)), I.length ≤ b → ‖Q i (I.map axis)‖ ≤ Q₀) →
      (∀ i (I : List (Fin 3)), I.length ≤ n → ‖Q i (I.map axis)‖ ≤ Q₁) →
      (∀ i (I : List (Fin 3)), I.length ≤ n → ‖Y (I.map axis)‖+‖F i (I.map axis)‖ ≤ M) →
      ∃ V : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂timeMeasure T, V [] t = finiteDivergenceBesselRemainderL2 (hv t)
          (Y [] t) (fun i => Q i [] t) (fun i => F i [] t)) ∧
        HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
        ∀ I : List (Fin 3), I.length ≤ n+1 →
          ‖V (I.map axis)‖ ≤ 12*M+C*(2:ℝ)^(n+1)*(3:ℝ)^(n+1)*(A₁*Q₀+A₀*Q₁) := by
  obtain ⟨C,hC,hPair⟩ := exists_finite_besselAdvectionCorrection_timeJets_bound
  obtain ⟨D,hD,hMul⟩ := exists_finite_complexShiftedCoefficient_timeJets_bound
  refine ⟨27*C+54*D,by positivity,?_⟩
  intro T v hv hvSmooth b n hb hbn hMeas hLow A Y Q F hY hQ hF A₀ A₁ Q₀ Q₁ M hA₀ hA₁ hA
    hQ₀ hQ₁ hYF
  let τ := timeMeasure T
  let W₀ := (3:ℝ)^(n+1)*Q₀
  let W₁ := (3:ℝ)^(n+1)*Q₁
  let K := A₁*W₀+A₀*W₁
  have hQ₀' : 0 ≤ Q₀ := (norm_nonneg _).trans (hQ₀ 0 [] (by simp))
  have hQ₁' : 0 ≤ Q₁ := (norm_nonneg _).trans (hQ₁ 0 [] (by simp))
  have hK : 0 ≤ K := by dsimp only [K,W₀,W₁]; positivity
  let G (k j : Fin 3) (l : List Space) := (besselGradientL2 j).compLpL 2 τ (Q k l)
  let H (i k j : Fin 3) (l : List Space) := (besselHessianL2 j i).compLpL 2 τ (Q k l)
  have hG (k j : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (G k j) :=
    (hQ k).map _ (fun _ _ _ h => besselGradientL2_preserves_weakDerivative h j)
  have hH (i k j : Fin 3) := besselHessian_timeL2_bounds n j i (Q k) (hQ k)
  have hNormG (k j : Fin 3) (l : List Space) : ‖G k j l‖ ≤ ‖Q k l‖ := by
    let R := (besselGradientL2 j).compLpL 2 τ
    have hR : ‖R‖ ≤ 1 := ((besselGradientL2 j).norm_compLpL_le (p := 2) (μ := τ)).trans
      (norm_besselGradientL2_le j)
    simpa only [one_mul] using R.le_of_opNorm_le hR (Q k l)
  have hControl (k : Fin 3) (W : List Space → TimeL2 T SpatialL2)
      (hW : ∀ l, ‖W l‖ ≤ ‖Q k l‖) :
      ‖timeSpatialWordControl W b‖ ≤ W₀ ∧ ‖timeSpatialWordControl W n‖ ≤ W₁ := by
    constructor
    · refine (norm_timeSpatialWordControl_le_of_wordNorm W b hQ₀' (fun r hr I =>
        (hW _).trans (hQ₀ k (List.ofFn I) (by simpa only [List.length_ofFn] using hr)))).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hQ₀'
    · exact norm_timeSpatialWordControl_le_of_wordNorm W n hQ₁' (fun r hr I =>
        (hW _).trans (hQ₁ k (List.ofFn I) (by simpa only [List.length_ofFn] using hr)))
  choose U hU₀ hU hUbd using fun i k : Fin 3 => hPair v hv hvSmooth k [i] [i,k]
    (by simp) (by simp) b n hb hbn hMeas hLow A (H i k) (fun j => (hH i k j).1)
    hA₀ hA₁ hA (fun j => (hControl k (H i k j) (hH i k j).2).1)
    (fun j => (hControl k (H i k j) (hH i k j).2).2)
  choose V hV₀ hV hVbd using fun i k : Fin 3 => hPair v hv hvSmooth k [i,i] [i,i,k]
    (by simp) (by simp) b n hb hbn hMeas hLow A (G k) (hG k)
    hA₀ hA₁ hA (fun j => (hControl k (G k j) (hNormG k j)).1)
    (fun j => (hControl k (G k j) (hNormG k j)).2)
  have hProd (i j : Fin 3) (S : List (Fin 3)) (hS : S.length ≤ 2) :
      ∃ P : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂τ, P [] t = scalarCoefficientL2 (hv t j S (hS.trans (by decide))) (Q i [] t)) ∧
        HasTimeL2SpatialWeakDerivativesTo n P ∧
        ∀ L : List (Fin 3), L.length ≤ n → ‖P (L.map axis)‖ ≤ (2:ℝ)^L.length*D*K := by
    have hS' : S.length ≤ 3 := hS.trans (by decide)
    obtain ⟨P,hP,hPRep,hPbd⟩ :=
      hMul (m := n) (n := n) (mA := n+2) (by omega) hb hbn le_rfl (Nat.le_add_right _ _)
        S.reverse (by simp only [List.length_reverse]; omega)
        (by simp only [List.length_reverse]; omega) (fun t => v t j) (A j) (Q i)
        (hvSmooth j) (hMeas j) (fun l hl => hLow j (l++S.reverse.map axis) (by
          simp only [List.length_append,List.length_map,List.length_reverse]; omega)) (hQ i)
        hA₀ hA₁ (hA j)
    have hP₀ : ∀ᵐ t ∂τ, P [] t = scalarCoefficientL2 (hv t j S hS') (Q i [] t) := by
      filter_upwards [hPRep] with t ht
      have hProdRep : (P [] t : Space → ℂ) =ᵐ[volume]
          fun x => spatialCoefficientJet S (v t j) x * Q i [] t x := by
        rw [spatialCoefficientJet_eq_reverse_ordered]
        exact ht
      exact Lp.ext (Filter.EventuallyEq.trans hProdRep
        (scalarCoefficientL2_ae (hv t j S hS') (Q i [] t)).symm)
    have h := hControl i (Q i) (fun _ => le_rfl)
    refine ⟨P,hP₀,hP,fun L hL => (hPbd L hL).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h.1 hA₁)
      (mul_le_mul_of_nonneg_left h.2 hA₀.le)) (by positivity)
  choose P hP₀ hP hPbd using fun i j : Fin 3 => hProd i j [i] (by simp)
  choose S hS₀ hS hSbd using fun i j : Fin 3 => hProd i j [i,j] (by simp)
  choose N hN₀ hN hNbd using fun i j : Fin 3 => exists_besselPair_timeJets_bound
    (show 1 ≤ n by omega) j (P i j) (S i j) (hP i j) ((hS i j).mono (Nat.sub_le _ _))
  choose J hJ₀ hJ hJbd using fun i : Fin 3 => exists_besselGradient_timeL2_wordBound n i (F i) (hF i)
  obtain ⟨YB,hYB₀,hYB,hYBbd⟩ := exists_bessel_timeL2_wordBound n Y hY
  let E (i k : Fin 3) := U i k+U i k+V i k
  let Eₛ (l : List Space) := ∑ i,∑ k,E i k l
  let Nₛ (l : List Space) := ∑ i,∑ j,N i j l
  let Jₛ (l : List Space) := ∑ i,J i l
  let R := YB-Eₛ-Nₛ+Jₛ
  have hE (i k : Fin 3) : HasTimeL2SpatialWeakDerivativesTo (n+1) (E i k) :=
    ((hU i k).add (hU i k)).add (hV i k)
  have hSum (X : Fin 3 → Fin 3 → List Space → TimeL2 T SpatialL2)
      (hX : ∀ i k, HasTimeL2SpatialWeakDerivativesTo (n+1) (X i k)) :
      HasTimeL2SpatialWeakDerivativesTo (n+1) (fun l => ∑ i,∑ k,X i k l) :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ (fun i l => ∑ k,X i k l)
      (fun i _ => HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ (X i) (fun k _ => hX i k))
  have hJₛ : HasTimeL2SpatialWeakDerivativesTo (n+1) Jₛ :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ J (fun i _ => hJ i)
  refine ⟨R,?_,(((hYB.mono (by omega)).sub (hSum E hE)).sub (hSum N hN)).add hJₛ,?_⟩
  · have hSum₀ (X : Fin 3 → Fin 3 → List Space → TimeL2 T SpatialL2) :
        ∀ᵐ t ∂τ, (∑ i,∑ k,X i k []) t = ∑ i,∑ k,X i k [] t := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => ∑ k,X i k []),
        ae_all_iff.mpr (fun i => Lp.coeFn_fun_finsetSum Finset.univ (fun k => X i k []))] with t h₁ h₂
      rw [show (∑ i,∑ k,X i k []) t = ∑ i,(∑ k,X i k []) t from h₁]
      exact Finset.sum_congr rfl fun i _ => h₂ i
    have hE₀ (i k : Fin 3) : ∀ᵐ t ∂τ, E i k [] t = U i k [] t+U i k [] t+V i k [] t := by
      filter_upwards [Lp.coeFn_add (U i k []) (U i k []),
        Lp.coeFn_add (U i k []+U i k []) (V i k [])] with t h₁ h₂
      rw [show E i k [] t = (U i k []+U i k []) t+V i k [] t from h₂,
        show (U i k []+U i k []) t = U i k [] t+U i k [] t from h₁]
    have hJb (i : Fin 3) : ∀ᵐ t ∂τ, J i [] t = besselGradientL2 i (F i [] t) := by
      rw [hJ₀ i]
      exact (besselGradientL2 i).coeFn_compLpL _
    have hYb : ∀ᵐ t ∂τ, YB [] t = besselL2 (Y [] t) := by
      rw [hYB₀]
      exact besselL2.coeFn_compLpL _
    have hGb (k j : Fin 3) : ∀ᵐ t ∂τ, G k j [] t = besselGradientL2 j (Q k [] t) :=
      (besselGradientL2 j).coeFn_compLpL _
    have hHb (i k j : Fin 3) : ∀ᵐ t ∂τ, H i k j [] t = besselHessianL2 j i (Q k [] t) :=
      (besselHessianL2 j i).coeFn_compLpL _
    filter_upwards [Lp.coeFn_add (YB []-Eₛ []-Nₛ []) (Jₛ []),Lp.coeFn_sub (YB []-Eₛ []) (Nₛ []),
      Lp.coeFn_sub (YB []) (Eₛ []),hSum₀ E,hSum₀ N,Lp.coeFn_fun_finsetSum Finset.univ (fun i => J i []),
      hYb,ae_all_iff.mpr hJb,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hE₀ i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hU₀ i)),ae_all_iff.mpr (fun i => ae_all_iff.mpr (hV₀ i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hN₀ i)),ae_all_iff.mpr (fun i => ae_all_iff.mpr (hP₀ i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hS₀ i)),ae_all_iff.mpr (fun k => ae_all_iff.mpr (hGb k)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => ae_all_iff.mpr (hHb i k)))]
      with t h₀ h₁ h₂ hEs hNs hJs hy hj he hu hv' hn hp hs hg hh
    change (YB []-Eₛ []-Nₛ []+Jₛ []) t = _
    rw [show (YB []-Eₛ []-Nₛ []+Jₛ []) t = (YB []-Eₛ []-Nₛ []) t+(Jₛ []) t from h₀,
      show (YB []-Eₛ []-Nₛ []) t = (YB []-Eₛ []) t-(Nₛ []) t from h₁,
      show (YB []-Eₛ []) t = YB [] t-(Eₛ []) t from h₂]
    simp only [finiteDivergenceBesselRemainderL2,Eₛ,Nₛ,Jₛ,hEs,hNs,hJs,hy,hj,he,hu,hv',hn,hp,hs,hg,hh,
      two_smul]
  · intro I hI
    let l := I.map axis
    let L := I.drop (I.length-n)
    let L' := I.drop (I.length-(n-1))
    have hL : L.length ≤ n := by simp only [L,List.length_drop]; omega
    have hL' : L'.length ≤ n := by simp only [L',List.length_drop]; omega
    let C₀ := (2:ℝ)^(n+1)
    have hPow (m : ℕ) (hm : m ≤ n+1) : (2:ℝ)^m ≤ C₀ :=
      pow_le_pow_right₀ (by norm_num) hm
    have hUb (i k : Fin 3) : ‖U i k l‖ ≤ C₀*C*K :=
      (hUbd i k I hI).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hPow _ hI) hC.le) hK)
    have hVb (i k : Fin 3) : ‖V i k l‖ ≤ C₀*C*K :=
      (hVbd i k I hI).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hPow _ hI) hC.le) hK)
    have hNb (i j : Fin 3) : ‖N i j l‖ ≤ 6*(C₀*D*K) := by
      have hP' := (hPbd i j L hL).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hPow _ (hL.trans (Nat.le_succ n))) hD.le) hK)
      have hS' := (hSbd i j L' hL').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hPow _ (hL'.trans (Nat.le_succ n))) hD.le) hK)
      exact (hNbd i j I hI).trans (by linarith only [hP',hS'])
    have hSumNorm (X : Fin 3 → Fin 3 → TimeL2 T SpatialL2) (B : ℝ)
        (hX : ∀ i k, ‖X i k‖ ≤ B) : ‖∑ i,∑ k,X i k‖ ≤ 9*B := by
      calc
        _ ≤ ∑ i : Fin 3,∑ k : Fin 3,‖X i k‖ := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ _i : Fin 3,∑ _k : Fin 3,B :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hX i k
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          ring
    have hEs : ‖Eₛ l‖ ≤ 27*(C₀*C*K) := by
      have h := hSumNorm (fun i k => E i k l) (3*(C₀*C*K)) fun i k => by
        change ‖U i k l+U i k l+V i k l‖ ≤ _
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (by linarith only [hUb i k,hVb i k])
      exact h.trans_eq (by ring)
    have hNs : ‖Nₛ l‖ ≤ 54*(C₀*D*K) :=
      (hSumNorm (fun i j => N i j l) (6*(C₀*D*K)) hNb).trans_eq (by ring)
    have hY' : ‖YB l‖ ≤ 3*M := by
      refine (hYBbd I).trans (mul_le_mul bessel_coordinate_bound_le_three ?_ (norm_nonneg _) (by norm_num))
      exact (le_add_of_nonneg_right (norm_nonneg (F 0 (L.map axis)))).trans (hYF 0 L hL)
    have hJ' (i : Fin 3) : ‖J i l‖ ≤ 3*M := by
      refine (hJbd i I hI).trans (mul_le_mul (besselGradient_coordinate_bound_le_three i) ?_
        (norm_nonneg _) (by norm_num))
      exact (le_add_of_nonneg_left (norm_nonneg (Y (L.map axis)))).trans (hYF i L hL)
    have hJs : ‖Jₛ l‖ ≤ 9*M := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hJ' i).trans_eq ?_)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring
    change ‖YB l-Eₛ l-Nₛ l+Jₛ l‖ ≤ _
    calc
      _ ≤ ‖YB l‖+‖Eₛ l‖+‖Nₛ l‖+‖Jₛ l‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ 12*M+27*(C₀*C*K)+54*(C₀*D*K) := by linarith only [hY',hEs,hNs,hJs]
      _ = _ := by dsimp only [K,W₀,W₁,C₀]; ring

end ChaplyginBlowup.Sobolev

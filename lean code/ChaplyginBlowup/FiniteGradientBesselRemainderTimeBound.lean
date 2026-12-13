import ChaplyginBlowup.FiniteBesselTransportProductTime
import ChaplyginBlowup.AcousticBesselTimeBounds

/-! Quantitative estimate of the gradient Bessel component of the
ordinary Jacobi source, with the pressure remainder and acoustic
input fields separated at their original orders. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 35000000 in
theorem exists_finite_gradientBesselRemainder_timeJets_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
      (hvSmooth : ∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (v t j))
      (d : Fin 3) (b n : ℕ), 5 ≤ b → b ≤ n →
      (∀ j l, AEStronglyMeasurable
        (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) →
      (∀ j (l : List Space), l.length ≤ n →
        MemLp (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2) ⊤
          ((timeMeasure T).prod (volume : Measure Space))) →
      ∀ (A : Fin 3 → ℝ → List Space → SpatialL2) (Z R Q : List Space → TimeL2 T SpatialL2),
      HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n R →
      HasTimeL2SpatialWeakDerivativesTo n Q →
      ∀ {A₀ A₁ Z₀ Z₁ M : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ j, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ n+2 →
          (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
        HasSpatialWeakDerivativesTo (n+2) (A j t) ∧
        (∀ r ≤ b, spatialWordMaximum (A j t) r ≤ A₀) ∧
        (∀ r ≤ n+2, spatialWordMaximum (A j t) r ≤ A₁)) →
      (∀ I : List (Fin 3), I.length ≤ b → ‖Z (I.map axis)‖ ≤ Z₀) →
      (∀ I : List (Fin 3), I.length ≤ n → ‖Z (I.map axis)‖ ≤ Z₁) →
      (∀ I : List (Fin 3), I.length ≤ n → ‖R (I.map axis)‖+‖Q (I.map axis)‖ ≤ M) →
      ∃ V : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂timeMeasure T, V [] t = finiteGradientBesselRemainderL2 (hv t) (Z [] t) (R [] t)
          (fun _ => Q [] t) d) ∧
        HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
        ∀ I : List (Fin 3), I.length ≤ n+1 →
          ‖V (I.map axis)‖ ≤ 6*M+C*(2:ℝ)^(n+1)*(3:ℝ)^(n+3)*(A₁*Z₀+A₀*Z₁) := by
  obtain ⟨C,hC,hMul⟩ := exists_finiteBesselTransportProduct_timeJets_bound
  refine ⟨28*C,by positivity,?_⟩
  intro T v hv hvSmooth d b n hb hbn hMeas hLow A Z R Q hZ hR hQ A₀ A₁ Z₀ Z₁ M hA₀ hA₁ hA
    hZ₀ hZ₁ hRQ
  let τ := timeMeasure T
  let D := (3:ℝ)^(n+3)
  have hZ₀' : 0 ≤ Z₀ := (norm_nonneg _).trans (hZ₀ [] (by simp))
  have hZ₁' : 0 ≤ Z₁ := (norm_nonneg _).trans (hZ₁ [] (by simp))
  choose G hG₀ hG hGN using fun i : Fin 3 => exists_besselGradient_timeL2_wordBound n i Z hZ
  let H (i j : Fin 3) (l : List Space) := (besselHessianL2 j i).compLpL 2 τ (Z l)
  have hH (i j : Fin 3) := besselHessian_timeL2_bounds n j i Z hZ
  have hControl (U : List Space → TimeL2 T SpatialL2) {k : ℕ} {L : ℝ}
      (hk : k ≤ n+1) (hL : 0 ≤ L)
      (hU : ∀ I : List (Fin 3), I.length ≤ k → ‖U (I.map axis)‖ ≤ 3*L) :
      ‖timeSpatialWordControl U k‖ ≤ D*L := by
    have hFirst := norm_timeSpatialWordControl_le_of_wordNorm U k (by positivity : 0 ≤ 3*L)
      (fun j hj p => hU (List.ofFn p) (by simpa only [List.length_ofFn] using hj))
    refine hFirst.trans ?_
    rw [← mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hL
  have hGControl (i : Fin 3) {k : ℕ} {L : ℝ} (hk : k ≤ n+1) (hL : 0 ≤ L)
      (h : ∀ I : List (Fin 3), I.length ≤ k → I.length ≤ n → ‖Z (I.map axis)‖ ≤ L) :
      ‖timeSpatialWordControl (G i) k‖ ≤ D*L := by
    apply hControl _ hk hL
    intro I hI
    let J := I.drop (I.length-n)
    have hJ : J.length ≤ k ∧ J.length ≤ n := by simp only [J,List.length_drop]; omega
    exact (hGN i I (hI.trans hk)).trans (mul_le_mul
      (besselGradient_coordinate_bound_le_three i) (h J hJ.1 hJ.2) (norm_nonneg _) (by norm_num))
  have hHControl (i j : Fin 3) {k : ℕ} {L : ℝ} (hk : k ≤ n) (hL : 0 ≤ L)
      (h : ∀ I : List (Fin 3), I.length ≤ k → ‖Z (I.map axis)‖ ≤ L) :
      ‖timeSpatialWordControl (H i j) k‖ ≤ D*L := by
    apply hControl _ (hk.trans (Nat.le_succ n)) hL
    intro I hI
    exact ((hH i j).2 _).trans ((h I hI).trans (by linarith only [hL]))
  have hProduct (S : List (Fin 3)) (hS : S.length ≤ 2) (m : ℕ) (hbm : b ≤ m)
      (hm : m ≤ n+1) (hs : m+S.length ≤ n+2)
      (U : Fin 3 → List Space → TimeL2 T SpatialL2) (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (U j))
      (h₀ : ∀ j, ‖timeSpatialWordControl (U j) b‖ ≤ D*Z₀)
      (h₁ : ∀ j, ‖timeSpatialWordControl (U j) m‖ ≤ D*Z₁) :
      ∃ W : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂τ, W [] t = finiteBesselTransportProduct (hv t) S (hS.trans (by decide))
          (fun j => U j [] t)) ∧
        HasTimeL2SpatialWeakDerivativesTo m W ∧
        ∀ I : List (Fin 3), I.length ≤ m →
          ‖W (I.map axis)‖ ≤ (2:ℝ)^(n+1)*C*D*(A₁*Z₀+A₀*Z₁) := by
    obtain ⟨W,hW₀,hW,hWbd⟩ :=
      hMul (m := m) (n := m) (mA := n+2) (by omega) hb hbm le_rfl (by omega)
        S (hS.trans (by decide)) (by omega) hs v hv hvSmooth hMeas
        (fun j l hl => hLow j l (by omega)) A U hU hA₀ hA₁ hA h₀ h₁
    refine ⟨W,hW₀,hW,?_⟩
    intro I hI
    calc
      _ ≤ (2:ℝ)^I.length*C*(A₁*(D*Z₀)+A₀*(D*Z₁)) := hWbd I hI
      _ ≤ (2:ℝ)^(n+1)*C*(A₁*(D*Z₀)+A₀*(D*Z₁)) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hI.trans hm)) hC.le
        · positivity
      _ = _ := by ring
  obtain ⟨P,hP₀,hP,hPbd⟩ := hProduct [d] (by simp) (n+1) (by omega) le_rfl (by simp <;> omega)
    G hG (fun j => hGControl j (by omega) hZ₀' (fun I hI _ => hZ₀ I hI))
    (fun j => hGControl j le_rfl hZ₁' (fun I _ hI => hZ₁ I hI))
  choose X hX₀ hX hXbd using fun i : Fin 3 => hProduct [i] (by simp) n hbn (Nat.le_succ n)
    (by simp <;> omega) (H i) (fun j => (hH i j).1)
    (fun j => hHControl i j hbn hZ₀' hZ₀) (fun j => hHControl i j le_rfl hZ₁' hZ₁)
  choose Y hY₀ hY hYbd using fun i : Fin 3 => hProduct [i,i] (by simp) n hbn (Nat.le_succ n)
    (by simp) G (fun j => (hG j).mono (Nat.le_succ n))
    (fun j => hGControl j (by omega) hZ₀' (fun I hI _ => hZ₀ I hI))
    (fun j => hGControl j (Nat.le_succ n) hZ₁' (fun I _ hI => hZ₁ I hI))
  let E (i : Fin 3) := X i+X i+Y i
  let Eₛ (l : List Space) := ∑ i,E i l
  let W := R-Eₛ
  have hE (i : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (E i) := ((hX i).add (hX i)).add (hY i)
  have hW : HasTimeL2SpatialWeakDerivativesTo n W :=
    hR.sub (HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ E (fun i _ => hE i))
  obtain ⟨S,hS₀,hS,hSbd⟩ := exists_besselGradient_timeL2_wordBound n d W hW
  obtain ⟨Qb,hQb₀,hQb,hQbbd⟩ := exists_bessel_timeL2_wordBound n Q hQ
  let V := Qb-P+S
  refine ⟨V,?_,((hQb.mono (by omega)).sub hP).add hS,?_⟩
  · have hGb (i : Fin 3) : ∀ᵐ t ∂τ, G i [] t = besselGradientL2 i (Z [] t) := by
      rw [hG₀ i]
      exact (besselGradientL2 i).coeFn_compLpL _
    have hHb (i j : Fin 3) : ∀ᵐ t ∂τ, H i j [] t = besselHessianL2 j i (Z [] t) :=
      (besselHessianL2 j i).coeFn_compLpL _
    have hEb (i : Fin 3) : ∀ᵐ t ∂τ, E i [] t = X i [] t+X i [] t+Y i [] t := by
      filter_upwards [Lp.coeFn_add (X i []) (X i []),Lp.coeFn_add (X i []+X i []) (Y i [])] with t h₁ h₂
      change (X i []+X i []+Y i []) t = _
      rw [show (X i []+X i []+Y i []) t = (X i []+X i []) t+Y i [] t from h₂,
        show (X i []+X i []) t = X i [] t+X i [] t from h₁]
    have hSb : ∀ᵐ t ∂τ, S [] t = besselGradientL2 d (W [] t) := by
      rw [hS₀]
      exact (besselGradientL2 d).coeFn_compLpL _
    have hQb' : ∀ᵐ t ∂τ, Qb [] t = besselL2 (Q [] t) := by
      rw [hQb₀]
      exact besselL2.coeFn_compLpL _
    filter_upwards [hSb,hQb',hP₀,Lp.coeFn_sub (R []) (Eₛ []),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => E i []),ae_all_iff.mpr hEb,
      ae_all_iff.mpr hX₀,ae_all_iff.mpr hY₀,ae_all_iff.mpr hGb,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hHb i)),
      Lp.coeFn_sub (Qb []) (P []),Lp.coeFn_add (Qb []-P []) (S [])]
      with t hs hq hp hw he hes hx hy hg hh hSub hAdd
    change (Qb []-P []+S []) t = _
    rw [show (Qb []-P []+S []) t = (Qb []-P []) t+S [] t from hAdd,
      show (Qb []-P []) t = Qb [] t-P [] t from hSub,hs,
      show W [] t = R [] t-Eₛ [] t from hw,show Eₛ [] t = ∑ i,E i [] t from he]
    simp only [finiteGradientBesselRemainderL2,hq,hp,hes,hx,hy,hg,hh,two_smul]
  · intro I hI
    let J := I.drop (I.length-n)
    let B := (2:ℝ)^(n+1)*C*D*(A₁*Z₀+A₀*Z₁)
    have hJ : J.length ≤ n := by simp only [J,List.length_drop]; omega
    have hEs : ‖Eₛ (J.map axis)‖ ≤ 9*B := by
      calc
        _ ≤ ∑ i,‖E i (J.map axis)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 3,3*B := by
          apply Finset.sum_le_sum
          intro i _
          change ‖X i (J.map axis)+X i (J.map axis)+Y i (J.map axis)‖ ≤ _
          exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
            (by linarith only [hXbd i J hJ,hYbd i J hJ])
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          ring
    have hS' : ‖S (I.map axis)‖ ≤ 3*(‖R (J.map axis)‖+9*B) := by
      refine (hSbd I hI).trans (mul_le_mul (besselGradient_coordinate_bound_le_three d) ?_
        (norm_nonneg _) (by norm_num))
      change ‖R (J.map axis)-Eₛ (J.map axis)‖ ≤ ‖R (J.map axis)‖+9*B
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hEs)
    have hQ' : ‖Qb (I.map axis)‖ ≤ 3*‖Q (J.map axis)‖ := (hQbbd I).trans
      (mul_le_mul_of_nonneg_right bessel_coordinate_bound_le_three (norm_nonneg _))
    have hP' : ‖P (I.map axis)‖ ≤ B := hPbd I hI
    have hRQ' := hRQ J hJ
    change ‖Qb (I.map axis)-P (I.map axis)+S (I.map axis)‖ ≤ _
    calc
      _ ≤ ‖Qb (I.map axis)‖+‖P (I.map axis)‖+‖S (I.map axis)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 6*M+28*B := by
        have hM : 0 ≤ M := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hRQ'
        linarith only [hS',hQ',hP',hRQ',hM]
      _ = _ := by dsimp only [B,D]; ring

end ChaplyginBlowup.Sobolev

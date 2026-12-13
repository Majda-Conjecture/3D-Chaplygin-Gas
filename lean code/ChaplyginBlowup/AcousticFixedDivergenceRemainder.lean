import ChaplyginBlowup.AcousticBesselBaseOrder
import ChaplyginBlowup.AcousticFiniteComplexTimeProduct
import ChaplyginBlowup.AcousticFixedBesselTime

/-! The divergence part of the original regular Jacobi source at the
fixed orders. The third velocity derivative occurs inside `J_Bes`. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 34000000 in
theorem exists_fixed_finiteDivergenceBesselRemainder_timeJets {T C M : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (v : Icc (0:ℝ) T → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
    (hSmooth : ∀ t j, ContDiff ℝ ∞ (v t j))
    (hJets : ∀ j, HasContinuousBoundedSpatialDerivativesTo (n+3) (fun t => v t j))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCap : ∀ j (w : List (Fin 3)), w.length ≤ n+3 → ∀ t x, ‖orderedDerivative (w.map axis) (v t j) x‖ ≤ C)
    (Y : List Space → TimeL2 T SpatialL2) (Q F : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hY : HasTimeL2SpatialWeakDerivativesTo n Y)
    (hQ : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (Q j)) (hF : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (F j))
    (hYnorm : ∀ w : List (Fin 3), w.length ≤ n → ‖Y (w.map axis)‖ ≤ M)
    (hQnorm : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖Q j (w.map axis)‖ ≤ M)
    (hFnorm : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖F j (w.map axis)‖ ≤ M) :
    let L := (2:ℝ)^(n+1)*(3:ℝ)^(n+3)
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        V [] t = finiteDivergenceBesselRemainderL2 (hv s) (Y [] t) (fun j => Q j [] t) (fun j => F j [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 → ‖V (w.map axis)‖ ≤ 12*M+324*L*(C*M) := by
  intro L
  let τ := timeMeasure T
  let s := projIcc 0 T hT
  have hCost (w : List (Fin 3)) (hw : w.length ≤ n) : (2:ℝ)^w.length*(3:ℝ)^(w.length+2) ≤ L :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) (hw.trans (Nat.le_succ n)))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have hAdvection (I : List (Fin 3)) (hI : I.length ≤ 3) (U : Fin 3 → List Space → TimeL2 T SpatialL2)
      (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j)) {D : ℝ} (hD : 0 ≤ D)
      (hNorm : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖U j (w.map axis)‖ ≤ D) :
      ∃ V : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂τ, V [] t = finiteBesselTransportProduct (hv (s t)) I hI (fun j => U j [] t)) ∧
        HasTimeL2SpatialWeakDerivativesTo n V ∧
        ∀ w : List (Fin 3), w.length ≤ n → ‖V (w.map axis)‖ ≤ L*(C*D) := by
    obtain ⟨V,hV₀,hV,hVnorm⟩ := exists_finiteBesselTransportProduct_timeJets_of_finiteTrace hT n v hv hSmooth I hI
      (fun j l hl => hJets j l (by omega)) U hU hC hD
      (fun j w hw => hCap j w (by omega)) hNorm
    exact ⟨V,hV₀,hV,fun w hw => (hVnorm w hw).trans
      (mul_le_mul_of_nonneg_right (hCost w hw) (mul_nonneg hC hD))⟩
  have hCorrection (k : Fin 3) (I J : List (Fin 3)) (hI : I.length ≤ 3) (hJ : J.length ≤ 3)
      (U : Fin 3 → List Space → TimeL2 T SpatialL2) (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j))
      {D : ℝ} (hD : 0 ≤ D) (hNorm : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖U j (w.map axis)‖ ≤ D) :
      ∃ V : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂τ, V [] t = besselGradientL2 k
          (finiteBesselTransportProduct (hv (s t)) I hI (fun j => U j [] t))-
          besselL2 (finiteBesselTransportProduct (hv (s t)) J hJ (fun j => U j [] t))) ∧
        HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
        ∀ w : List (Fin 3), w.length ≤ n+1 → ‖V (w.map axis)‖ ≤ 6*L*(C*D) := by
    obtain ⟨P,hP₀,hP,hPnorm⟩ := hAdvection I hI U hU hD hNorm
    obtain ⟨Q',hQ₀,hQ',hQnorm'⟩ := hAdvection J hJ U hU hD hNorm
    obtain ⟨V,hV₀,hV,hNorm'⟩ := exists_besselPair_timeJets_uniform_wordBound n k P Q' hP hQ' hPnorm hQnorm'
    refine ⟨V,?_,hV,fun w hw => (hNorm' w hw).trans_eq (by ring)⟩
    filter_upwards [hV₀,hP₀,hQ₀] with t hv₀ hp hq
    rw [hv₀,hp,hq]
  choose G hG₀ hG hGnorm using fun k j => exists_besselGradient_timeL2_uniformWordBound n j (Q k) (hQ k) (hQnorm k)
  let H (i k j : Fin 3) (l : List Space) := (besselHessianL2 j i).compLpL 2 τ (Q k l)
  have hH (i k j : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (H i k j) :=
    (besselHessian_timeL2_bounds n j i (Q k) (hQ k)).1
  have hHnorm (i k j : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ n) : ‖H i k j (w.map axis)‖ ≤ M :=
    ((besselHessian_timeL2_bounds n j i (Q k) (hQ k)).2 _).trans (hQnorm k w hw)
  have hH₀ (i k j : Fin 3) : ∀ᵐ t ∂τ, H i k j [] t = besselHessianL2 j i (Q k [] t) :=
    (besselHessianL2 j i).coeFn_compLpL _
  choose A hA₀ hA hAnorm using fun i k : Fin 3 => hCorrection k [i] [i,k] (by simp) (by simp) (H i k)
    (hH i k) hM (hHnorm i k)
  choose B hB₀ hB hBnorm using fun i k : Fin 3 => hCorrection k [i,i] [i,i,k] (by simp) (by simp) (G k)
    (fun j => (hG k j).mono (Nat.le_succ n)) (by positivity : 0 ≤ 3*M)
    (fun j w hw => hGnorm k j w (hw.trans (Nat.le_succ n)))
  have hComponent (i j : Fin 3) (I : List (Fin 3)) (hI : I.length ≤ 3) :
      ∃ V : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂τ, V [] t = scalarCoefficientL2 (hv (s t) j I hI) (Q i [] t)) ∧
        HasTimeL2SpatialWeakDerivativesTo n V ∧
        ∀ w : List (Fin 3), w.length ≤ n → ‖V (w.map axis)‖ ≤ L*(C*M) := by
    obtain ⟨V,hV₀,hV,hVnorm⟩ := exists_shiftedComplexCoefficient_timeJets_of_finiteTrace hT n
      (fun t => v t j) (fun t => hSmooth t j) I (fun l hl => hJets j l (by omega))
      (fun t => (hv t j I hI)) (Q i) (hQ i) hC hM (fun w hw => hCap j w (by omega)) (hQnorm i)
    refine ⟨V,hV₀,hV,fun w hw => (hVnorm w hw).trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega : w.length+1 ≤ w.length+2)) (by positivity)).trans (hCost w hw))
      (mul_nonneg hC hM)
  choose P hP₀ hP hPnorm using fun i j : Fin 3 => hComponent i j [i] (by simp)
  choose S hS₀ hS hSnorm using fun i j : Fin 3 => hComponent i j [i,j] (by simp)
  choose D hD₀ hD hDnorm using fun i j : Fin 3 => exists_besselPair_timeJets_uniform_wordBound n j
    (P i j) (S i j) (hP i j) (hS i j) (hPnorm i j) (hSnorm i j)
  choose J hJ₀ hJ hJnorm using fun i => exists_besselGradient_timeL2_uniformWordBound n i (F i) (hF i) (hFnorm i)
  obtain ⟨YB,hYB₀,hYB,hYBnorm⟩ := exists_bessel_timeL2_uniformWordBound n Y hY hYnorm
  let E (i k : Fin 3) := A i k+A i k+B i k
  let Eₛ (l : List Space) := ∑ i,∑ k,E i k l
  let Dₛ (l : List Space) := ∑ i,∑ j,D i j l
  let Jₛ (l : List Space) := ∑ i,J i l
  let V := YB-Eₛ-Dₛ+Jₛ
  have hE (i k : Fin 3) : HasTimeL2SpatialWeakDerivativesTo (n+1) (E i k) := ((hA i k).add (hA i k)).add (hB i k)
  have hSum (U : Fin 3 → Fin 3 → List Space → TimeL2 T SpatialL2)
      (hU : ∀ i k, HasTimeL2SpatialWeakDerivativesTo (n+1) (U i k)) :
      HasTimeL2SpatialWeakDerivativesTo (n+1) (fun l => ∑ i,∑ k,U i k l) :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum univ _ fun i _ =>
      HasTimeL2SpatialWeakDerivativesTo.finsetSum univ (U i) (fun k _ => hU i k)
  have hJs : HasTimeL2SpatialWeakDerivativesTo (n+1) Jₛ :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum univ J (fun i _ => hJ i)
  refine ⟨V,?_,(((hYB.mono (by omega)).sub (hSum E hE)).sub (hSum D hD)).add hJs,?_⟩
  · have hSum₀ (U : Fin 3 → Fin 3 → List Space → TimeL2 T SpatialL2) :
        ∀ᵐ t ∂τ, (∑ i,∑ k,U i k []) t = ∑ i,∑ k,U i k [] t := by
      filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i => ∑ k,U i k []),
        ae_all_iff.mpr (fun i => Lp.coeFn_fun_finsetSum univ (fun k => U i k []))] with t h₁ h₂
      rw [show (∑ i,∑ k,U i k []) t = ∑ i,(∑ k,U i k []) t from h₁]
      exact Finset.sum_congr rfl fun i _ => h₂ i
    have hE₀ (i k : Fin 3) : ∀ᵐ t ∂τ, E i k [] t = A i k [] t+A i k [] t+B i k [] t := by
      filter_upwards [Lp.coeFn_add (A i k []) (A i k []),Lp.coeFn_add (A i k []+A i k []) (B i k [])] with t h₁ h₂
      rw [show E i k [] t = (A i k []+A i k []) t+B i k [] t from h₂,
        show (A i k []+A i k []) t = A i k [] t+A i k [] t from h₁]
    filter_upwards [Lp.coeFn_add (YB []-Eₛ []-Dₛ []) (Jₛ []),Lp.coeFn_sub (YB []-Eₛ []) (Dₛ []),
      Lp.coeFn_sub (YB []) (Eₛ []),hSum₀ E,hSum₀ D,Lp.coeFn_fun_finsetSum univ (fun i => J i []),
      hYB₀,ae_all_iff.mpr hJ₀,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hE₀ i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA₀ i)),ae_all_iff.mpr (fun i => ae_all_iff.mpr (hB₀ i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hD₀ i)),ae_all_iff.mpr (fun i => ae_all_iff.mpr (hP₀ i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hS₀ i)),ae_all_iff.mpr (fun k => ae_all_iff.mpr (hG₀ k)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => ae_all_iff.mpr (hH₀ i k)))]
      with t h₀ h₁ h₂ hEs hDs hJs₀ hy hj he ha hb hd hp hs hg hh
    change (YB []-Eₛ []-Dₛ []+Jₛ []) t = finiteDivergenceBesselRemainderL2 (hv (s t))
      (Y [] t) (fun j => Q j [] t) (fun j => F j [] t)
    rw [show (YB []-Eₛ []-Dₛ []+Jₛ []) t = (YB []-Eₛ []-Dₛ []) t+(Jₛ []) t from h₀,
      show (YB []-Eₛ []-Dₛ []) t = (YB []-Eₛ []) t-(Dₛ []) t from h₁,
      show (YB []-Eₛ []) t = YB [] t-(Eₛ []) t from h₂]
    simp only [finiteDivergenceBesselRemainderL2,Eₛ,Dₛ,Jₛ,hEs,hDs,hJs₀,hy,hj,he,ha,hb,hd,hp,hs,hg,hh,
      scalarCoefficientL2,spatialCoefficientJet,two_smul]
  · intro w hw
    let l := w.map axis
    have hEword (i k : Fin 3) : ‖E i k l‖ ≤ 30*L*(C*M) :=
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (hAnorm i k w hw) (hAnorm i k w hw))) (hBnorm i k w hw))).trans_eq (by ring)
    have hDword (i j : Fin 3) : ‖D i j l‖ ≤ 6*L*(C*M) := (hDnorm i j w hw).trans_eq (by ring)
    have hSumWord (U : Fin 3 → Fin 3 → TimeL2 T SpatialL2) {K : ℝ} (hU : ∀ i j, ‖U i j‖ ≤ K) :
        ‖∑ i,∑ j,U i j‖ ≤ 9*K := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hU i j))).trans_eq ?_
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    have hJword : ‖Jₛ l‖ ≤ 9*M := by
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hJnorm j w hw)).trans_eq
        (by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring)
    change ‖YB l-Eₛ l-Dₛ l+Jₛ l‖ ≤ _
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hYBnorm w) (hSumWord (fun i k => E i k l) hEword)))
      (hSumWord (fun i j => D i j l) hDword))) hJword)).trans_eq (by ring)

set_option maxHeartbeats 34000000 in
theorem exists_fixed_divergenceBesselRemainder_timeJets {T C M : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (v : Icc (0:ℝ) T → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hSmooth : ∀ t j, ContDiff ℝ ∞ (v t j))
    (hJets : ∀ j, HasContinuousBoundedSpatialDerivativesTo (n+3) (fun t => v t j))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCap : ∀ j (w : List (Fin 3)), w.length ≤ n+3 → ∀ t x, ‖orderedDerivative (w.map axis) (v t j) x‖ ≤ C)
    (Y : List Space → TimeL2 T SpatialL2) (Q F : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hY : HasTimeL2SpatialWeakDerivativesTo n Y)
    (hQ : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (Q j)) (hF : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (F j))
    (hYnorm : ∀ w : List (Fin 3), w.length ≤ n → ‖Y (w.map axis)‖ ≤ M)
    (hQnorm : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖Q j (w.map axis)‖ ≤ M)
    (hFnorm : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖F j (w.map axis)‖ ≤ M) :
    let L := (2:ℝ)^(n+1)*(3:ℝ)^(n+3)
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        V [] t = divergenceBesselRemainderL2 (v s) (hv s) (Y [] t) (fun j => Q j [] t) (fun j => F j [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 → ‖V (w.map axis)‖ ≤ 12*M+324*L*(C*M) := by
  exact exists_fixed_finiteDivergenceBesselRemainder_timeJets hT n v
    (fun t j I hI => (hv t j I hI).2) hSmooth hJets hC hM hCap Y Q F hY hQ hF hYnorm hQnorm hFnorm

end ChaplyginBlowup.Sobolev

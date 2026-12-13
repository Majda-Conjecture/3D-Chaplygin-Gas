import ChaplyginBlowup.AcousticFiniteComplexTimeProduct
import ChaplyginBlowup.AcousticFixedBesselTime

/-! The gradient part of the original regular Jacobi source gains one
spatial order from the preceding fields at every fixed order. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 26500000 in
theorem exists_fixed_finiteGradientBesselRemainder_timeJets {T C M : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (v : Icc (0:ℝ) T → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
    (hSmooth : ∀ t j, ContDiff ℝ ∞ (v t j)) (i : Fin 3)
    (hJets : ∀ j, HasContinuousBoundedSpatialDerivativesTo (n+2) (fun t => v t j))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCap : ∀ j (w : List (Fin 3)), w.length ≤ n+2 → ∀ t x, ‖orderedDerivative (w.map axis) (v t j) x‖ ≤ C)
    (Z R : List Space → TimeL2 T SpatialL2) (Q : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hZ : HasTimeL2SpatialWeakDerivativesTo n Z) (hR : HasTimeL2SpatialWeakDerivativesTo n R)
    (hQ : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (Q j))
    (hZnorm : ∀ w : List (Fin 3), w.length ≤ n → ‖Z (w.map axis)‖ ≤ M)
    (hRnorm : ∀ w : List (Fin 3), w.length ≤ n → ‖R (w.map axis)‖ ≤ M)
    (hQnorm : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖Q j (w.map axis)‖ ≤ M) :
    let L := (2:ℝ)^(n+1)*(3:ℝ)^(n+3)
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        V [] t = finiteGradientBesselRemainderL2 (hv s) (Z [] t) (R [] t) (fun j => Q j [] t) i) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 → ‖V (w.map axis)‖ ≤ 6*M+48*L*(C*M) := by
  intro L
  let τ := timeMeasure T
  let s := projIcc 0 T hT
  have hAdvection (m : ℕ) (hm : m ≤ n+1) (I : List (Fin 3)) (hI : I.length ≤ 3)
      (hOrder : m+I.length ≤ n+2) (U : Fin 3 → List Space → TimeL2 T SpatialL2)
      (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (U j)) {D : ℝ} (hD : 0 ≤ D)
      (hNorm : ∀ j (w : List (Fin 3)), w.length ≤ m → ‖U j (w.map axis)‖ ≤ D) :
      ∃ A : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂τ, A [] t = finiteBesselTransportProduct (hv (s t)) I hI (fun j => U j [] t)) ∧
        HasTimeL2SpatialWeakDerivativesTo m A ∧
        ∀ w : List (Fin 3), w.length ≤ m → ‖A (w.map axis)‖ ≤ L*(C*D) := by
    obtain ⟨A,hA₀,hA,hAword⟩ := exists_finiteBesselTransportProduct_timeJets_of_finiteTrace hT m v hv hSmooth I hI
      (fun j l hl => hJets j l (hl.trans hOrder)) U hU hC hD
      (fun j w hw => hCap j w (hw.trans hOrder)) hNorm
    refine ⟨A,hA₀,hA,fun w hw => (hAword w hw).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC hD)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (hw.trans hm))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  choose G hG₀ hG hGnorm using fun j => exists_besselGradient_timeL2_uniformWordBound n j Z hZ hZnorm
  obtain ⟨Qb,hQb₀,hQb,hQbnorm⟩ := exists_bessel_timeL2_uniformWordBound n (Q i) (hQ i) (hQnorm i)
  let H (d j : Fin 3) (l : List Space) := (besselHessianL2 j d).compLpL 2 τ (Z l)
  have hH (d j : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (H d j) := (besselHessian_timeL2_bounds n j d Z hZ).1
  have hHnorm (d j : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ n) : ‖H d j (w.map axis)‖ ≤ M :=
    ((besselHessian_timeL2_bounds n j d Z hZ).2 _).trans (hZnorm w hw)
  have hH₀ (d j : Fin 3) : ∀ᵐ t ∂τ, H d j [] t = besselHessianL2 j d (Z [] t) :=
    (besselHessianL2 j d).coeFn_compLpL _
  have hGsmall (j : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (G j) := (hG j).mono (Nat.le_succ n)
  have hSmall (j : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ n) : ‖G j (w.map axis)‖ ≤ 3*M :=
    hGnorm j w (hw.trans (Nat.le_succ n))
  obtain ⟨P,hP₀,hP,hPnorm⟩ := hAdvection (n+1) le_rfl [i] (by simp) (by simp) G hG
    (by positivity : 0 ≤ 3*M) hGnorm
  choose A hA₀ hA hAnorm using fun d : Fin 3 => hAdvection n (Nat.le_succ n) [d] (by simp)
    (by simp) (H d) (hH d) hM (hHnorm d)
  choose B hB₀ hB hBnorm using fun d : Fin 3 => hAdvection n (Nat.le_succ n) [d,d] (by simp)
    (by simp) G hGsmall (by positivity : 0 ≤ 3*M) hSmall
  let E (d : Fin 3) (l : List Space) := A d l+A d l+B d l
  let R' (l : List Space) := R l-∑ d,E d l
  have hE (d : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (E d) := ((hA d).add (hA d)).add (hB d)
  have hR' : HasTimeL2SpatialWeakDerivativesTo n R' :=
    hR.sub (HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ E (fun d _ => hE d))
  have hR'word (w : List (Fin 3)) (hw : w.length ≤ n) : ‖R' (w.map axis)‖ ≤ M+15*L*(C*M) := by
    let l := w.map axis
    have hTerm (d : Fin 3) : ‖E d l‖ ≤ 5*(L*(C*M)) := by
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (hAnorm d w hw) (hAnorm d w hw))) (hBnorm d w hw))).trans_eq (by ring)
    change ‖R l-∑ d,E d l‖ ≤ _
    refine ((norm_sub_le _ _).trans (add_le_add (hRnorm w hw)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => hTerm d)))).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  obtain ⟨K,hK₀,hK,hKnorm⟩ := exists_besselGradient_timeL2_uniformWordBound n i R' hR' hR'word
  let V := Qb-P+K
  refine ⟨V,?_,((hQb.mono (by omega)).sub hP).add hK,?_⟩
  · have hEs (d : Fin 3) : ∀ᵐ t ∂τ, E d [] t =
        (2:ℂ) • finiteBesselTransportProduct (hv (s t)) [d] (by simp)
          (fun j => besselHessianL2 j d (Z [] t))+
        finiteBesselTransportProduct (hv (s t)) [d,d] (by simp)
          (fun j => besselGradientL2 j (Z [] t)) := by
      filter_upwards [Lp.coeFn_add (A d []) (A d []),Lp.coeFn_add (A d []+A d []) (B d []),
        hA₀ d,hB₀ d,ae_all_iff.mpr (hH₀ d),ae_all_iff.mpr hG₀] with t h₁ h₂ ha hb hh hg
      rw [show E d [] t = (A d []+A d []) t+B d [] t from h₂,
        show (A d []+A d []) t = A d [] t+A d [] t from h₁,ha,hb]
      simp only [hh,hg,two_smul]
    filter_upwards [Lp.coeFn_add (Qb []-P []) (K []),Lp.coeFn_sub (Qb []) (P []),
      Lp.coeFn_sub (R []) (∑ d,E d []),Lp.coeFn_fun_finsetSum Finset.univ (fun d => E d []),
      hQb₀,hP₀,hK₀,ae_all_iff.mpr hG₀,ae_all_iff.mpr hEs] with t hv₀ he hr hSum hq hp hk hg hTerms
    change (Qb []-P []+K []) t = finiteGradientBesselRemainderL2 (hv (s t))
      (Z [] t) (R [] t) (fun j => Q j [] t) i
    rw [show (Qb []-P []+K []) t = (Qb []-P []) t+K [] t from hv₀,
      show (Qb []-P []) t = Qb [] t-P [] t from he,hq,hp,hk,
      show R' [] t = R [] t-(∑ d,E d []) t from hr,
      show (∑ d,E d []) t = ∑ d,E d [] t from hSum]
    simp only [finiteGradientBesselRemainderL2,hg,hTerms]
  · intro w hw
    change ‖Qb (w.map axis)-P (w.map axis)+K (w.map axis)‖ ≤ _
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hQbnorm w) (hPnorm w hw))) (hKnorm w hw))).trans_eq (by ring)

set_option maxHeartbeats 26500000 in
theorem exists_fixed_gradientBesselRemainder_timeJets {T C M : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (v : Icc (0:ℝ) T → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hSmooth : ∀ t j, ContDiff ℝ ∞ (v t j)) (i : Fin 3)
    (hJets : ∀ j, HasContinuousBoundedSpatialDerivativesTo (n+2) (fun t => v t j))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCap : ∀ j (w : List (Fin 3)), w.length ≤ n+2 → ∀ t x, ‖orderedDerivative (w.map axis) (v t j) x‖ ≤ C)
    (Z R : List Space → TimeL2 T SpatialL2) (Q : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hZ : HasTimeL2SpatialWeakDerivativesTo n Z) (hR : HasTimeL2SpatialWeakDerivativesTo n R)
    (hQ : ∀ j, HasTimeL2SpatialWeakDerivativesTo n (Q j))
    (hZnorm : ∀ w : List (Fin 3), w.length ≤ n → ‖Z (w.map axis)‖ ≤ M)
    (hRnorm : ∀ w : List (Fin 3), w.length ≤ n → ‖R (w.map axis)‖ ≤ M)
    (hQnorm : ∀ j (w : List (Fin 3)), w.length ≤ n → ‖Q j (w.map axis)‖ ≤ M) :
    let L := (2:ℝ)^(n+1)*(3:ℝ)^(n+3)
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        V [] t = gradientBesselRemainderL2 (v s) (hv s) (Z [] t) (R [] t) (fun j => Q j [] t) i) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 → ‖V (w.map axis)‖ ≤ 6*M+48*L*(C*M) := by
  exact exists_fixed_finiteGradientBesselRemainder_timeJets hT n v
    (fun t j I hI => (hv t j I hI).2) hSmooth i hJets hC hM hCap Z R Q hZ hR hQ hZnorm hRnorm hQnorm

end ChaplyginBlowup.Sobolev

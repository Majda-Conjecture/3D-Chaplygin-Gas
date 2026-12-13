import ChaplyginBlowup.FiniteBesselTransportProductTime
import ChaplyginBlowup.AcousticBesselTimeBounds

/-! The paired first and second Bessel gains in the flux remainder.
The second product may have three derivatives on the velocity before
the ordered derivatives of the remainder are taken. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 20000000 in
theorem exists_finite_besselAdvectionCorrection_timeJets_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
      (hvSmooth : ∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (v t j)) (k : Fin 3)
      (I J : List (Fin 3)) (hI : I.length ≤ 2) (hJ : J.length ≤ 3) (b n : ℕ),
      5 ≤ b → b ≤ n →
      (∀ j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) →
      (∀ j (l : List Space), l.length ≤ n →
        MemLp (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2) ⊤
          ((timeMeasure T).prod (volume : Measure Space))) →
      ∀ (A : Fin 3 → ℝ → List Space → SpatialL2) (U : Fin 3 → List Space → TimeL2 T SpatialL2),
      (∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j)) →
      ∀ {A₀ A₁ M₀ M₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ j, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ n+2 →
          (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
        HasSpatialWeakDerivativesTo (n+2) (A j t) ∧
        (∀ r ≤ b, spatialWordMaximum (A j t) r ≤ A₀) ∧
        (∀ r ≤ n+2, spatialWordMaximum (A j t) r ≤ A₁)) →
      (∀ j, ‖timeSpatialWordControl (U j) b‖ ≤ M₀) →
      (∀ j, ‖timeSpatialWordControl (U j) n‖ ≤ M₁) →
      ∃ V : List Space → TimeL2 T SpatialL2,
        (∀ᵐ t ∂timeMeasure T, V [] t =
          besselGradientL2 k (finiteBesselTransportProduct (hv t) I
            (hI.trans (by decide)) (fun j => U j [] t))-
          besselL2 (finiteBesselTransportProduct (hv t) J hJ (fun j => U j [] t))) ∧
        HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
        ∀ l : List (Fin 3), l.length ≤ n+1 →
          ‖V (l.map axis)‖ ≤ (2:ℝ)^l.length*C*(A₁*M₀+A₀*M₁) := by
  obtain ⟨C,hC,hMul⟩ := exists_finiteBesselTransportProduct_timeJets_bound
  refine ⟨6*C,by positivity,?_⟩
  intro T v hv hvSmooth k I J hI hJ b n hb hbn hMeas hLow A U hU A₀ A₁ M₀ M₁ hA₀ hA₁ hA hM₀ hM₁
  have hnA : n ≤ n+2 := Nat.le_add_right _ _
  have hI' : I.length ≤ 3 := hI.trans (by decide)
  obtain ⟨P,hP₀,hP,hPbd⟩ :=
    hMul (m := n) (n := n) (mA := n+2) (by omega) hb hbn le_rfl hnA
      I hI' (by omega) (by omega) v hv hvSmooth hMeas (fun j l hl => hLow j l (by omega))
      A U hU hA₀ hA₁ hA hM₀ hM₁
  obtain ⟨Q,hQ₀,hQ,hQbd⟩ :=
    hMul (m := n-1) (n := n) (mA := n+2) (by omega) hb hbn (Nat.sub_le _ _) hnA
      J hJ (by omega) (by omega) v hv hvSmooth hMeas (fun j l hl => hLow j l (by omega))
      A U hU hA₀ hA₁ hA hM₀ hM₁
  obtain ⟨V,hV₀,hV,hVbd⟩ := exists_besselPair_timeJets_bound (show 1 ≤ n by omega) k P Q hP hQ
  refine ⟨V,?_,hV,?_⟩
  · filter_upwards [hV₀,hP₀,hQ₀] with t ht hp hq
    rw [ht,hp,hq]
  · intro l hl
    let L := l.drop (l.length-n)
    let K := l.drop (l.length-(n-1))
    have hL : L.length ≤ n := by simp only [L,List.length_drop]; omega
    have hK : K.length ≤ n-1 := by simp only [K,List.length_drop]; omega
    have hLl : L.length ≤ l.length := by simp only [L,List.length_drop,Nat.sub_le]
    have hKl : K.length ≤ l.length := by simp only [K,List.length_drop,Nat.sub_le]
    have hM₀' : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
    have hM₁' : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
    let B := A₁*M₀+A₀*M₁
    have hBudget : 0 ≤ C*B := by dsimp only [B]; positivity
    have hPₗ : ‖P (L.map axis)‖ ≤ (2:ℝ)^l.length*(C*B) := by
      calc
        _ ≤ (2:ℝ)^L.length*C*B := hPbd L hL
        _ ≤ (2:ℝ)^l.length*(C*B) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hLl) hBudget
    have hQₗ : ‖Q (K.map axis)‖ ≤ (2:ℝ)^l.length*(C*B) := by
      calc
        _ ≤ (2:ℝ)^K.length*C*B := hQbd K hK
        _ ≤ (2:ℝ)^l.length*(C*B) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hKl) hBudget
    calc
      _ ≤ 3*(‖P (L.map axis)‖+‖Q (K.map axis)‖) := hVbd l hl
      _ ≤ 3*((2:ℝ)^l.length*(C*B)+(2:ℝ)^l.length*(C*B)) :=
        mul_le_mul_of_nonneg_left (add_le_add hPₗ hQₗ) (by norm_num)
      _ = _ := by dsimp only [B]; ring

end ChaplyginBlowup.Sobolev

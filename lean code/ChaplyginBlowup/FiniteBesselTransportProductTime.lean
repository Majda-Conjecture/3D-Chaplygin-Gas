import ChaplyginBlowup.FiniteShiftedCoefficientTimeJets
import ChaplyginBlowup.FiniteAcousticBesselRemainder
import ChaplyginBlowup.AcousticBesselProductTime

/-! Quantitative spatial jets of the actual finite Bessel transport
products. Shifted coefficient words are counted before applying the
one- and two-derivative gains. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev
local notation "μ" => (volume : Measure Space)

set_option maxHeartbeats 13000000 in
theorem exists_finiteBesselTransportProduct_timeJets_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {b m n mA : ℕ}, 4 ≤ m → 5 ≤ b → b ≤ n → m ≤ n → n ≤ mA →
    ∀ (S : List (Fin 3)) (hS : S.length ≤ 3), m+S.length ≤ n+2 → m+S.length ≤ mA →
    ∀ (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t)),
    (∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (v t j)) →
    (∀ j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
      ((timeMeasure T).prod μ)) →
    (∀ j (l : List Space), l.length ≤ mA-2 →
      MemLp (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2) ⊤ ((timeMeasure T).prod μ)) →
    ∀ (A : Fin 3 → ℝ → List Space → Sobolev.SpatialL2)
      (U : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2),
    (∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j)) →
    ∀ {A₀ A₁ M₀ M₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
    (∀ j, ∀ᵐ t ∂timeMeasure T,
      (∀ l : List Space, l.length ≤ mA → (A j t l : Space → ℂ) =ᵐ[μ] orderedDerivative l (v t j)) ∧
      HasSpatialWeakDerivativesTo mA (A j t) ∧
      (∀ k ≤ b, spatialWordMaximum (A j t) k ≤ A₀) ∧
      (∀ k ≤ mA, spatialWordMaximum (A j t) k ≤ A₁)) →
    (∀ j, ‖timeSpatialWordControl (U j) b‖ ≤ M₀) →
    (∀ j, ‖timeSpatialWordControl (U j) n‖ ≤ M₁) →
    ∃ W : List Space → TimeL2 T Sobolev.SpatialL2,
      (∀ᵐ t ∂timeMeasure T, W [] t = finiteBesselTransportProduct (hv t) S hS
        (fun j => U j [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo m W ∧
      ∀ I : List (Fin 3), I.length ≤ m → ‖W (I.map axis)‖ ≤ (2:ℝ)^I.length*C*(A₁*M₀+A₀*M₁) := by
  obtain ⟨C,hC,hProduct⟩ := exists_finite_complexShiftedCoefficient_timeJets_bound
  refine ⟨3*C,by positivity,?_⟩
  intro T b m n mA hm hb hbn hmn hnA S hS hSn hSa v hv hSmooth hMeas hLow A U hU A₀ A₁ M₀ M₁
    hA₀ hA₁ hA hM₀ hM₁
  have hLow' (j : Fin 3) (l : List Space) (hl : l.length ≤ m-2) :=
    hLow j (l++S.reverse.map axis) (by simp only [List.length_append,List.length_map,List.length_reverse]; omega)
  choose V hV hV₀ hBudget using fun j : Fin 3 =>
    hProduct hm hb hbn hmn hnA S.reverse (by simpa only [List.length_reverse] using hSn)
      (by simpa only [List.length_reverse] using hSa) (fun t => v t j) (A j) (U j)
      (hSmooth j) (hMeas j) (hLow' j) (hU j) hA₀ hA₁ (hA j)
  let W (l : List Space) := ∑ j,V j l
  have hComp (j : Fin 3) : ∀ᵐ t ∂timeMeasure T,
      V j [] t = scalarCoefficientL2 (hv t j S hS) (U j [] t) := by
    filter_upwards [hV₀ j] with t ht
    have hProd : (V j [] t : Space → ℂ) =ᵐ[μ]
        fun x => spatialCoefficientJet S (v t j) x * U j [] t x := by
      rw [spatialCoefficientJet_eq_reverse_ordered]
      exact ht
    exact Lp.ext (Filter.EventuallyEq.trans hProd
      (scalarCoefficientL2_ae (hv t j S hS) (U j [] t)).symm)
  refine ⟨W,?_,HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ V (fun j _ => hV j),?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => V j []),ae_all_iff.mpr hComp] with t ht hc
    rw [show W [] t = ∑ j,V j [] t from ht,finiteBesselTransportProduct]
    exact Finset.sum_congr rfl fun j _ => hc j
  · intro I hi
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, (2:ℝ)^I.length*C*(A₁*M₀+A₀*M₁) := by
        apply Finset.sum_le_sum
        intro j _
        exact (hBudget j I hi).trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hM₀ j) hA₁)
            (mul_le_mul_of_nonneg_left (hM₁ j) hA₀.le)) (by positivity))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num <;> ring

end ChaplyginBlowup.Acoustic

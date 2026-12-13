import ChaplyginBlowup.FiniteShiftedCoefficientTimeJets
import ChaplyginBlowup.AcousticFixedCoefficientTimeBound
import ChaplyginBlowup.FiniteJacobiSourceTimeL2

/-! Assemble the two Bessel remainders into the ordinary Jacobi source.
The fixed logarithmic weight acts through bounded derivatives. All
other coefficient products have exactly one high Sobolev factor. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Distributions

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 27000000 in
theorem exists_finiteJacobiRegular_timeJets_of_tame_products :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T : ℝ} (b m : ℕ), 5 ≤ b → b ≤ m →
    ∀ (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
      (C DC : ℝ → Fin 3 → Fin 3 → Space → ℂ) (g Dg : ℝ → Fin 3 → Space → ℂ)
      (hC : ∀ t i j, MemLp (C t i j) ⊤ (volume : Measure Space))
      (hDC : ∀ t i j, MemLp (DC t i j) ⊤ (volume : Measure Space))
      (hg : ∀ t i, MemLp (g t i) ⊤ (volume : Measure Space))
      (hDg : ∀ t i, MemLp (Dg t i) ⊤ (volume : Measure Space))
      (i : Fin 3) (z r y : TimeL2 T SpatialL2) (q F H : Fin 3 → TimeL2 T SpatialL2)
      (G₀ : TimeL2 T SpatialL2),
    (∀ᵐ t ∂timeMeasure T, G₀ t =
      finiteJacobiRegularSourceL2 (hv t) (hC t) (hDC t) (hg t) (hDg t) (z t) (r t) (y t)
        (fun j => q j t) (fun j => F j t) (fun j => H j t) i) →
    ∀ (Z R : Fin 3 → List Space → TimeL2 T SpatialL2)
      (Q S A : List Space → TimeL2 T SpatialL2),
    (∀ j, HasTimeL2SpatialWeakDerivativesTo m (Z j)) →
    (∀ j, HasTimeL2SpatialWeakDerivativesTo m (R j)) →
    HasTimeL2SpatialWeakDerivativesTo m Q → HasTimeL2SpatialWeakDerivativesTo m S →
    HasTimeL2SpatialWeakDerivativesTo m A → A [] = F i →
    (∀ j, ∀ᵐ t ∂timeMeasure T, Z j [] t = besselGradientL2 j (z t)) →
    (∀ j, ∀ᵐ t ∂timeMeasure T, R j [] t =
      finiteGradientBesselRemainderL2 (hv t) (z t) (r t) (fun k => q k t) j) →
    (∀ᵐ t ∂timeMeasure T, Q [] t = besselDivergenceL2 (fun j => q j t)) →
    (∀ᵐ t ∂timeMeasure T, S [] t = finiteDivergenceBesselRemainderL2 (hv t)
      (y t) (fun j => q j t) (fun j => H j t)) →
    let a (j : (Bool × Fin 3) ⊕ Unit) (t : ℝ) : Space → ℂ :=
      match j with
      | .inl (false,k) => C t i k
      | .inl (true,k) => DC t i k
      | .inr _ => Dg t i
    let W (j : (Bool × Fin 3) ⊕ Unit) :=
      match j with
      | .inl (false,k) => R k
      | .inl (true,k) => Z k
      | .inr _ => Q
    (∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (a j t)) → (∀ t, ContDiff ℝ ∞ (g t i)) →
    (∀ j (l : List Space), l.length ≤ m-2 →
      MemLp (fun w : SpaceTime => orderedDerivative l (a j w.1) w.2) ⊤
        ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ (Bₛ : List Space → ℝ),
    (∀ t l x, ‖orderedDerivative l (g t i) x‖ ≤ Bₛ l) →
    (∀ j l, AEStronglyMeasurable
      (fun w : SpaceTime => orderedDerivative l (a j w.1) w.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    (∀ l, AEStronglyMeasurable
      (fun w : SpaceTime => orderedDerivative l (g w.1 i) w.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ (E : ((Bool × Fin 3) ⊕ Unit) → ℝ → List Space → SpatialL2) {A₀ A₁ W₀ W₁ B₀ M : ℝ},
    0 < A₀ → 0 ≤ A₁ → 0 ≤ B₀ → 0 ≤ M →
    (∀ j, ∀ᵐ t ∂timeMeasure T,
      (∀ l : List Space, l.length ≤ m →
        (E j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (a j t)) ∧
      HasSpatialWeakDerivativesTo m (E j t) ∧
      (∀ k ≤ b, spatialWordMaximum (E j t) k ≤ A₀) ∧
      (∀ k ≤ m, spatialWordMaximum (E j t) k ≤ A₁)) →
    (∀ j, ‖timeSpatialWordControl (W j) b‖ ≤ W₀) →
    (∀ j, ‖timeSpatialWordControl (W j) m‖ ≤ W₁) →
    (∀ J : List (Fin 3), J.length ≤ m → Bₛ (J.map axis) ≤ B₀) →
    (∀ J : List (Fin 3), J.length ≤ m → ‖S (J.map axis)‖ ≤ M) →
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = G₀ ∧ HasTimeL2SpatialWeakDerivativesTo m V ∧
      ∀ J : List (Fin 3), J.length ≤ m →
        ‖V (J.map axis)‖ ≤ ‖A (J.map axis)‖+(2:ℝ)^J.length*K*(A₁*W₀+A₀*W₁)+
          ((2:ℝ)^J.length*(3:ℝ)^(J.length+1))*(B₀*M) := by
  obtain ⟨K,hK,hMul⟩ := exists_finite_complexShiftedCoefficient_timeJets_bound
  refine ⟨7*K,by positivity,?_⟩
  intro T b m hb hbm v hv C DC g Dg hC hDC hg hDg i z r y q F H G₀ hSource
    Z R Q S A hZ hR hQ hS hA hA₀ hZ₀ hR₀ hQ₀ hS₀ a W ha hgₛ hFinite Bₛ hBₛ hm hmₛ E
    A₀ A₁ W₀ W₁ B₀ M hA₀' hA₁ hB₀ hM hE hW₀ hW₁ hBₛ₀ hM₀
  let τ := timeMeasure T
  have hW (j : (Bool × Fin 3) ⊕ Unit) : HasTimeL2SpatialWeakDerivativesTo m (W j) := by
    rcases j with ⟨j,k⟩ | ⟨⟩
    · cases j
      · exact hR k
      · exact hZ k
    · exact hQ
  choose P hP hP' hPbd using fun j : (Bool × Fin 3) ⊕ Unit =>
    hMul (b := b) (m := m) (n := m) (mA := m) (by omega) hb hbm le_rfl le_rfl []
      (by simp) (by simp) (a j) (E j) (W j) (ha j) (hm j)
      (by simpa only [List.map_nil,List.append_nil] using hFinite j)
      (hW j) hA₀' hA₁ (hE j)
  have hCap (t : ℝ) (j : (Bool × Fin 3) ⊕ Unit) : MemLp (a j t) ⊤ (volume : Measure Space) := by
    rcases j with ⟨flag,k⟩ | ⟨⟩
    · cases flag
      · exact hC t i k
      · exact hDC t i k
    · exact hDg t i
  have hP₀ (j : (Bool × Fin 3) ⊕ Unit) : ∀ᵐ t ∂τ,
      P j [] t = scalarCoefficientL2 (hCap t j) (W j [] t) := by
    filter_upwards [hP' j] with t ht
    change ∀ᵐ x ∂(volume : Measure Space), P j [] t x = a j t x*W j [] t x at ht
    exact Lp.ext (Filter.EventuallyEq.trans ht (scalarCoefficientL2_ae (hCap t j) (W j [] t)).symm)
  obtain ⟨D,hD₀,hD,hDbd⟩ := exists_boundedComplexCoefficient_timeJets_norm m (fun t => g t i)
    hgₛ Bₛ hBₛ hmₛ (fun t => hg t i) S hS hB₀ hM hBₛ₀ hM₀
  let L (l : List Space) := ∑ j,P j l
  let V := A-L-D
  have hL : HasTimeL2SpatialWeakDerivativesTo m L :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ P (fun j _ => hP j)
  refine ⟨V,?_,(hA.sub hL).sub hD,?_⟩
  · apply Lp.ext
    filter_upwards [hSource,hD₀,hQ₀,hS₀,ae_all_iff.mpr hZ₀,ae_all_iff.mpr hR₀,ae_all_iff.mpr hP₀,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j => P j []),Lp.coeFn_sub (A []) (L []),
      Lp.coeFn_sub (A []-L []) (D [])] with t hG hd hq hs hz hr hp hl hsub₁ hsub₂
    have hV : V [] t =
        finiteJacobiRegularSourceL2 (hv t) (hC t) (hDC t) (hg t) (hDg t)
          (z t) (r t) (y t) (fun j => q j t) (fun j => F j t) (fun j => H j t) i := by
      change (A []-L []-D []) t = _
      rw [show (A []-L []-D []) t = (A []-L []) t-D [] t from hsub₂,
        show (A []-L []) t = A [] t-L [] t from hsub₁,
        show L [] t = ∑ j,P j [] t from hl,hA₀,hd,hs]
      simp only [finiteJacobiRegularSourceL2,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
        Fintype.sum_unique,hp,a,W,hq,hz,hr,← Finset.sum_add_distrib,add_comm]
      abel
    exact hV.trans hG.symm
  · intro J hJ
    let l := J.map axis
    let B := (2:ℝ)^J.length*K*(A₁*W₀+A₀*W₁)
    have hPb (j : (Bool × Fin 3) ⊕ Unit) : ‖P j l‖ ≤ B := by
      have h := hPbd j J hJ
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hW₀ j) hA₁) (mul_le_mul_of_nonneg_left (hW₁ j) hA₀'.le))
        (by positivity)
    have hLb : ‖L l‖ ≤ (2:ℝ)^J.length*(7*K)*(A₁*W₀+A₀*W₁) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hPb j).trans_eq ?_)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
        Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      dsimp only [B]
      ring
    change ‖A l-L l-D l‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    exact add_le_add (add_le_add le_rfl hLb) (hDbd J hJ)

end ChaplyginBlowup.Sobolev

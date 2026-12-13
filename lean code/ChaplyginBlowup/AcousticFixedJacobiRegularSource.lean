import ChaplyginBlowup.AcousticFiniteMeasurableCoefficientProduct
import ChaplyginBlowup.FiniteJacobiSourceTimeL2
import ChaplyginBlowup.AcousticFiniteComplexTimeProduct

/-! The fixed-order product estimate for the original ordinary member
`G₀` of the material decomposition. The exact regular source identifies
the resulting jets with the source of the same weak Jacobi equation. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 24500000 in
theorem exists_fixed_weightedJacobiRegular_timeJets {T B M : ℝ} (hT : 0 ≤ T) (m : ℕ)
    (v : Icc (0:ℝ) T → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (C DC : Icc (0:ℝ) T → Fin 3 → Fin 3 → Space → ℂ) (g Dg : Icc (0:ℝ) T → Fin 3 → Space → ℂ)
    (hC : ∀ t i j, boundedSobolevCoefficient 0 (C t i j))
    (hDC : ∀ t i j, boundedSobolevCoefficient 0 (DC t i j))
    (hg : ∀ t i, boundedSobolevCoefficient 0 (g t i))
    (hDg : ∀ t i, boundedSobolevCoefficient 0 (Dg t i))
    (i : Fin 3) (z r y : TimeL2 T SpatialL2) (q F H : Fin 3 → TimeL2 T SpatialL2)
    (G₀ : TimeL2 T SpatialL2) :
    let τ := timeMeasure T
    let s := projIcc 0 T hT
    let d := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    (∀ᵐ t ∂τ, d (G₀ t) =
      weightedJacobiRegularSource (v (s t)) (C (s t)) (DC (s t)) (g (s t)) (Dg (s t))
        (d (z t)) (d (r t)) (d (y t)) (fun j => d (q j t)) (fun j => d (F j t)) (fun j => d (H j t)) i) →
    ∀ (Z R : Fin 3 → List Space → TimeL2 T SpatialL2) (Q S A : List Space → TimeL2 T SpatialL2),
    (∀ j, HasTimeL2SpatialWeakDerivativesTo m (Z j)) → (∀ j, HasTimeL2SpatialWeakDerivativesTo m (R j)) →
    HasTimeL2SpatialWeakDerivativesTo m Q → HasTimeL2SpatialWeakDerivativesTo m S →
    HasTimeL2SpatialWeakDerivativesTo m A → A [] = F i →
    (∀ j, ∀ᵐ t ∂τ, Z j [] t = besselGradientL2 j (z t)) →
    (∀ j, ∀ᵐ t ∂τ, R j [] t = gradientBesselRemainderL2 (v (s t)) (hv (s t)) (z t) (r t) (fun k => q k t) j) →
    (∀ᵐ t ∂τ, Q [] t = besselDivergenceL2 (fun j => q j t)) →
    (∀ᵐ t ∂τ, S [] t = divergenceBesselRemainderL2 (v (s t)) (hv (s t)) (y t) (fun j => q j t) (fun j => H j t)) →
    let a (j : (Bool × Fin 3) ⊕ Bool) (t : Icc (0:ℝ) T) : Space → ℂ :=
      match j with
      | .inl (false,k) => C t i k
      | .inl (true,k) => DC t i k
      | .inr false => Dg t i
      | .inr true => g t i
    let W (j : (Bool × Fin 3) ⊕ Bool) : List Space → TimeL2 T SpatialL2 :=
      match j with
      | .inl (false,k) => R k
      | .inl (true,k) => Z k
      | .inr false => Q
      | .inr true => S
    (∀ j t, ContDiff ℝ ∞ (a j t)) → (∀ j, HasContinuousBoundedSpatialDerivativesTo m (a j)) →
    0 ≤ B → 0 ≤ M →
    (∀ j (w : List (Fin 3)), w.length ≤ m → ∀ t x, ‖orderedDerivative (w.map axis) (a j t) x‖ ≤ B) →
    (∀ j (w : List (Fin 3)), w.length ≤ m → ‖W j (w.map axis)‖ ≤ M) →
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = G₀ ∧ HasTimeL2SpatialWeakDerivativesTo m V ∧
      ∀ w : List (Fin 3), w.length ≤ m → ‖V (w.map axis)‖ ≤
        ‖A (w.map axis)‖+8*((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(B*M) := by
  intro τ s d hSource Z R Q S A hZ hR hQ hS hA hA₀ hZ₀ hR₀ hQ₀ hS₀ a W ha hJets hB hM hCap hWord
  have hW (j : (Bool × Fin 3) ⊕ Bool) : HasTimeL2SpatialWeakDerivativesTo m (W j) := by
    rcases j with ⟨flag,j⟩ | flag <;> cases flag
    · exact hR j
    · exact hZ j
    · exact hQ
    · exact hS
  have hMem (j : (Bool × Fin 3) ⊕ Bool) (t : Icc (0:ℝ) T) : MemLp (a j t) ⊤ (volume : Measure Space) := by
    rcases j with ⟨flag,j⟩ | flag <;> cases flag
    · exact (hC t i j [] (by decide)).2
    · exact (hDC t i j [] (by decide)).2
    · exact (hDg t i [] (by decide)).2
    · exact (hg t i [] (by decide)).2
  choose P hP₀ hP hPbd using fun j => exists_complexCoefficient_timeJets_of_finiteTrace hT m (a j)
    (ha j) (hJets j) (hMem j) (W j) (hW j) hB hM (hCap j) (hWord j)
  let L (l : List Space) := ∑ j,P j l
  let V := A-L
  have hL : HasTimeL2SpatialWeakDerivativesTo m L :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum univ P (fun j _ => hP j)
  refine ⟨V,?_,hA.sub hL,?_⟩
  · apply Lp.ext
    filter_upwards [hSource,hQ₀,hS₀,ae_all_iff.mpr hZ₀,ae_all_iff.mpr hR₀,ae_all_iff.mpr hP₀,
      Lp.coeFn_fun_finsetSum univ (fun j => P j []),Lp.coeFn_sub (A []) (L [])]
      with t hG hq hs hz hr hp hl hsub
    have hV : V [] t = weightedJacobiRegularSourceL2 (v (s t)) (hv (s t)) (hC (s t)) (hDC (s t))
        (hg (s t)) (hDg (s t)) (z t) (r t) (y t) (fun j => q j t) (fun j => F j t) (fun j => H j t) i := by
      change (A []-L []) t = _
      rw [show (A []-L []) t = A [] t-L [] t from hsub,show L [] t = ∑ j,P j [] t from hl,hA₀]
      simp only [weightedJacobiRegularSourceL2,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
        hp,a,W,hq,hz,hr,hs,Finset.sum_add_distrib,sub_sub]
      congr 1
      ac_rfl
    have hinj : Function.Injective d :=
      LinearMap.ker_eq_bot.mp (show d.ker = ⊥ from Lp.ker_toTemperedDistributionCLM_eq_bot)
    apply hinj
    rw [hV,weightedJacobiRegularSourceL2_toDist,hG]
  · intro w hw
    change ‖A (w.map axis)-L (w.map axis)‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum fun j _ => hPbd j w hw).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    ring

set_option maxHeartbeats 24500000 in
theorem exists_fixed_finiteJacobiRegular_timeJets {T B M : ℝ} (hT : 0 ≤ T) (m : ℕ)
    (v : Icc (0:ℝ) T → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
    (C DC : ℝ → Fin 3 → Fin 3 → Space → ℂ) (g Dg : ℝ → Fin 3 → Space → ℂ)
    (hC : ∀ t i j, MemLp (C t i j) ⊤ (volume : Measure Space))
    (hDC : ∀ t i j, MemLp (DC t i j) ⊤ (volume : Measure Space))
    (hg : ∀ t i, MemLp (g t i) ⊤ (volume : Measure Space))
    (hDg : ∀ t i, MemLp (Dg t i) ⊤ (volume : Measure Space))
    (i : Fin 3) (z r y : TimeL2 T SpatialL2) (q F H : Fin 3 → TimeL2 T SpatialL2)
    (G₀ : TimeL2 T SpatialL2) :
    let τ := timeMeasure T
    let s := projIcc 0 T hT
    (∀ᵐ t ∂τ, G₀ t = finiteJacobiRegularSourceL2 (hv (s t)) (hC t) (hDC t) (hg t) (hDg t)
      (z t) (r t) (y t) (fun j => q j t) (fun j => F j t) (fun j => H j t) i) →
    ∀ (Z R : Fin 3 → List Space → TimeL2 T SpatialL2) (Q S A : List Space → TimeL2 T SpatialL2),
    (∀ j, HasTimeL2SpatialWeakDerivativesTo m (Z j)) → (∀ j, HasTimeL2SpatialWeakDerivativesTo m (R j)) →
    HasTimeL2SpatialWeakDerivativesTo m Q → HasTimeL2SpatialWeakDerivativesTo m S →
    HasTimeL2SpatialWeakDerivativesTo m A → A [] = F i →
    (∀ j, ∀ᵐ t ∂τ, Z j [] t = besselGradientL2 j (z t)) →
    (∀ j, ∀ᵐ t ∂τ, R j [] t = finiteGradientBesselRemainderL2 (hv (s t)) (z t) (r t) (fun k => q k t) j) →
    (∀ᵐ t ∂τ, Q [] t = besselDivergenceL2 (fun j => q j t)) →
    (∀ᵐ t ∂τ, S [] t = finiteDivergenceBesselRemainderL2 (hv (s t)) (y t) (fun j => q j t) (fun j => H j t)) →
    let a (j : (Bool × Fin 3) ⊕ Bool) (t : ℝ) : Space → ℂ :=
      match j with
      | .inl (false,k) => C t i k
      | .inl (true,k) => DC t i k
      | .inr false => Dg t i
      | .inr true => g t i
    let W (j : (Bool × Fin 3) ⊕ Bool) : List Space → TimeL2 T SpatialL2 :=
      match j with
      | .inl (false,k) => R k
      | .inl (true,k) => Z k
      | .inr false => Q
      | .inr true => S
    (∀ j t, ContDiff ℝ ∞ (a j t)) →
    ∀ (cap : ((Bool × Fin 3) ⊕ Bool) → List Space → ℝ),
    (∀ j l, 0 ≤ cap j l) →
    (∀ j l, l.length ≤ m → ∀ t x, ‖orderedDerivative l (a j t) x‖ ≤ cap j l) →
    (∀ j l, l.length ≤ m → AEStronglyMeasurable
      (fun z : SpaceTime => orderedDerivative l (a j z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    0 ≤ B → 0 ≤ M →
    (∀ j (w : List (Fin 3)), w.length ≤ m → ∀ᵐ t ∂τ, ∀ x,
      ‖orderedDerivative (w.map axis) (a j t) x‖ ≤ B) →
    (∀ j (w : List (Fin 3)), w.length ≤ m → ‖W j (w.map axis)‖ ≤ M) →
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = G₀ ∧ HasTimeL2SpatialWeakDerivativesTo m V ∧
      ∀ w : List (Fin 3), w.length ≤ m → ‖V (w.map axis)‖ ≤
        ‖A (w.map axis)‖+8*((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(B*M) := by
  intro τ s hSource Z R Q S A hZ hR hQ hS hA hA₀ hZ₀ hR₀ hQ₀ hS₀ a W ha cap hCap₀ hCap hMeas hB hM hCoef hWord
  have hW (j : (Bool × Fin 3) ⊕ Bool) : HasTimeL2SpatialWeakDerivativesTo m (W j) := by
    rcases j with ⟨flag,j⟩ | flag <;> cases flag
    · exact hR j
    · exact hZ j
    · exact hQ
    · exact hS
  have hMem (j : (Bool × Fin 3) ⊕ Bool) (t : ℝ) : MemLp (a j t) ⊤ (volume : Measure Space) := by
    rcases j with ⟨flag,j⟩ | flag <;> cases flag
    · exact hC t i j
    · exact hDC t i j
    · exact hDg t i
    · exact hg t i
  choose P hP₀ hP hPbd using fun j => exists_finiteMeasurableComplexCoefficient_timeJets_norm_ae m (a j)
    (ha j) (cap j) (hCap₀ j) (hCap j) (hMeas j) (hMem j) (W j) (hW j) hB hM (hCoef j) (hWord j)
  let L (l : List Space) := ∑ j,P j l
  let V := A-L
  have hL : HasTimeL2SpatialWeakDerivativesTo m L :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum univ P (fun j _ => hP j)
  refine ⟨V,?_,hA.sub hL,?_⟩
  · apply Lp.ext
    filter_upwards [hSource,hQ₀,hS₀,ae_all_iff.mpr hZ₀,ae_all_iff.mpr hR₀,ae_all_iff.mpr hP₀,
      Lp.coeFn_fun_finsetSum univ (fun j => P j []),Lp.coeFn_sub (A []) (L [])]
      with t hG hq hs hz hr hp hl hsub
    change (A []-L []) t = G₀ t
    rw [hG,show (A []-L []) t = A [] t-L [] t from hsub,show L [] t = ∑ j,P j [] t from hl,hA₀]
    simp only [finiteJacobiRegularSourceL2,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
      hp,a,W,hq,hz,hr,hs,Finset.sum_add_distrib,sub_sub]
    congr 1
    ac_rfl
  · intro w hw
    change ‖A (w.map axis)-L (w.map axis)‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum fun j _ => hPbd j w hw).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    ring

end ChaplyginBlowup.Sobolev

import ChaplyginBlowup.AcousticGradientBesselTimeJets
import ChaplyginBlowup.AcousticDivergenceBesselTimeJets
import ChaplyginBlowup.SpatialGradientAssembly

/-! The ordinary Jacobi source from the acoustic energy solution has
one more spatial derivative than the acoustic fields. The base of the
derivative family is identified with the original source by its
distributional formula. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Distributions

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 44000000 in
theorem exists_weightedJacobiRegular_timeJets {T : ℝ} (m : ℕ)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hvs : ∀ t j, ContDiff ℝ ∞ (v t j))
    (b : List (Fin 3) → Fin 3 → List Space → ℝ)
    (hb : ∀ I : List (Fin 3), I.length ≤ 3 → ∀ t j l x,
      ‖orderedDerivative l (spatialCoefficientJet I (v t j)) x‖ ≤ b I j l)
    (hm : ∀ I : List (Fin 3), I.length ≤ 3 → ∀ j l,
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet I (v z.1 j)) z.2)
        ((timeMeasure T).prod (volume : Measure Space)))
    (C DC : ℝ → Fin 3 → Fin 3 → Space → ℂ) (g Dg : ℝ → Fin 3 → Space → ℂ)
    (hC : ∀ t i j, boundedSobolevCoefficient 0 (C t i j))
    (hDC : ∀ t i j, boundedSobolevCoefficient 0 (DC t i j))
    (hg : ∀ t i, boundedSobolevCoefficient 0 (g t i))
    (hDg : ∀ t i, boundedSobolevCoefficient 0 (Dg t i))
    (i : Fin 3)
    (Z R Y : List Space → TimeL2 T SpatialL2)
    (Q H : Fin 3 → List Space → TimeL2 T SpatialL2) (F : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hZ : HasTimeL2SpatialWeakDerivativesTo m Z) (hR : HasTimeL2SpatialWeakDerivativesTo m R)
    (hY : HasTimeL2SpatialWeakDerivativesTo m Y)
    (hQ : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (Q j))
    (hH : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (H j))
    (hF : HasTimeL2SpatialWeakDerivativesTo (m+1) (F i))
    (G₀ : TimeL2 T SpatialL2) :
    let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    let A (a : Bool × Fin 3) (t : ℝ) := if a.1 then DC t i a.2 else C t i a.2
    let B (a : Bool) (t : ℝ) := if a then Dg t i else g t i
    (∀ a t, ContDiff ℝ ∞ (A a t)) → (∀ a t, ContDiff ℝ ∞ (B a t)) →
    ∀ (bA : Bool × Fin 3 → List Space → ℝ) (bB : Bool → List Space → ℝ),
    (∀ a t l x, ‖orderedDerivative l (A a t) x‖ ≤ bA a l) →
    (∀ a t l x, ‖orderedDerivative l (B a t) x‖ ≤ bB a l) →
    (∀ a l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A a z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    (∀ a l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (B a z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    (∀ᵐ t ∂timeMeasure T, D (G₀ t) = weightedJacobiRegularSource (v t) (C t) (DC t) (g t) (Dg t)
      (D (Z [] t)) (D (R [] t)) (D (Y [] t)) (fun j => D (Q j [] t))
      (fun j => D (F j [] t)) (fun j => D (H j [] t)) i) →
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = G₀ ∧ HasTimeL2SpatialWeakDerivativesTo (m+1) V := by
  intro D A B hAS hBS bA bB hAb hBb hAm hBm hG₀
  let τ := timeMeasure T
  choose P hP hPd _ using fun j : Fin 3 => exists_besselGradient_timeL2Jets m j Z hZ
  choose Q₁ hQ₁ hQ₁d _ using fun j : Fin 3 => exists_besselGradient_timeL2Jets m j (Q j) (hQ j)
  choose U hU₀ hU using fun j : Fin 3 =>
    exists_gradientBesselRemainder_timeJets m v hv hvs j b
      (fun I hI => hb I (hI.trans (by decide))) (fun I hI => hm I (hI.trans (by decide))) Z R Q hZ hR hQ
  obtain ⟨S,hS₀,hS⟩ := exists_divergenceBesselRemainder_timeJets m v hv hvs b hb hm Y Q H hY hQ hH
  let Q₀ (l : List Space) := ∑ j,Q₁ j l
  have hQ₀ : HasTimeL2SpatialWeakDerivativesTo (m+1) Q₀ :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ Q₁ (fun j _ => hQ₁d j)
  let X (a : Bool × Fin 3) := if a.1 then P a.2 else U a.2
  let W (a : Bool) := if a then Q₀ else S
  have hX (a : Bool × Fin 3) : HasTimeL2SpatialWeakDerivativesTo (m+1) (X a) := by
    obtain ⟨k,j⟩ := a
    cases k
    · exact hU j
    · exact hPd j
  have hW (a : Bool) : HasTimeL2SpatialWeakDerivativesTo (m+1) (W a) := by
    cases a
    · exact hS
    · exact hQ₀
  obtain ⟨F₁,hF₁,hF₁d⟩ := exists_complexCoefficient_timeJets_sub_sum (m+1)
    A hAS bA hAb hAm X (F i) hX hF
  obtain ⟨V,hV,hVd⟩ := exists_complexCoefficient_timeJets_sub_sum (m+1)
    B hBS bB hBb hBm W F₁ hW hF₁d
  have hP₀ (j : Fin 3) : ∀ᵐ t ∂τ, P j [] t = besselGradientL2 j (Z [] t) := by
    rw [hP j]
    exact (besselGradientL2 j).coeFn_compLpL _
  have hQ₀j (j : Fin 3) : ∀ᵐ t ∂τ, Q₁ j [] t = besselGradientL2 j (Q j [] t) := by
    rw [hQ₁ j]
    exact (besselGradientL2 j).coeFn_compLpL _
  have hQrep : ∀ᵐ t ∂τ, Q₀ [] t = besselDivergenceL2 (fun j => Q j [] t) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => Q₁ j []),ae_all_iff.mpr hQ₀j]
      with t ht h
    rw [show Q₀ [] t = ∑ j,Q₁ j [] t from ht,besselDivergenceL2]
    exact Finset.sum_congr rfl fun j _ => h j
  refine ⟨V,?_,hVd⟩
  apply Lp.ext
  filter_upwards [hV,hF₁,ae_all_iff.mpr hP₀,ae_all_iff.mpr hU₀,hS₀,hQrep,hG₀]
    with t htV htF hp hu hs hq hG
  have hinj : Function.Injective D :=
    LinearMap.ker_eq_bot.mp (show D.ker = ⊥ from Lp.ker_toTemperedDistributionCLM_eq_bot)
  apply hinj
  have hBase : V [] t =
      weightedJacobiRegularSourceL2 (v t) (hv t) (hC t) (hDC t) (hg t) (hDg t)
        (Z [] t) (R [] t) (Y [] t) (fun j => Q j [] t) (fun j => F j [] t) (fun j => H j [] t) i := by
    rw [htV,htF]
    simp only [weightedJacobiRegularSourceL2,Fintype.sum_prod_type,Fintype.sum_bool,A,B,X,W,
      Bool.false_eq_true,ite_true,ite_false,hp,hu,hs,hq,← Finset.sum_add_distrib] <;> rfl
  rw [hBase,weightedJacobiRegularSourceL2_toDist,hG]

set_option maxHeartbeats 12500000 in
/-- Reassemble the real Jacobi vector from the same complex
distributional components and preserve each spatial derivative. -/
theorem exists_realJacobiVector_timeJets {T : ℝ} (m : ℕ)
    (U : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hU : ∀ i, HasTimeL2SpatialWeakDerivativesTo m (U i)) :
    ∃ V : List Space → TimeL2 T (HilbertSpatialL2 Space),
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = ∑ i,(U i [] t x).re • axis i) ∧
      HasTimeL2SpatialWeakDerivativesTo m V := by
  let R := Complex.reCLM.compLpL 2 (volume : Measure Space)
  let M (i : Fin 3) := (spatialAxisInsert i).comp R
  let W (i : Fin 3) (l : List Space) := (M i).compLpL 2 (timeMeasure T) (U i l)
  have hW (i : Fin 3) : HasTimeL2SpatialWeakDerivativesTo m (W i) := by
    apply (hU i).map
    intro e u v h
    exact (h.compLpL Complex.reCLM).compLpL ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i))
  let V (l : List Space) := ∑ i,W i l
  refine ⟨V,?_,HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ W (fun i _ => hW i)⟩
  have hMap (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, W i [] t = M i (U i [] t) :=
    (M i).coeFn_compLpL _
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => W i []),ae_all_iff.mpr hMap] with t ht h
  have hSlice (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
      (W i [] t : Space → Space) x = (U i [] t x).re • axis i := by
    rw [h i]
    filter_upwards [spatialAxisInsert_ae i (R (U i [] t)),Complex.reCLM.coeFn_compLpL (U i [] t)] with x h₁ h₂
    change spatialAxisInsert i (R (U i [] t)) x = _
    rw [h₁,show R (U i [] t) x = (U i [] t x).re from h₂]
  change ∀ᵐ x ∂(volume : Measure Space), V [] t x = _
  rw [show V [] t = ∑ i,W i [] t from ht]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => W i [] t),ae_all_iff.mpr hSlice]
    with x hx h'
  rw [show (∑ i,W i [] t) x = ∑ i,W i [] t x from hx]
  exact Finset.sum_congr rfl fun i _ => h' i

end ChaplyginBlowup.Sobolev

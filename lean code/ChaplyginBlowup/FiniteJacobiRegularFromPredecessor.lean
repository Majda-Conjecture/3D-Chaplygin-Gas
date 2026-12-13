import ChaplyginBlowup.FiniteJacobiRemainderOrders
import ChaplyginBlowup.FiniteJacobiRegularProductBound

/-! One more spatial derivative of the ordinary Jacobi source comes
from the Bessel factors. Its time norm uses the preceding acoustic
fields and the preceding pressure remainder of the same solution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Distributions

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

set_option maxHeartbeats 28500000 in
theorem exists_finiteJacobiRegular_timeJets_from_predecessor :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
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
      (Q H F : Fin 3 → List Space → TimeL2 T SpatialL2),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n r →
    HasTimeL2SpatialWeakDerivativesTo n Y →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (F i)) →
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
    ∀ (Cj DC : ℝ → Fin 3 → Fin 3 → Space → ℂ) (g Dg : ℝ → Fin 3 → Space → ℂ),
    ∀ (hCj : ∀ t i j, MemLp (Cj t i j) ⊤ (volume : Measure Space)),
    ∀ (hDC : ∀ t i j, MemLp (DC t i j) ⊤ (volume : Measure Space)),
    ∀ (hg : ∀ t i, MemLp (g t i) ⊤ (volume : Measure Space)),
    ∀ (hDg : ∀ t i, MemLp (Dg t i) ⊤ (volume : Measure Space)),
    ∀ G : Fin 3 → TimeL2 T SpatialL2,
    (∀ i, ∀ᵐ t ∂timeMeasure T, G i t =
      finiteJacobiRegularSourceL2 (hv t) (hCj t) (hDC t) (hg t) (hDg t) (Z [] t) (r [] t) (Y [] t)
        (fun j => Q j [] t) (fun j => F j [] t) (fun j => H j [] t) i) →
    let a (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) (t : ℝ) : Space → ℂ :=
      match j with
      | .inl (false,k) => Cj t i k
      | .inl (true,k) => DC t i k
      | .inr _ => Dg t i
    (∀ i j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (a i j t)) → (∀ t i, ContDiff ℝ ∞ (g t i)) →
    (∀ i j (l : List Space), l.length ≤ n+1-2 →
      MemLp (fun w : SpaceTime => orderedDerivative l (a i j w.1) w.2) ⊤
        ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ (Bg : Fin 3 → List Space → ℝ),
    (∀ t i l x, ‖orderedDerivative l (g t i) x‖ ≤ Bg i l) →
    (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a i j z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    (∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (g z.1 i) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ (E : Fin 3 → ((Bool × Fin 3) ⊕ Unit) → ℝ → List Space → SpatialL2) {D₀ D₁ Dg₁ : ℝ},
    0 < D₀ → 0 ≤ D₁ → 0 ≤ Dg₁ →
    (∀ i j, ∀ᵐ t ∂timeMeasure T,
      (∀ l : List Space, l.length ≤ n+1 →
        (E i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (a i j t)) ∧
      HasSpatialWeakDerivativesTo (n+1) (E i j t) ∧
      (∀ k ≤ b, spatialWordMaximum (E i j t) k ≤ D₀) ∧
      (∀ k ≤ n+1, spatialWordMaximum (E i j t) k ≤ D₁)) →
    (∀ i (I : List (Fin 3)), I.length ≤ n+1 → Bg i (I.map axis) ≤ Dg₁) →
    let R (k : ℕ) := C*(2:ℝ)^(k+1)*(3:ℝ)^(k+3)
    let F₀ := 12*M₀+R b*(2*A₀*U₀)
    let F₁ := 12*M₁+R n*(A₁*U₀+A₀*U₁)
    let N₀ := (3:ℝ)^(b+1)*(F₀+9*U₀)
    let N₁ := (3:ℝ)^(n+2)*(F₁+9*U₁)
    ∃ W : Fin 3 → List Space → TimeL2 T SpatialL2,
      (∀ i, W i [] = G i) ∧ (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (W i)) ∧
      ∀ i (I : List (Fin 3)), I.length ≤ n+1 →
        ‖W i (I.map axis)‖ ≤ ‖F i (I.map axis)‖+(2:ℝ)^I.length*K*(D₁*N₀+D₀*N₁)+
          ((2:ℝ)^I.length*(3:ℝ)^(I.length+1))*(Dg₁*F₁) := by
  obtain ⟨C,hC,hRemainders⟩ := exists_finiteJacobiBesselRemainders_twoOrders
  obtain ⟨K,hK,hProduct⟩ := exists_finiteJacobiRegular_timeJets_of_tame_products
  refine ⟨C,K,hC,hK,?_⟩
  intro T b n hb hbn v hv hvs hVm hFiniteV A Z r Y Q H F hZ hr hY hQ hH hF A₀ A₁ U₀ U₁ M₀ M₁
    hA₀ hA₁ hU₀ hU₁ hM₀ hM₁ hA hUl hUh hMl hMh Cj DC g Dg hCj hDC hg hDg G hSource
    a ha hgs hFinite Bg hBg hm hmg E D₀ D₁ Dg₁ hD₀ hD₁ hDg₁ hE hBgl R F₀ F₁ N₀ N₁
  obtain ⟨J,P,S,Bes,hJ₀,hS₀,hP₀,hBes₀,hJ,hS,hP,hBes,hLow,hHigh⟩ :=
    hRemainders hb hbn v hv hvs hVm hFiniteV A Z r Y Q H hZ hr hY hQ hH hA₀ hA₁ hU₀ hU₁ hM₀ hM₁
      hA hUl hUh hMl hMh
  let X (j : (Bool × Fin 3) ⊕ Unit) : List Space → TimeL2 T SpatialL2 :=
    match j with
    | .inl (false,k) => J k
    | .inl (true,k) => P k
    | .inr _ => Bes
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀,R]; positivity
  have hF₁ : 0 ≤ F₁ := by dsimp only [F₁,R]; positivity
  have hBounds (j : (Bool × Fin 3) ⊕ Unit) {I : List (Fin 3)} {f u : ℝ} (hf : 0 ≤ f) (hu : 0 ≤ u)
      (h : ∀ i, ‖J i (I.map axis)‖ ≤ f ∧ ‖S (I.map axis)‖ ≤ f ∧
        ‖P i (I.map axis)‖ ≤ 3*u ∧ ‖Bes (I.map axis)‖ ≤ 9*u) :
      ‖X j (I.map axis)‖ ≤ f+9*u := by
    rcases j with ⟨w,i⟩ | ⟨⟩
    · cases w
      · exact (h i).1.trans (le_add_of_nonneg_right (by positivity))
      · exact (h i).2.2.1.trans (by linarith)
    · exact (h 0).2.2.2.trans (le_add_of_nonneg_left hf)
  have hNorm₀ (j : (Bool × Fin 3) ⊕ Unit) : ‖timeSpatialWordControl (X j) b‖ ≤ N₀ :=
    norm_timeSpatialWordControl_le_of_wordNorm (X j) b (by positivity)
      (fun k hk i => hBounds j hF₀ hU₀ (fun j => hLow j (List.ofFn i) (by simpa using hk)))
  have hNorm₁ (j : (Bool × Fin 3) ⊕ Unit) : ‖timeSpatialWordControl (X j) (n+1)‖ ≤ N₁ :=
    norm_timeSpatialWordControl_le_of_wordNorm (X j) (n+1) (by positivity)
      (fun k hk i => hBounds j hF₁ hU₁ (fun j => hHigh j (List.ofFn i) (by simpa using hk)))
  choose W hW₀ hW hNorm using fun i : Fin 3 =>
    hProduct b (n+1) hb (hbn.trans (Nat.le_succ n)) v hv Cj DC g Dg hCj hDC hg hDg i
      (Z []) (r []) (Y []) (fun j => Q j []) (fun j => F j []) (fun j => H j []) (G i) (hSource i)
      P J Bes S (F i) hP hJ hBes hS (hF i) rfl hP₀ hJ₀ hBes₀ hS₀
      (ha i) (fun t => hgs t i) (hFinite i) (Bg i) (fun t => hBg t i) (hm i) (hmg i)
      (E i) hD₀ hD₁ hDg₁ hF₁ (hE i) hNorm₀ hNorm₁ (hBgl i) (fun I hI => (hHigh i I hI).2.1)
  exact ⟨W,hW₀,hW,hNorm⟩

end ChaplyginBlowup.Sobolev

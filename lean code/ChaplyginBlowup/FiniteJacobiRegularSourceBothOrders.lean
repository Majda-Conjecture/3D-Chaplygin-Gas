import ChaplyginBlowup.FiniteJacobiRegularSourceEstimate
import ChaplyginBlowup.AcousticFinitePressureJoin

/-! The low bound for the regular physical source is first proved with
fixed-order data, then transferred to the same source used at high order. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational
local notation "L²c" => Sobolev.SpatialL2

set_option maxRecDepth 5500 in
set_option maxHeartbeats 42000000 in
theorem AcousticFinitePressureSpatialData.exists_jacobiRegular_realSobolev_twoOrders
    (b a₀ : ℕ) (hb : 5 ≤ b) (θ : ℕ → ℝ) (hθ : ∀ n, 0 ≤ θ n) :
    ∃ dFixed d : ℕ, ∀ {T κ P : ℝ} {n : ℕ}, 2 ≤ P → b ≤ n →
    ∀ {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {hD : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {Fvol : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ hD S Fvol),
    ∀ (J : Fin 3 → TimeL2 T ScalarL2),
    (∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x) i) =ᵐ[volume] J i t) →
    ∀ (v : ℝ → Fin 3 → Space → ℂ)
      (hv : ∀ t, Sobolev.BoundedBesselCoefficientWords (v t))
      (hvS : ∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (v t j)),
    (∀ j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    (∀ j (l : List Space), l.length ≤ n → MemLp (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
      ⊤ ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ (A : Fin 3 → ℝ → List Space → L²c)
      (Z r p : List Space → TimeL2 T L²c) (Q F : Fin 3 → List Space → TimeL2 T L²c)
      (H : Fin 3 → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n r →
    HasTimeL2SpatialWeakDerivativesTo n p →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (F i)) →
    let τ := timeMeasure T
    (∀ i, ∀ᵐ t ∂τ, H i t = (complexifySpatialL2.compLpL 2 τ (J i)) t-
      ∑ j, Sobolev.scalarCoefficientL2 (hv t j [i] (by simp)) (Q j [] t)) →
    ∀ {A₀ A₁ U₀ U₁ R₀ R₁ F₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ →
    0 ≤ R₀ → 0 ≤ R₁ → 0 ≤ F₁ →
    (∀ j, ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n+2 → (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
      HasSpatialWeakDerivativesTo (n+2) (A j t) ∧
      (∀ k ≤ b+2, spatialWordMaximum (A j t) k ≤ A₀) ∧
      (∀ k ≤ n+2, spatialWordMaximum (A j t) k ≤ A₁)) →
    (∀ i (I : List (Fin 3)), I.length ≤ b → ‖Z (I.map axis)‖ ≤ U₀ ∧ ‖Q i (I.map axis)‖ ≤ U₀) →
    (∀ i (I : List (Fin 3)), I.length ≤ n → ‖Z (I.map axis)‖ ≤ U₁ ∧ ‖Q i (I.map axis)‖ ≤ U₁) →
    (∀ (I : List (Fin 3)), I.length ≤ b → ‖r (I.map axis)‖ ≤ R₀ ∧ ‖p (I.map axis)‖ ≤ R₀) →
    (∀ (I : List (Fin 3)), I.length ≤ n → ‖r (I.map axis)‖ ≤ R₁ ∧ ‖p (I.map axis)‖ ≤ R₁) →
    (∀ i (I : List (Fin 3)), I.length ≤ n+1 → ‖F i (I.map axis)‖ ≤ F₁) →
    ∀ (Cj DC : ℝ → Fin 3 → Fin 3 → Space → ℂ) (g Dg : ℝ → Fin 3 → Space → ℂ),
    ∀ (hCj : ∀ t i j, MemLp (Cj t i j) ⊤ (volume : Measure Space)),
    ∀ (hDC : ∀ t i j, MemLp (DC t i j) ⊤ (volume : Measure Space)),
    ∀ (hg : ∀ t i, MemLp (g t i) ⊤ (volume : Measure Space)),
    ∀ (hDg : ∀ t i, MemLp (Dg t i) ⊤ (volume : Measure Space)),
    ∀ G : Fin 3 → TimeL2 T L²c,
    (∀ i, ∀ᵐ t ∂τ, G i t = Sobolev.finiteJacobiRegularSourceL2 (hv t) (hCj t) (hDC t) (hg t) (hDg t)
      (Z [] t) (r [] t) (p [] t) (fun j => Q j [] t) (fun j => F j [] t) (fun j => H j t) i) →
    let a (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) (t : ℝ) : Space → ℂ :=
      match j with
      | .inl (false,k) => Cj t i k
      | .inl (true,k) => DC t i k
      | .inr _ => Dg t i
    (∀ i j, ∀ᵐ t ∂τ, ContDiff ℝ ∞ (a i j t)) → (∀ t i, ContDiff ℝ ∞ (g t i)) →
    (∀ i j (l : List Space), l.length ≤ n+1-2 →
      MemLp (fun z : SpaceTime => orderedDerivative l (a i j z.1) z.2) ⊤
        (τ.prod (volume : Measure Space))) →
    ∀ (Bg : Fin 3 → List Space → ℝ),
    (∀ t i l x, ‖orderedDerivative l (g t i) x‖ ≤ Bg i l) →
    (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a i j z.1) z.2)
      (τ.prod (volume : Measure Space))) →
    (∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (g z.1 i) z.2)
      (τ.prod (volume : Measure Space))) →
    ∀ (E : Fin 3 → ((Bool × Fin 3) ⊕ Unit) → ℝ → List Space → L²c) {D₀ D₁ Dg₀ Dg₁ : ℝ},
    0 < D₀ → 0 ≤ D₁ → 0 ≤ Dg₀ → 0 ≤ Dg₁ →
    (∀ i j, ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n+1 →
        (E i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (a i j t)) ∧
      HasSpatialWeakDerivativesTo (n+1) (E i j t) ∧
      (∀ k ≤ b+1, spatialWordMaximum (E i j t) k ≤ D₀) ∧
      (∀ k ≤ n+1, spatialWordMaximum (E i j t) k ≤ D₁)) →
    (∀ i (I : List (Fin 3)), I.length ≤ b+1 → Bg i (I.map axis) ≤ Dg₀) →
    (∀ i (I : List (Fin 3)), I.length ≤ n+1 → Bg i (I.map axis) ≤ Dg₁) →
    ∀ {ρmass : SpaceTime → ℝ} {mass : ℝ}, 0 ≤ mass →
    slabVolume T ≤ ENNReal.ofReal mass • slabMassMeasure T ρmass →
    ∀ (G₀ : MassSlabL2 T ρmass) (S₀ : Fin 3 → SpaceTime → ℂ),
    (∀ i, ∀ᵐ t ∂τ, (fun x => S₀ i (t,x)) =ᵐ[volume] G i t) →
    (∀ i, ∀ᵐ z ∂slabVolume T, (S₀ i z).re = G₀ z i) →
    ∀ {off fBase fTop prev : ℝ}, 0 ≤ off → 0 ≤ fBase → 0 ≤ fTop → 0 ≤ prev →
    let rhs := fTop+prev+off*fBase
    let budget (k : ℕ) := P^(k*(n+2))*Real.exp ((k:ℝ)*(θ n))
    A₀ ≤ P^a₀ → D₀ ≤ P^a₀ → A₁ ≤ budget a₀*off → D₁ ≤ budget a₀*off → Dg₁ ≤ budget a₀ →
    U₀ ≤ P^a₀*fBase → R₀ ≤ P^a₀*fBase → labelTimeSobolevNorm Y.gradient b ≤ P^a₀*fBase →
    U₁ ≤ budget a₀*rhs → R₁ ≤ budget a₀*rhs → labelTimeSobolevNorm Y.gradient n ≤ budget a₀*rhs →
    F₁ ≤ budget a₀*fTop → Dg₀ ≤ P^a₀ →
    (∀ i (I : List (Fin 3)), I.length ≤ b → ‖F i (I.map axis)‖ ≤ fBase) →
    ∃ U : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo (n+1) U ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (U []) t x = G₀ (t,x)) ∧
      labelTimeSobolevNorm U b ≤ P^dFixed*fBase ∧ labelTimeSobolevNorm U (n+1) ≤ budget d*rhs := by
  obtain ⟨d,hBound⟩ := AcousticFinitePressureSpatialData.exists_jacobiRegular_realSobolev_at_order a₀ θ hθ
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (Real.exp ((d:ℝ)*(θ b))) (by norm_num : (1:ℝ)<2)
  refine ⟨d*(b+2)+e+1,d,?_⟩
  intro T κ P n hP hbn ρ hρ hD S Fvol Y J hJ v hv hvS hVm hFiniteV A Z r p Q F H
    hZ hr hp hQ hF τ hH A₀ A₁ U₀ U₁ R₀ R₁ F₁ hA₀ hA₁ hU₀ hU₁ hR₀ hR₁ hF₁
    hA hUl hUh hRl hRh hFh Cj DC g Dg hCj hDC hg hDg G hSource a ha hgs hFinite Bg hBg hm hmg
    E D₀ D₁ Dg₀ Dg₁ hD₀ hD₁ hDg₀ hDg₁ hE hBgFixed hBgl ρmass mass hMass hLower G₀ S₀ hS₀ hReal
    off fBase fTop prev hoff hfBase hfTop hPrev rhs budget hA₀b hD₀b hA₁b hD₁b hDgb
    hU₀b hR₀b hG₀b hU₁b hR₁b hG₁b hF₁b hDg₀b hFbase
  obtain ⟨U,hU,hUrep,hUbound⟩ := hBound hP hb hbn (le_rfl : n+1 ≤ n+1) Y J hJ v hv hvS hVm hFiniteV
    A Z r p Q F H hZ hr hp hQ hF hH hA₀ hA₁ hU₀ hU₁ hR₀ hR₁ hF₁ hA hUl hUh hRl hRh hFh
    Cj DC g Dg hCj hDC hg hDg G hSource ha hgs hFinite Bg hBg hm hmg E hD₀ hD₁ hDg₁
    (fun i j => (hE i j).mono fun _ h => ⟨h.1,h.2.1,fun k hk => h.2.2.1 k (by omega),h.2.2.2⟩) hBgl
    hMass hLower G₀ S₀ hS₀ hReal hoff hfBase hfTop hPrev hA₀b hD₀b hA₁b hD₁b hDgb
    hU₀b hR₀b hG₀b hU₁b hR₁b hG₁b hF₁b
  let Yb := Y.restrictOrder hbn
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  let budget₀ (k : ℕ) := P^(k*(b+2))*Real.exp ((k:ℝ)*(θ b))
  have hFactor : P^a₀ ≤ budget₀ a₀ :=
    (pow_le_pow_right₀ hP₁ (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left a₀ (show 1 ≤ b+2 by omega))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hθ b))))
  let rhs₀ := fBase+0+(1:ℝ)*fBase
  have hRhs₀ : fBase ≤ rhs₀ := by dsimp only [rhs₀]; linarith only [hfBase]
  have hBudget₀ : 0 ≤ budget₀ a₀ := by dsimp only [budget₀]; positivity
  have hSmall : P^a₀*fBase ≤ budget₀ a₀*rhs₀ :=
    mul_le_mul hFactor hRhs₀ hfBase hBudget₀
  have hFsmall : fBase ≤ budget₀ a₀*fBase :=
    le_mul_of_one_le_left hfBase ((one_le_pow₀ hP₁).trans hFactor)
  have hAlow (j : Fin 3) : ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ b+2 → (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
      HasSpatialWeakDerivativesTo (b+2) (A j t) ∧
      (∀ k ≤ b+2, spatialWordMaximum (A j t) k ≤ A₀) ∧
      (∀ k ≤ b+2, spatialWordMaximum (A j t) k ≤ A₀) :=
    (hA j).mono fun _ h => ⟨fun l hl => h.1 l (by omega),(fun l e hl => h.2.1 l e (by omega)),h.2.2.1,h.2.2.1⟩
  have hElow (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) : ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ b+1 → (E i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (a i j t)) ∧
      HasSpatialWeakDerivativesTo (b+1) (E i j t) ∧
      (∀ k ≤ b, spatialWordMaximum (E i j t) k ≤ D₀) ∧
      (∀ k ≤ b+1, spatialWordMaximum (E i j t) k ≤ D₀) :=
    (hE i j).mono fun _ h => ⟨fun l hl => h.1 l (by omega),(fun l e hl => h.2.1 l e (by omega)),fun k hk => h.2.2.1 k (by omega),h.2.2.1⟩
  obtain ⟨U₀',hU₀',hU₀rep,hU₀bound⟩ := hBound hP hb le_rfl (Nat.le_succ b) Yb J hJ v hv hvS hVm
    (fun j l hl => hFiniteV j l (hl.trans hbn)) A Z r p Q F H
    (hZ.mono hbn) (hr.mono hbn) (hp.mono hbn) (fun i => (hQ i).mono hbn)
    (fun i => (hF i).mono (Nat.succ_le_succ hbn)) hH hA₀ hA₀.le hU₀ hU₀ hR₀ hR₀ hfBase
    hAlow hUl hUl hRl hRl hFbase Cj DC g Dg hCj hDC hg hDg G hSource ha hgs
    (fun i j l hl => hFinite i j l (hl.trans (Nat.sub_le_sub_right (Nat.succ_le_succ hbn) 2))) Bg hBg hm hmg
    E hD₀ hD₀.le hDg₀ hElow hBgFixed hMass hLower G₀ S₀ hS₀ hReal
    (show 0 ≤ (1:ℝ) by norm_num) hfBase hfBase (le_refl (0:ℝ))
    hA₀b hD₀b (by simpa only [mul_one] using hA₀b.trans hFactor)
    (by simpa only [mul_one] using hD₀b.trans hFactor) (hDg₀b.trans hFactor)
    hU₀b hR₀b (by exact hG₀b) (hU₀b.trans hSmall) (hR₀b.trans hSmall)
    (by exact hG₀b.trans hSmall) hFsmall
  have hEq : U [] = U₀' [] := by
    apply (slabSpatialSlices T).symm.injective
    apply Lp.ext
    filter_upwards [hUrep,hU₀rep] with t h₁ h₂
    apply Lp.ext
    filter_upwards [h₁,h₂] with x hx hy
    exact hx.trans hy.symm
  have hNorm : labelTimeSobolevNorm U b = labelTimeSobolevNorm U₀' b := by
    unfold labelTimeSobolevNorm
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro k hk
    apply congrArg ((b.choose k:ℝ) * ·)
    apply Finset.sum_congr rfl
    intro d _
    let l := (List.ofFn d).map axis
    have hl : l.length ≤ b := by
      simpa only [l,List.length_map,List.length_ofFn] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    change ‖U l‖^2 = ‖U₀' l‖^2
    rw [hU.eq_of_base hU₀' hEq l (hl.trans (hbn.trans (Nat.le_succ n))) hl]
  refine ⟨U,hU,hUrep,?_,hUbound⟩
  rw [hNorm]
  refine hU₀bound.trans ?_
  have hExp : Real.exp ((d:ℝ)*θ b) ≤ P^e := he.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  change budget₀ d*rhs₀ ≤ _
  calc
    _ ≤ (P^(d*(b+2))*P^e)*(2*fBase) := by
      have hId : rhs₀ = 2*fBase := by dsimp only [rhs₀]; ring
      rw [hId]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity)
    _ ≤ (P^(d*(b+2))*P^e)*(P*fBase) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP hfBase) (by positivity)
    _ = _ := by rw [pow_succ,pow_add]; ring

end ChaplyginBlowup.Acoustic

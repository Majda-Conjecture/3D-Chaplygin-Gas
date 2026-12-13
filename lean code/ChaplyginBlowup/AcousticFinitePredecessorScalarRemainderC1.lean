import ChaplyginBlowup.AcousticFiniteMaterialMassRemainderC1
import ChaplyginBlowup.FiniteMaterialMassProducts

/-! The actual mass residual acquires the predecessor spatial jets by
the finite product bounds. The fixed low-order source controls the
factor paired with a high derivative on a background coefficient. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal Distributions InnerProductSpace RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 32000000 in
theorem AcousticDriveSolution.exists_finiteMaterialMassResidual_timeJets_from_predecessorC1 :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R : ℝ} {hT : 0 < T} {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ {c f f' : SpaceTime → ℝ} {v J u : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' J),
    ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)) →
    (∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), c z ≠ 0) →
    (∀ t ∈ Ioo 0 T, Differentiable ℝ (fun x : Space => v (t,x))) →
    ∀ (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c)
      (B r : TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v (t,x) i : ℂ)
    let g (w : SpaceTime) := conjugatingLogGradient a R w.2
    let γ (w : SpaceTime) := spatialDivergence v w-materialDerivative v c w/c w
    let p := Y.state.p
    let q := Y.state.q
    let z₀ (w : SpaceTime) := c w*p w
    let e (w : SpaceTime) := Y.source.p w+2*γ w*p w
    let d (w : SpaceTime) :=
      weightedScalarBase a R c f u w+weightedScalarOperator a R c γ v w (p w,q w)
    let bsource (w : SpaceTime) := c w*e w+timePartial c w*p w-
      ⟪spatialGradient c w,vectorFlux (c w) (v w) (q w) (p w)⟫_ℝ
    ∀ (hV : ∀ t j, MemLp (Sobolev.partialCoeff (axis j) (V t j)) ⊤ (volume : Measure Space)),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Z [] t x = (z₀ (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, U i [] t x = (u (t,x) i:ℂ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, B t x = (bsource (t,x):ℂ)) →
    (∀ᵐ t ∂τ, r t = B t-∑ i, Sobolev.scalarCoefficientL2 (hV t i) (Z [] t)) →
    MemLp e 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun w => vectorFlux (c w) (v w) (q w) (p w)) d →
    let A (j : Fin 3 ⊕ Bool) (t : ℝ) (x : Space) : ℂ :=
      match j with
      | .inl i => (-((c (t,x))⁻¹)*spatialGradient c (t,x) i:ℝ)
      | .inr false => ((c (t,x))⁻¹-1:ℝ)
      | .inr true => (⟪v (t,x),g (t,x)⟫_ℝ+γ (t,x):ℝ)
    let W (i : Fin 3) (x : Space) : ℂ := (-(conjugatingLogGradient a R x i):ℝ)
    (∀ j t, t ∈ Ioo 0 T → ContDiff ℝ ∞ (A j t)) →
    (∀ j (l : List Space), l.length ≤ n-2 → MemLp
      (fun z : SpaceTime => orderedDerivative l (A j z.1) z.2) ⊤ μ) →
    (∀ i, ContDiff ℝ ∞ (W i) ∧ MemLp (W i) ⊤ (volume : Measure Space)) →
    ∀ (w : Fin 3 → List Space → ℝ),
    (∀ i l x, ‖orderedDerivative l (W i) x‖ ≤ w i l) →
    (∀ j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A j z.1) z.2) μ) →
    ∀ (E : (Fin 3 ⊕ Bool) → ℝ → List Space → L²c) {A₀ A₁ W₁ X off base rhs : ℝ},
    0 < A₀ → 0 ≤ A₁ → 0 ≤ W₁ → 3 ≤ X → C ≤ X → 0 ≤ off → 0 ≤ base → 0 ≤ rhs →
    off*base ≤ rhs → (2:ℝ)^n ≤ X → (3:ℝ)^(n+2) ≤ X →
    A₀ ≤ X → A₁ ≤ X*off → W₁ ≤ X →
    (∀ j, ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n → (E j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A j t)) ∧
      HasSpatialWeakDerivativesTo n (E j t) ∧
      (∀ k ≤ b, spatialWordMaximum (E j t) k ≤ A₀) ∧
      (∀ k ≤ n, spatialWordMaximum (E j t) k ≤ A₁)) →
    (∀ i (I : List (Fin 3)), I.length ≤ n → w i (I.map axis) ≤ W₁) →
    (∀ (I : List (Fin 3)), I.length ≤ b → ‖F (I.map axis)‖ ≤ X*base ∧ ‖Z (I.map axis)‖ ≤ X*base ∧
      ∀ i, ‖Q i (I.map axis)‖ ≤ X*base) →
    (∀ (I : List (Fin 3)), I.length ≤ n → ‖F (I.map axis)‖ ≤ X*rhs ∧ ‖Z (I.map axis)‖ ≤ X*rhs ∧
      ∀ i, ‖Q i (I.map axis)‖ ≤ X*rhs ∧ ‖U i (I.map axis)‖ ≤ X*rhs) →
    ∃ S : List Space → TimeL2 T L²c,
      S [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n S ∧
      ∀ (I : List (Fin 3)), I.length ≤ n → ‖S (I.map axis)‖ ≤ X^7*rhs := by
  obtain ⟨C,hC,hProduct⟩ := exists_finite_weightedMaterialMass_timeJets_of_tame_products
  refine ⟨C,hC,?_⟩
  intro T a R hT b n hb hbn c f f' v J u Y hc hCne hv F Z Q U B r hF hZ hQ hU
    τ μ V g γ p q z₀ e d bsource hV hF₀ hZ₀ hQ₀ hU₀ hB₀ hr he hd hEq
    A W hAs hLow hW w hWword hAm E A₀ A₁ W₁ X off base rhs
    hA₀ hA₁ hW₁ hX hCX hoff hbase hrhs hOffBase hpow₂ hpow₃ hA₀cap hA₁cap hW₁cap hE hWcap
    hField₀ hField₁
  classical
  have hAs' (j : Fin 3 ⊕ Bool) : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (A j t) :=
    (ae_timeInterior T).mono fun t ht => hAs j t ht
  have hWeightMeas (i : Fin 3) (l : List Space) :
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (W i) z.2) μ := by
    have h := contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ l (hW i).1.contDiffOn)
    exact (h.continuous.comp continuous_snd).aestronglyMeasurable
  have hrOrig := Y.finiteMaterialMassResidual_on_slab_ae_eq_contDiffOne (a := a) (R := R) (f := f) (u := u)
    hc hCne hv (Z []) B r hV hZ₀ hB₀ hr he hd hEq
  let H (j : Fin 3 ⊕ Bool) : List Space → TimeL2 T L²c :=
    match j with
    | .inl i => Q i
    | .inr false => F
    | .inr true => Z
  have hH₀ (j : Fin 3 ⊕ Bool) (l : List (Fin 3)) (hl : l.length ≤ b) : ‖H j (l.map axis)‖ ≤ X*base := by
    rcases j with i | j
    · exact (hField₀ l hl).2.2 i
    · cases j
      · exact (hField₀ l hl).1
      · exact (hField₀ l hl).2.1
  have hH₁ (j : Fin 3 ⊕ Bool) (l : List (Fin 3)) (hl : l.length ≤ n) : ‖H j (l.map axis)‖ ≤ X*rhs := by
    rcases j with i | j
    · exact ((hField₁ l hl).2.2 i).1
    · cases j
      · exact (hField₁ l hl).1
      · exact (hField₁ l hl).2.1
  have hX₁ := (by norm_num : (1:ℝ) ≤ 3).trans hX
  have hX₀ := zero_le_one.trans hX₁
  have hX₂ := (by norm_num : (2:ℝ) ≤ 3).trans hX
  have hThree (k : ℕ) (hk : k ≤ n+2) : (3:ℝ)^k ≤ X :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans hpow₃
  have hWord₀ (j : Fin 3 ⊕ Bool) : ‖timeSpatialWordControl (H j) b‖ ≤ X^2*base := by
    have h := norm_timeSpatialWordControl_le_of_wordNorm (H j) b (mul_nonneg hX₀ hbase)
      (fun k hk l => hH₀ j (List.ofFn l) (by simpa only [List.length_ofFn] using hk))
    refine h.trans ?_
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hThree (b+1) (by omega)) (mul_nonneg hX₀ hbase)
  have hWord₁ (j : Fin 3 ⊕ Bool) : ‖timeSpatialWordControl (H j) n‖ ≤ X^2*rhs := by
    have h := norm_timeSpatialWordControl_le_of_wordNorm (H j) n (mul_nonneg hX₀ hrhs)
      (fun k hk l => hH₁ j (List.ofFn l) (by simpa only [List.length_ofFn] using hk))
    refine h.trans ?_
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hThree (n+1) (by omega)) (mul_nonneg hX₀ hrhs)
  have hSum (i : Fin 3) (l : List (Fin 3)) (hl : l.length ≤ n) : ‖(Q i+U i) (l.map axis)‖ ≤ X^2*rhs := by
    obtain ⟨hQi,hUi⟩ := (hField₁ l hl).2.2 i
    change ‖Q i (l.map axis)+U i (l.map axis)‖ ≤ _
    calc
      _ ≤ X*rhs+X*rhs := (norm_add_le _ _).trans (add_le_add hQi hUi)
      _ = 2*(X*rhs) := by ring
      _ ≤ X^2*rhs := by
        rw [pow_two,mul_assoc]
        exact mul_le_mul_of_nonneg_right hX₂ (by positivity)
  have hRhsPow : 0 ≤ X^2*rhs := by positivity
  obtain ⟨S,hS₀,hS,hNorm⟩ := hProduct b n hb hbn a R c γ f v u q z₀ r hrOrig
    F Z Q U hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ hAs' (fun i _ => (hW i).1) hLow (fun i _ => (hW i).2)
    w (fun i _ => hWword i) hAm hWeightMeas
    E hA₀ hA₁ hW₁ hRhsPow hE hWord₀ hWord₁ hWcap hSum
  refine ⟨S,hS₀,hS,?_⟩
  intro l hl
  exact (hNorm l hl).trans (by
    have h₂ : (2:ℝ)^l.length ≤ X :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans hpow₂
    have h₃ : (3:ℝ)^(l.length+2) ≤ X := hThree _ (by omega)
    have hA₁term : A₁*(X^2*base) ≤ X^3*rhs := calc
      _ ≤ (X*off)*(X^2*base) := mul_le_mul_of_nonneg_right hA₁cap (by positivity)
      _ = X^3*(off*base) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hOffBase (by positivity)
    have hA₀term : A₀*(X^2*rhs) ≤ X^3*rhs :=
      (mul_le_mul_of_nonneg_right hA₀cap (by positivity)).trans_eq (by ring)
    have hTame : A₁*(X^2*base)+A₀*(X^2*rhs) ≤ X^4*rhs := calc
      _ ≤ X^3*rhs+X^3*rhs := add_le_add hA₁term hA₀term
      _ = 2*(X^3*rhs) := by ring
      _ ≤ X*(X^3*rhs) := mul_le_mul_of_nonneg_right hX₂ (by positivity)
      _ = _ := by ring
    have hTerm : (2:ℝ)^l.length*C*(A₁*(X^2*base)+A₀*(X^2*rhs)) ≤ X^6*rhs := calc
      _ ≤ (X*X)*(X^4*rhs) := mul_le_mul (mul_le_mul h₂ hCX hC.le hX₀) hTame (by positivity) (by positivity)
      _ = _ := by ring
    have hWeight : ((2:ℝ)^l.length*(3:ℝ)^(l.length+2))*(W₁*(X^2*rhs)) ≤ X^5*rhs := calc
      _ ≤ (X*X)*(X*(X^2*rhs)) := mul_le_mul (mul_le_mul h₂ h₃ (by positivity) hX₀)
        (mul_le_mul_of_nonneg_right hW₁cap (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
    have hXsix : X ≤ X^6 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hX₁ (by decide : (1:ℕ) ≤ 6))
    have hFbound : ‖F (l.map axis)‖ ≤ X^6*rhs :=
      (hField₁ l hl).1.trans (mul_le_mul_of_nonneg_right hXsix hrhs)
    calc
      _ ≤ X^6*rhs+X^6*rhs+X^6*rhs := add_le_add (add_le_add hFbound hTerm)
        (hWeight.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX₁ (by decide : (5:ℕ) ≤ 6)) hrhs))
      _ = 3*(X^6*rhs) := by ring
      _ ≤ X*(X^6*rhs) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = _ := by ring)

end ChaplyginBlowup.Acoustic

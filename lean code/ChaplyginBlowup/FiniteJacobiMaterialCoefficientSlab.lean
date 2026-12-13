import ChaplyginBlowup.JacobiMaterialCoefficientBackgroundC2
import ChaplyginBlowup.FiniteClampedSpatialCoefficient

/-! The actual material derivative rows with a finite background
Sobolev budget. The Hardy contribution of the momentum residual
is evaluated at the same background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 14000000 in
theorem exists_finite_regularJacobiMaterialCoefficient_slab_contDiffTwo (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ dFixed d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, b ≤ n → ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiffOn ℝ 2 c O → ContDiffOn ℝ 2 v O →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    let e := momentumResidual (fun z => (c z)⁻¹) v
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => e (t,x))) →
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => E l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    let B (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    let raw (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
      let f := jacobiBesselValueCoefficient a R v i j
      Complex.ofReal (directional (1,0) f (t,x))+∑ k : Fin 3,
        partialCoeff (axis k) (fun y => (f (t,y) : ℂ)) x*(v (t,x) k : ℂ)
    let A (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) : Space → ℂ :=
      if t ∈ Ioo 0 T then raw i j t else 0
    (∀ᵐ t ∂timeMeasure T, ∀ i j, A i j t = raw i j t) ∧
    (∀ i j t, ContDiff ℝ ∞ (A i j t) ∧ MemLp (A i j t) ⊤ (volume : Measure Space)) ∧
    ∃ (s : Fin 3 → (Bool × Fin 3) → List Space → ℝ)
      (U : Fin 3 → (Bool × Fin 3) → ℝ → List Space → HilbertSpatialL2 ℂ),
      (∀ i j l, 0 ≤ s i j l) ∧
      (∀ i j l, l.length+2 ≤ n+1 → ∀ t x, ‖orderedDerivative l (A i j t) x‖ ≤ s i j l) ∧
      (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) ∧
      ∀ i j, ∀ᵐ t ∂timeMeasure T,
          (∀ l : List Space, l.length ≤ n+1 → (U i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A i j t)) ∧
          HasSpatialWeakDerivativesTo (n+1) (U i j t) ∧
          (∀ k ≤ b+1, spatialWordMaximum (U i j t) k ≤ P^dFixed) ∧
          (∀ k ≤ n+1, spatialWordMaximum (U i j t) k ≤
            P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1)) := by
  obtain ⟨dFixed,d,hBounds⟩ := exists_jacobiMaterialCoefficients_weakWords_of_background_contDiffTwo (b+1) a₀ (by omega) 3 (by decide)
  refine ⟨dFixed,d,?_⟩
  intro T P a R hT hP hR ha n hbn O hO hSO c v hc hv hcS hvS e hEs hDecay G Γ E hG hE hG₀ hE₀ B hBase raw A
  let I := Ioo (0:ℝ) T
  let V := I ×ˢ (univ : Set Space)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_univ
  have hSub : V ⊆ O := fun z hz => hSO ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hB (j : ℕ) : 0 ≤ B j := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hLow : (3:ℝ)^(b+1+1)*B (b+1) ≤ P^a₀ :=
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : b+1+1 ≤ b+3))
      (weightedInverseBackgroundSobolevNorm_monotone G Γ E (Nat.le_succ (b+1))) (hB _) (by positivity)).trans hBase
  obtain ⟨hRawSmooth,hMeas,U,hU⟩ := hBounds hP hO hSO c v hc hv hcS hvS hEs hDecay (n+1)
    (Nat.succ_le_succ hbn) G Γ E hG hE hG₀ hE₀ a hR ha hLow
  let cap := P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1)
  have hCap₀ : 0 ≤ cap := mul_nonneg (by positivity) (hB _)
  have hCast : ((n+1:ℕ):ℝ)+1 = (n:ℝ)+2 := by push_cast; ring
  have hA (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (ht : t ∈ I) : A i j t = raw i j t := if_pos ht
  have outside (i : Fin 3) (j : Bool × Fin 3) {t : ℝ} (ht : t ∉ I) :
      A i j t = fun _ : Space => (0:ℂ) := by
    change (if t ∈ I then raw i j t else 0) = _
    rw [if_neg ht] <;> rfl
  have hSmooth (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) : ContDiff ℝ ∞ (A i j t) := by
    by_cases ht : t ∈ I
    · rw [hA i j t ht]
      exact hRawSmooth i j t ht
    · rw [outside i j ht]
      exact contDiff_const
  have hJet (i : Fin 3) (j : Bool × Fin 3) (t : I) :=
    hU i j t t.property
  have hCaps (i : Fin 3) (j : Bool × Fin 3) :=
    exists_finite_spatialCoefficient_word_caps (n+1) (fun (t : I) => A i j t)
      (fun t => U i j t) (fun t => hSmooth i j t) (fun t => (hJet i j t).2.1)
      (fun t l hl => by rw [hA i j t t.property]; exact (hJet i j t).1 l hl) hCap₀
      (fun t k hk => by simpa only [cap,hCast] using (hJet i j t).2.2.2 k hk)
  choose s hs₀ hs using hCaps
  have hPoint (i : Fin 3) (j : Bool × Fin 3) (l : List Space) (hl : l.length+2 ≤ n+1)
      (t : ℝ) (x : Space) : ‖orderedDerivative l (A i j t) x‖ ≤ s i j l := by
    by_cases ht : t ∈ I
    · exact hs i j l hl ⟨t,ht⟩ x
    · rw [outside i j ht,orderedDerivative_zero,Pi.zero_apply,norm_zero]
      exact hs₀ i j l
  refine ⟨(ae_timeInterior T).mono (fun t ht i j => hA i j t ht),?_,s,U,hs₀,hPoint,?_,?_⟩
  · intro i j t
    refine ⟨hSmooth i j t,memLp_top_of_bound (hSmooth i j t).continuous.aestronglyMeasurable
      (s i j []) ?_⟩
    exact Eventually.of_forall fun x => hPoint i j [] (by simp only [List.length_nil]; omega) t x
  · intro i j l
    apply (hMeas i j l).congr
    rw [← slabVolume_eq_prod T]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime)) hV.measurableSet] with z hz
    change orderedDerivative l (raw i j z.1) z.2 = orderedDerivative l (A i j z.1) z.2
    rw [hA i j z.1 hz.1]
  · intro i j
    filter_upwards [ae_timeInterior T] with t ht
    rw [hA i j t ht]
    have h := hU i j t ht
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro w hw
    simpa only [B,hCast] using h.2.2.2 w hw

theorem exists_finite_regularJacobiMaterialCoefficient_slab (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ dFixed d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, b ≤ n → ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    let e := momentumResidual (fun z => (c z)⁻¹) v
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => E l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    let B (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    let raw (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
      let f := jacobiBesselValueCoefficient a R v i j
      Complex.ofReal (directional (1,0) f (t,x))+∑ k : Fin 3,
        partialCoeff (axis k) (fun y => (f (t,y) : ℂ)) x*(v (t,x) k : ℂ)
    let A (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) : Space → ℂ :=
      if t ∈ Ioo 0 T then raw i j t else 0
    (∀ᵐ t ∂timeMeasure T, ∀ i j, A i j t = raw i j t) ∧
    (∀ i j t, ContDiff ℝ ∞ (A i j t) ∧ MemLp (A i j t) ⊤ (volume : Measure Space)) ∧
    ∃ (s : Fin 3 → (Bool × Fin 3) → List Space → ℝ)
      (U : Fin 3 → (Bool × Fin 3) → ℝ → List Space → HilbertSpatialL2 ℂ),
      (∀ i j l, 0 ≤ s i j l) ∧
      (∀ i j l, l.length+2 ≤ n+1 → ∀ t x, ‖orderedDerivative l (A i j t) x‖ ≤ s i j l) ∧
      (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) ∧
      ∀ i j, ∀ᵐ t ∂timeMeasure T,
          (∀ l : List Space, l.length ≤ n+1 → (U i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A i j t)) ∧
          HasSpatialWeakDerivativesTo (n+1) (U i j t) ∧
          (∀ k ≤ b+1, spatialWordMaximum (U i j t) k ≤ P^dFixed) ∧
          (∀ k ≤ n+1, spatialWordMaximum (U i j t) k ≤
            P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1)) := by
  obtain ⟨dFixed,d,h⟩ := exists_finite_regularJacobiMaterialCoefficient_slab_contDiffTwo b a₀ hb
  refine ⟨dFixed,d,?_⟩
  intro T P a R hT hP hR ha n hbn O hO hSlab c v hc hv e
  let I := Icc (0:ℝ) T
  have hSlice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (u : SpaceTime → F) (hu : ContDiffOn ℝ ∞ u O) (t : I) :
      ContDiff ℝ ∞ (fun x => u (t,x)) :=
    contDiffOn_univ.mp (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  let H := chaplyginEnthalpy (fun z => (c z)⁻¹)
  have hH : ContDiffOn ℝ ∞ H O := by
    have hForm : H = fun z => (1-(c z)^2)/2 := funext fun z => by simp only [H,chaplyginEnthalpy,inv_inv]
    rw [hForm]
    exact (contDiffOn_const.sub (hc.pow 2)).div_const 2
  have he : ContDiffOn ℝ ∞ e O :=
    (materialDerivative_contDiffOn hO hv hv).add (spatialGradient_contDiffOn hO hH)
  exact h hT hP hR ha hbn hO hSlab c v
    (hc.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hSlice c hc) (hSlice v hv) (hSlice e he)

end ChaplyginBlowup.Acoustic

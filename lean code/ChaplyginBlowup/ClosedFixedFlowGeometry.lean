import ChaplyginBlowup.ClosedSlabFiniteFlowGeometry
import ChaplyginBlowup.FixedFlowSlabSobolevC1

/-! The actual forward and inverse flow at the fixed orders of the
linear estimate, obtained from the closed particle path. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem exists_fixedFlowGeometry_of_closed_particle_flow (b a : ℕ) :
    ∃ e : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (t : ℝ) := (Φ t).symm
    ClosedSlabFlowRegularity T X v →
    ∀ (Ftime : SmoothTimeField I Space Space) {path : Space → Trace T Space},
    ContDiff ℝ ∞ path →
    (∀ (t : I) x, Ftime.field t x = v (t,x)) →
    (∀ x (t : I), path x t = X (t,x)) →
    (∀ x, path x = (ContinuousLinearMap.const ℝ I) x+EulerContinuousTimeIntegral.integral T hT.le (Ftime.superposition (path x))) →
    (∀ x, X (0,x) = x) →
    (∀ (t : I) x, 0 < (velocityJacobian X (t,x)).det) →
    ∀ {K Lv : ℝ}, 1 ≤ K → 1 ≤ Lv → 1+T ≤ P^a → K ≤ P^a → Lv ≤ P^a →
    (∀ z ∈ slab, ‖velocityJacobian X z‖ ≤ K) →
    (∀ z ∈ slab, ‖inverseFlowJacobian X z‖ ≤ K) →
    (∀ t : I, ContDiff ℝ ∞ (Y t : Space → Space)) →
    (∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ Lv) →
    ∀ {c γ : SpaceTime → ℝ} (Bg : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)) (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E ≤ P^a →
    ∃ d J N : ℝ, 0 < d ∧ 1 ≤ J ∧ 0 < N ∧ J ≤ P^e ∧ N ≤ P^e ∧
      ∀ F ∈ ({Φ,Y} : Set (ℝ → Space ≃ₜ Space)), ∀ t : I,
        ContDiff ℝ ∞ (F t : Space → Space) ∧
        (∀ x, d ≤ (fderiv ℝ (F t : Space → Space) x).det) ∧
        (volume : Measure Space).map (F t) ≤ ENNReal.ofReal J • volume ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ (F t : Space → Space) x-1)) (b+2) N ∧
        ∀ j, 1 ≤ j → j ≤ b → ∀ x, ‖iteratedFDeriv ℝ j (F t : Space → Space) x‖ ≤ (P^e)^j := by
  obtain ⟨g,_,hGeometry⟩ := completeFlow_closed_physicalSobolev_geometry_low_high a (b+2) (by omega)
  obtain ⟨p,hDerivative⟩ := exists_fixedFlow_spatial_derivativeCap b g
  let e := max (6*g+3) (max g p)
  refine ⟨e,?_⟩
  intro T P hT hP Φ v I slab X Y hFlow Ftime path hPath hField hPathRep hPathEq hStart hDet
    K Lv hK hLv hTP hKP hLvP hForward hBackward hY hGrad c γ Bg Γ E hBg hΓ hBg₀ hΓ₀ hc hγ hLow
  obtain ⟨d,J,K',L,N,N',hd,hJ,hK',hL,hN,hN',hJcap,hKcap,_,hNcap,_,hGeo⟩ :=
    hGeometry hT hP hFlow Ftime hPath hField hPathRep hPathEq hDet hK hLv hTP hKP hLvP
      hForward hBackward (fun t x => Y t x) hY (fun t => (Φ t).apply_symm_apply)
      (fun t => (Φ t).symm_apply_apply) hGrad (b+2) le_rfl Bg Γ E hBg hΓ hBg₀ hΓ₀ hc hγ hLow
  have hP₁ := one_le_two.trans hP
  have hg : g ≤ e := (le_max_left _ _).trans (le_max_right _ _)
  have hp : p ≤ e := (le_max_right _ _).trans (le_max_right _ _)
  have hJp : J ≤ P^e := calc
    J ≤ 6*K'^6 := hJcap
    _ ≤ P^3*(P^g)^6 := mul_le_mul
      ((by norm_num : (6:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ zero_le_two hP 3))
      (pow_le_pow_left₀ (zero_le_one.trans hK') hKcap 6) (by positivity) (by positivity)
    _ = P^(6*g+3) := by rw [← pow_mul,← pow_add,add_comm,mul_comm g 6]
    _ ≤ P^e := pow_le_pow_right₀ hP₁ (le_max_left _ _)
  let t₀ : I := ⟨0,left_mem_Icc.mpr hT.le⟩
  have hY₀ (x : Space) : Y t₀ x = x := (hStart (Y t₀ x)).symm.trans ((Φ t₀).apply_symm_apply x)
  have hOne (F : Space → Space) {s t : I} (hF : (fun x => X (t,Y s x)) = F) :
      ContDiff ℝ ∞ F ∧ (∀ x, d ≤ (fderiv ℝ F x).det) ∧
        (volume : Measure Space).map F ≤ ENNReal.ofReal J • volume ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ F x-1)) (b+2) N ∧
        ∀ j, 1 ≤ j → j ≤ b → ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ (P^e)^j := by
    obtain ⟨hFgeom,_,hCoord,_⟩ := hGeo s t
    change hasPhysicalCompositionBounds (fun x => X (t,Y s x)) (b+2) d J K' L N at hFgeom
    change CoordinateL2Bound (fun x => spatialOperatorEntries
      (fderiv ℝ (fun y => X (t,Y s y)) x-1)) (b+2) N at hCoord
    rw [hF] at hFgeom hCoord
    refine ⟨hFgeom.1,hFgeom.2.1,hFgeom.2.2.1,hCoord,?_⟩
    intro j hj hjb x
    exact (hDerivative hP hN.le hNcap F hFgeom.1 hCoord j hj (by omega) x).trans
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hP₁ hp) j)
  refine ⟨d,J,N,hd,hJ,hN,hJp,hNcap.trans (pow_le_pow_right₀ hP₁ hg),?_⟩
  intro F hF t
  rcases hF with hF | hF
  · cases hF
    exact hOne _ (s := t₀) (t := t) (funext fun x => congrArg (fun y => X (t,y)) (hY₀ x))
  · have hEq : F = Y := hF
    subst F
    exact hOne _ (s := t) (t := t₀) (funext fun x => hStart (Y t x))

end ChaplyginBlowup.Acoustic

import ChaplyginBlowup.ClosedSlabFiniteFlowGeometry
import ChaplyginBlowup.PhysicalPiolaCoefficientsFromFiniteBackground

/-! Momentum, mass, and both Piola coefficients on the same closed-slab
flow, retaining the original fixed and high-order budgets. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open Sobolev TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 6500000 in
theorem exists_physicalPiola_coefficients_of_closed_particle_flow (a₀ : ℕ) :
    ∃ e : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {X v : SpaceTime → Space}, ClosedSlabFlowRegularity T X v →
    ∀ (Ftime : SmoothTimeField (Icc (0:ℝ) T) Space Space) {path : Space → Trace T Space},
    ContDiff ℝ ∞ path →
    (∀ (t : Icc (0:ℝ) T) x, Ftime.field t x = v (t,x)) →
    (∀ x (t : Icc (0:ℝ) T), path x t = X (t,x)) →
    (∀ x, path x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (Ftime.superposition (path x))) →
    (∀ x, X (0,x) = x) →
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    (∀ (t : I) x, 0 < (velocityJacobian X (t,x)).det) →
    ∀ {K Lv : ℝ}, 1 ≤ K → 1 ≤ Lv → 1+T ≤ P^a₀ → K ≤ P^a₀ → Lv ≤ P^a₀ →
    (∀ z ∈ slab, ‖velocityJacobian X z‖ ≤ K) → (∀ z ∈ slab, ‖inverseFlowJacobian X z‖ ≤ K) →
    ∀ (back : I → Space → Space), (∀ s, ContDiff ℝ ∞ (back s)) →
    (∀ (s : Icc (0:ℝ) T) x, X (s,back s x) = x) → (∀ s x, back s (X (s,x)) = x) →
    (∀ (t : I) x, ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ Lv) →
    ∀ k, 4 ≤ k →
    ∀ {c γ : SpaceTime → ℝ} (Bg : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)) (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (k+2) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (k+1) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) → (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    let H (k : ℕ) := weightedInverseBackgroundSobolevNorm k Bg Γ E
    (3:ℝ)^5*H 4 ≤ P^a₀ →
    let N := P^(e*(k+1))*Real.exp ((e:ℝ)*(((k:ℝ)+1)^3*Real.log ((k:ℝ)+2)))*H k
    let ρ (z : SpaceTime) := (c z)⁻¹
    ∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) k N ∧
      CoordinateL2Bound (fun x => lagrangianMass X ρ (t,x)-1) k N ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian v (t,X (t,x)))) k N ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (velocitySkew v (t,X (t,x))+
        conjugatingTransport a R v (t,X (t,x)) • 1)) k N := by
  obtain ⟨g,_,geometry⟩ := completeFlow_closed_physicalSobolev_geometry_low_high a₀ 4 (by decide)
  obtain ⟨e,coefficients⟩ := exists_physicalPiolaFlow_orderCost a₀ g
  refine ⟨e,?_⟩
  intro T P a R hT hP hR ha X v hFlow Ftime path hPath hAX hPX hEq hStart I slab hPos K Lv
    hK hLv hTP hKP hLvP hF hG back hBack hXV hVX hLow k hk c γ
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hc hvx hγ hRange H hBase N ρ
  let V (j : ℕ) := (3:ℝ)^(j+1)*H j
  have hJet (j : ℕ) (hj : j ≤ k) := pressureBackground_derivative_norms_of_SobolevTrace j Bg Γ E
    (fun t l u hl => hBg t l u (hl.trans_le (Nat.add_le_add_right hj 2)))
    (fun t l u hl => hΓ t l u (hl.trans_le (Nat.add_le_add_right hj 1))) hBg₀ hΓ₀ hvx hc hγ
  have hV (j : ℕ) (hj : j ≤ k) : 0 < V j := mul_pos (by positivity) (zero_lt_one.trans_le (hJet j hj).1)
  have hCost (j : ℕ) (hj : j ≤ k) : (3:ℝ)^j*H j ≤ V j :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (zero_le_one.trans (hJet j hj).1)
  have hBase' : H 4 ≤ P^a₀ := (le_mul_of_one_le_left (zero_le_one.trans (hJet 4 hk).1)
    (by norm_num : (1:ℝ) ≤ 3^5)).trans hBase
  have geometryData := geometry hT hP hFlow Ftime hPath hAX hPX hEq hPos hK hLv
    hTP hKP hLvP hF hG back hBack hXV hVX hLow k hk Bg Γ E hBg hΓ hBg₀ hΓ₀ hc hγ hBase'
  obtain ⟨d,J,K',L,N₀,N₁,_,hJ,hK',_,hN₀,hN₁,hJK,hK'g,_,hNb,hNh,hGeo⟩ := geometryData
  let t₀ : I := ⟨0,left_mem_Icc.mpr hT.le⟩
  have hBack₀ (x : Space) : back t₀ x = x := (hStart (back t₀ x)).symm.trans (hXV t₀ x)
  intro t
  let throughZero (x : Space) := X (t,back t₀ x)
  have eq : throughZero = (fun x => X (t,x)) :=
    funext fun x => congrArg (fun y : Space => X (t,y)) (hBack₀ x)
  obtain ⟨hPhys₄,hPhys,hJac₄,hJac⟩ := hGeo t₀ t
  change hasPhysicalCompositionBounds throughZero 4 d J K' L N₀ at hPhys₄
  change hasPhysicalCompositionBounds throughZero k d J K' L N₁ at hPhys
  change CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ throughZero x-1)) 4 N₀ at hJac₄
  change CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ throughZero x-1)) k N₁ at hJac
  rw [eq] at hPhys₄ hPhys hJac₄ hJac
  have hInput (j : ℕ) (hj : j ≤ k) :
      (∀ i ≤ j, MemLp (iteratedFDeriv ℝ i (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ i (fun x => c (t,x)-1)) 2 volume ≤ V j) ∧
      ∀ i ≤ j+1, MemLp (iteratedFDeriv ℝ i (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ i (fun x => v (t,x))) 2 volume ≤ V j := by
    obtain ⟨hVel,hSound,_⟩ := (hJet j hj).2 t
    exact ⟨fun i hi => ⟨(hSound i hi).1,(hSound i hi).2.trans (hCost j hj)⟩,hVel⟩
  exact coefficients hP hR ha hk hK' hJ hK'g hJK hN₀ hN₁ (hV 4 hk) (hV k le_rfl) (hJet k le_rfl).1
    hNb hNh hBase le_rfl X v c t (hc t) (hvx t) (hRange t) hPhys₄ hPhys hJac₄ hJac (hInput 4 hk) (hInput k le_rfl)

end ChaplyginBlowup.Acoustic

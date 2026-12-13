import ChaplyginBlowup.JacobiMaterialFlowTraceClosedRates
import ChaplyginBlowup.CorrectedFlowFixedTraceEstimate
import ChaplyginBlowup.CorrectedFixedPhysicalVelocityTrace

/-! Take the time trace of the original z via its weak material
derivative, along the same flow, and then recover the physical velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 19000000 in
theorem exists_fixed_velocityTrace_after_materialFlow_closedRates
    {T κ d B Bv G : ℝ} {m : ℕ} (hT : 0 < T)
    (hκ : 0 < κ) (hd : 0 ≤ d) (hB : 0 ≤ B) (hBv : 0 ≤ Bv) (hG : 0 ≤ G)
    (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) (c : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (y : SpaceTime) := Φ y.1 y.2
    let Y (y : SpaceTime) := (Φ y.1).symm y.2
    let ρ (y : SpaceTime) := (c y)⁻¹
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    ContinuousOn X slab → ContinuousOn Y slab → Measurable Y → ContinuousOn ρ slab →
    ContinuousOn (lagrangianMass X ρ) slab →
    ContDiffOn ℝ 1 Y (slabInterior T) → ContDiffOn ℝ 1 c (slabInterior T) →
    ContDiffOn ℝ 1 (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) (slabInterior T) →
    Measurable c → (∀ y ∈ (slabInterior T : Set SpaceTime), 0 < c y) →
    ContinuousOn v (slabInterior T) → ContinuousOn (spatialDivergence v) (slabInterior T) →
    ContinuousOn γ (slabInterior T) → MemLp γ ⊤ μ →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (flowLift X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,x))
      (γ (flowLift X (t,x))*lagrangianMass X ρ (t,x)) I (t:ℝ)) →
    (∀ y ∈ slab, 0 < lagrangianMass X ρ y) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    (∀ t : I, MeasurePreserving (Φ t)
      (massMeasure (fun x => lagrangianMass X ρ (t,x))) (massMeasure (fun x => ρ (t,x)))) →
    (∀ y ∈ slab, κ ≤ ρ y ∧ ρ y ≤ d) →
    (∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Bg l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ (k : Fin 3) (w : List (Fin 3)), w ≠ [] → w.length ≤ m →
      let a := orderedDerivative (spacetimeSpatialWord (w.map axis)) (fun y => v y k)
      MemLp a ∞ μ ∧ ∀ᵐ y ∂μ, ‖a y‖ ≤ Bv) →
    (∀ᵐ y ∂μ, ‖γ y/2‖ ≤ G) →
    let A (t : I) (l : List Space) := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
    (∀ (t : I) (l : List Space), l.length ≤ m → MemLp (A t l) ∞ (volume : Measure Space)) →
    (∀ (t : I) (l : List Space), l.length < m →
      ContDiff ℝ 1 (A t l) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (A t l) x‖ ≤ D) →
    (∀ l : List Space, l.length ≤ m → ∀ (s : I) (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝 s, ∀ x, ‖A t l x-A s l x‖ ≤ ε) →
    (∀ (t : I) (l : List (Fin 3)), l ≠ [] → l.length ≤ m → ∀ᵐ x ∂volume, ‖A t (l.map axis) x‖ ≤ B) →
    ∀ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ),
    (∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) →
    ∀ (u g₁ Dz : MassSlabL2 T ρ), IsPhysicalSlabProjection ρ false (N g₁) (N (Q g₁)) →
    let z := u-Q g₁
    IsWeakMassMaterialDerivative ρ v z Dz →
    ∀ {Lz LD : ℝ}, HasSlabSobolevBounds m m (N z) Lz Lz → HasSlabSobolevBounds m m (N Dz) LD LD →
    ∀ (S : List Space → Trace T SpatialL2), (∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t)) →
    traceToLp hT.le (S []) = N g₁ →
    let C := (1+(2:ℝ)^m*B/κ)^m*((κ+d)/κ)
    let L := Real.sqrt d*Lz
    let D := Real.sqrt d*LD
    ∃ W V U : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧ traceToLp hT.le (W []) = N z ∧
      traceToLp hT.le (V []) = N (Q g₁) ∧ (∀ l, U l = W l+V l) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) ∧
      (S [] (leftEndpoint hT.le) = 0 → U [] (leftEndpoint hT.le) = W [] (leftEndpoint hT.le)) ∧
      ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*((2:ℝ)^m*(Real.sqrt κ)⁻¹*
        (L/Real.sqrt T+Real.sqrt T*(D+(3*(2:ℝ)^m*Bv+G)*L))+(2:ℝ)^m*C*‖spatialSobolevTraceSize S m‖) := by
  intro I slab X Y ρ γ μ hX hY hYm hρc hMassC hYd hc hMassInv hcm hPos hv hDiv hγc hγ
    hODE hRate hMassPos hPres hChange hRange hWord hvS hcS hρS Bg hBg hBg₀ hVcap hΓcap
    A hA hAder hAt hAcap N Q hN u g₁ Dz hProj z hDz Lz LD hz hF S hS hS₀ C L D
  obtain ⟨Z,J,W,hZ₀,hJ₀,hZ,hJ,_,hZnorm,_,hJnorm,hEq,hW,hTraceBound,_⟩ :=
    exists_correctedFlowTrace_of_massMaterialSobolev_closedRates (A := d) hT hκ Φ
      (v := v) (c := c) hX hY hYm hρc hMassC hYd hc hMassInv hcm hPos hv hDiv hγc hγ
      hODE hRate hMassPos hPres hChange hRange hWord hvS hcS Bg hBg hBg₀ N hN z Dz hDz hz hF
  have hW₀ := hEq [] (Nat.zero_le m)
  rw [hZ₀,(slabSpatialSlices T).symm_apply_apply] at hW₀
  have hρRange (t : I) (x : Space) : κ ≤ ρ (t,x) ∧ ρ (t,x) ≤ d := hRange (t,x) ⟨t.property,mem_univ x⟩
  obtain ⟨U,V,hU,hV,hSum,hV₀,_,hRep,hInit,hUsize⟩ :=
    exists_velocityTrace_of_fixed_corrected_field hT hκ hd hB ρ hρS hρRange hA hAder hAt hAcap
      N Q hN u g₁ hProj W S hW hS hW₀ hS₀
  have hρae : ∀ᵐ y ∂slabVolume T, κ ≤ ρ y ∧ ρ y ≤ d :=
    (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono
      (fun z hz => hRange z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
  obtain ⟨_,hZm⟩ := massSpatialWord_properties (hρae.mono fun _ h => h.2) z (N z) (hN z) Z hZ₀ hZ
  obtain ⟨_,hJm⟩ := massSpatialWord_properties (hρae.mono fun _ h => h.2) Dz (N Dz) (hN Dz) J hJ₀ hJ
  have hΓ : MemLp (fun y => γ y/2) ∞ μ := by
    simpa only [div_eq_mul_inv,mul_comm] using hγ.const_mul ((2:ℝ)⁻¹)
  have hWsize := fixedCorrectedFlowTrace_physicalSize hT hκ hd hBv hG ρ γ v hρae
    (massSpatialWord z Z) (massSpatialWord Dz J) Z J W hVcap hΓ hΓcap
    (fun l _ => hZm l) (fun l _ => hJm l) hTraceBound
  have hL : Real.sqrt d*labelTimeSobolevNorm Z m ≤ L := mul_le_mul_of_nonneg_left hZnorm (Real.sqrt_nonneg _)
  have hD : Real.sqrt d*labelTimeSobolevNorm J m ≤ D := mul_le_mul_of_nonneg_left hJnorm (Real.sqrt_nonneg _)
  have hWbound := hWsize.trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hL (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (add_le_add hD (mul_le_mul_of_nonneg_left hL (by positivity)))
        (Real.sqrt_nonneg _))) (by positivity))
  exact ⟨W,V,U,hW,hW₀,hV₀,hSum,hU,hRep,hInit,
    hUsize.trans (mul_le_mul_of_nonneg_left (add_le_add hWbound le_rfl) (by positivity))⟩

end ChaplyginBlowup.Acoustic
